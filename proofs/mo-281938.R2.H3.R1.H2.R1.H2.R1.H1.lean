import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Shared.InHull
section
section
namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}
section
variable [AddCommGroup E] [Module ℂ E]
public inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x
namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}
theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1
theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le
theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le
theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))
theorem neg (h : InHull S s x) : InHull S s (-x) := by simpa using h.smul (-1)
theorem smul_real [SMul ℝ E] [IsScalarTower ℝ ℂ E]
    (h : InHull S s x) (ht : 0 ≤ t) : InHull S (t * s) (t • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ t x]
  have := h.smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
  exact this
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (s : ℝ) :
    Convex ℝ {x | InHull S s x} := by
  intro x hx y hy a b ha hb hab
  have := (smul_real hx ha).add (smul_real hy hb)
  rw [← add_mul, hab, one_mul] at this
  exact this
theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}
theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)
theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))
theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))
theorem coefficients {ι : Type*} [Fintype ι] (h : InHull S s x)
    (v : ι → E) (hv : S ⊆ Set.range v) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ s ∧ ∑ i, c i • v i = x := by
  classical
  induction h with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | atom hx a =>
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨fun j => if j = i then a else 0, by simp [apply_ite], by simp [ite_smul]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := jh
    refine ⟨fun i => c i + d i, ?_, by simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩
    exact (Finset.sum_le_sum fun i _ => norm_add_le (c i) (d i)).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hc hd)
  | mono _ le ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc.trans le, he⟩
end InHull
end
theorem InHull.norm_le [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {s t : ℝ} {x : E} (h : InHull S s x) (ht : 0 ≤ t)
    (hS : ∀ z ∈ S, ‖z‖ ≤ t) : ‖x‖ ≤ s * t := by
  induction h with
  | zero => simp
  | atom hx a =>
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hS _ hx) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ih jh)
  | mono _ le ih => exact ih.trans (mul_le_mul_of_nonneg_right le ht)
end OAI.NumberTheory.Transcendence
end
end

-- Shared.TaylorShift
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}
public def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x
open Filter Topology
theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]
variable [CompleteSpace E]
theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring
theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos
end OAI.NumberTheory.Transcendence
end
end

-- MumfordTate.L.TapeAlgebra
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

-- Shared.HullApprox
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
public def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)
namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}
theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1
theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩
theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl
theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩
theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩
theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)
theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb
theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd
theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this
variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}
theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩
theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le
end HullApprox
end OAI.NumberTheory.Transcendence
end
end

-- MumfordTate.L.TapeBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker
variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}
open Classical in
public def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1
theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  if_pos ‹_›
theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num
open Classical in
public def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b
namespace Paid
theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, if_pos h]
theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, if_neg h]
theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)
theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h
theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h
theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h
theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)
theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)
theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]
private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)
theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))
theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h
theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective
private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)
theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)
theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)
theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))
theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero
private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n
theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))
theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)
end Paid
namespace Tape
variable {H : ℝ}
theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))
theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)
public structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a
namespace Budget
variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h
theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)
theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]
theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))
theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small
end Budget
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- Shared.BlockHull
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker
variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
public def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)
namespace BlockHull
variable {S : Set (Matrix X Y ℂ)} {A : Matrix (m × X) (n × Y) ℂ}
  {h p : ℝ}
theorem mono (ha : BlockHull S h p A) {g q : ℝ}
    (hg : h ≤ g) (hq : q ≤ p) : BlockHull S g q A :=
  fun i j => (ha i j).mono hg hq
theorem weaken (ha : BlockHull S h p A) {g : ℝ}
    (hg : h ≤ g) : BlockHull S g p A :=
  ha.mono hg le_rfl
theorem widen (ha : BlockHull S h p A) {S' : Set (Matrix X Y ℂ)}
    (hle : S ⊆ S') : BlockHull S' h p A :=
  fun i j => (ha i j).widen hle
theorem zero : BlockHull S h p (0 : Matrix (m × X) (n × Y) ℂ) :=
  fun _ _ => HullApprox.zero
theorem kron_of_small {a : Matrix m n ℂ} {b : Matrix X Y ℂ} {g : ℝ}
    (ha : MatrixApprox.MatSmall h a)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) := by
  intro i j
  rw [prodBlock_kronecker]
  exact hb.smul (ha i j)
theorem kron [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    {b : Matrix X Y ℂ} {g : ℝ}
    (ha : ‖a‖ ≤ exp h)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) :=
  kron_of_small (.of_op ha) hb
theorem one [DecidableEq m] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (hS : 1 ∈ S) : BlockHull S 0 p (1 : Matrix (m × X) (m × X) ℂ) := by
  intro i j
  rw [prodBlock_one]
  split
  · exact .of_mem hS le_rfl (by rw [Real.exp_zero]; exact opNorm_one_le)
  · exact .zero
variable [Fintype n]
theorem mul (ha : BlockHull S h p A) {T : Set (Matrix Y Z ℂ)}
    {U : Set (Matrix X Z ℂ)} {B : Matrix (n × Y) (k × Z) ℂ} {g : ℝ}
    (hb : BlockHull T g p B)
    (hle : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    BlockHull U (h + g + 1 + log (Fintype.card n)) p (A * B) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  exact (ha i t).map₂ (hb t j) (mulLinearMap ℂ) linfty_opNorm_mul hle
theorem right [DecidableEq Y] (ha : BlockHull S h p A)
    {b : Matrix n k ℂ} {g : ℝ} (hb : MatrixApprox.MatSmall g b) :
    BlockHull S (g + h + log (Fintype.card n)) p (A * (b ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  rw [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  exact (ha i t).smul (hb t j)
omit [Fintype n] in
theorem left [DecidableEq X] [Fintype m] [Fintype k]
    (ha : BlockHull S h p A)
    {b : Matrix k m ℂ} {g : ℝ} (hb : ‖b‖ ≤ exp g) :
    BlockHull S (g + h) p ((b ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
  intro i j
  rw [prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul]
  refine HullApprox.sum_smul (fun t _ => ha t j) ?_
  rw [Real.exp_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.row_le_opNorm i).trans hb) (Real.exp_nonneg _)
variable [Fintype m]
private theorem bound
    (hb : ∀ i j, ‖A.prodBlock i j‖ ≤ exp h) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) := by
  rw [Real.exp_add, mul_comm]
  exact (opNorm_le_card_block (Real.exp_nonneg _) hb).trans
    (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _))
theorem norm_le (ha : BlockHull S h p A) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) :=
  bound fun i j => (ha i j).1
theorem approx (ha : BlockHull S h p A) :
    ∃ B : Matrix (m × X) (n × Y) ℂ,
      (∀ i j, InHull S (exp h) (B.prodBlock i j)) ∧
      ‖B‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - B‖ ≤ exp (h + log (Fintype.card n) - p) := by
  choose b hb hn he using fun i j => (ha i j).2
  refine ⟨comp m n X Y ℂ (Matrix.of b), hb, bound hn, ?_⟩
  rw [add_sub_right_comm]
  exact bound he
theorem extract {ι : Type*} [Fintype ι]
    (ha : BlockHull S h p A) (v : ι → Matrix X Y ℂ)
    (hv : S ⊆ Set.range v) :
    ∃ c : ι → Matrix m n ℂ,
      (∀ a, MatrixApprox.MatSmall h (c a)) ∧
      ‖∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - ∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n) - p) := by
  obtain ⟨B, hb, hB⟩ := ha.approx
  choose d hd he using fun i j => (hb i j).coefficients v hv
  let c (a) := Matrix.of (fun i j => d i j a)
  have eqn : ∑ a, c a ⊗ₖ v a = B := by
    refine prodBlock_ext fun i j => ?_
    simp only [prodBlock_sum, prodBlock_kronecker]
    exact he i j
  exact ⟨c, fun a i j => (Finset.single_le_sum
    (fun k _ => norm_nonneg (d i j k)) (Finset.mem_univ a)).trans (hd i j), eqn.symm ▸ hB⟩
end BlockHull
end OAI.NumberTheory.Transcendence
end
end

-- Shared.HullCauchy
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}
theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1
variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}
theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩
variable [CompleteSpace E]
theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr
end OAI.NumberTheory.Transcendence
end
end

-- Shared.HullInverse
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open scoped Pointwise
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : Set A} {x : A} {δ p : ℝ}
theorem HullApprox.inverse_one_sub [CompleteSpace A] (hx : HullApprox S (-δ) p x)
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit (1 - x) ∧ HullApprox (S ^ N) 4 p (Ring.inverse (1 - x)) := by
  have he : exp (-δ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      ((show (2 : ℝ) ≤ δ + 1 by linarith).trans (Real.add_one_le_exp _))
  obtain ⟨hx, y, hy, hn, hxy⟩ := hx
  have hu : IsUnit (1 - x) :=
    isUnit_one_sub_of_norm_lt_one ((hx.trans he).trans_lt (by norm_num))
  let a := Ring.inverse (1 - x)
  have ha : a = 1 + x * a := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul]
    exact Ring.mul_inverse_cancel _ hu
  have hna : ‖a‖ ≤ 2 := by
    have hh : ‖a‖ ≤ 1 + 1/2 * ‖a‖ :=
      (congrArg norm ha).le.trans ((norm_add_le ..).trans (add_le_add hone
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hx.trans he) (norm_nonneg _)))))
    linarith
  have aux (n : ℕ) :
      ∃ z, InHull (S ^ n) 2 z ∧ ‖z‖ ≤ 2 ∧
        ‖a - z‖ ≤ 2 * exp (-p) + 2 * exp (n * -δ) := by
    induction n with
    | zero =>
      refine ⟨0, .mono .zero (by norm_num), by simp, ?_⟩
      simpa using hna.trans (le_add_of_nonneg_left (show 0 ≤ 2 * exp (-p) by positivity))
    | succ n ih =>
      obtain ⟨z, hz, hb, herr⟩ := ih
      have hyz : InHull (S ^ (n + 1)) (exp (-δ) * 2) (y * z) := by
        rw [pow_succ']
        exact hy.map₂ hz (LinearMap.mul ℂ A) (fun _ h _ k => Set.mul_mem_mul h k)
      have m1 : 1 + exp (-δ) * 2 ≤ 2 := by linarith only [he]
      refine ⟨1 + y * z,
        ((InHull.of_mem (Set.one_mem_pow hS)).add hyz).mono m1,
        (norm_add_le ..).trans ((add_le_add hone ((norm_mul_le ..).trans
          (mul_le_mul hn hb (norm_nonneg _) (Real.exp_pos _).le))).trans m1), ?_⟩
      rw [ha, add_sub_add_left_eq_sub, ← sub_add_sub_cancel (x * a) (y * a),
        ← sub_mul, ← mul_sub]
      have herr1 : ‖(x - y) * a‖ ≤ exp (-δ - p) * 2 :=
        (norm_mul_le ..).trans (mul_le_mul hxy hna (norm_nonneg _) (Real.exp_pos _).le)
      refine (norm_add_le ..).trans ((add_le_add herr1 ((norm_mul_le ..).trans
        (mul_le_mul hn herr (norm_nonneg _) (Real.exp_pos _).le))).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-p)).le]
  obtain ⟨z, hz, hb, hez⟩ := aux N
  have big : 2 ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  refine ⟨hu, hna.trans big, z, hz.mono big, hb.trans big, hez.trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (Real.exp_pos (-p)).le,
    Real.exp_le_exp.mpr (neg_le_neg hN), Real.exp_pos (-p)]
theorem HullApprox.inverse_of_scaled [CompleteSpace A] {c : ℂ} (hc : c ≠ 0)
    {g : ℝ} (hb : ‖c‖ ≤ exp g) (hx : HullApprox S (-δ) p (1 - c • x))
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit x ∧ HullApprox (S ^ N) (g + 4) p (Ring.inverse x) := by
  have hh := hx.inverse_one_sub hδ hone hS hN
  rw [sub_sub_cancel] at hh
  have hu : IsUnit x := by
    have hc' := isUnit_iff_ne_zero.mpr hc
    rw [← inv_smul_smul₀ hc x, Algebra.smul_def]
    exact (hc'.inv.map _).mul hh.1
  have he : Ring.inverse x = c • Ring.inverse (c • x) := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, mul_smul_comm, ← smul_mul_assoc,
      Ring.mul_inverse_cancel _ hh.1]
  exact ⟨hu, he.symm ▸ hh.2.smul hb⟩
end OAI.NumberTheory.Transcendence
end
end

-- MumfordTate.L.Payload
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator
variable {K X X' Y Y' : Type}
public def warped [Semiring K]
    [Fintype Y] [Fintype X]
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (C : Matrix Y' Y K) (A : Matrix (Y × T) (X × U) K) (D : Matrix X X' K) :
    Matrix (Y' × T) (X' × U) K :=
  (C ⊗ₖ (1 : Matrix T T K)) * A * (D ⊗ₖ (1 : Matrix U U K))
public def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)
variable {B : Base}
public def intoJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  conv m m (matSeries B.a (fun z => (g (toU B.poles z)).val)) *
    (shiftMatrix m m (B.a : ℂ) ⊗ₖ 1)
public def fromJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  (shiftMatrix m m (-(B.a : ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) *
    conv m m (matSeries B.a (fun z => (g (toU B.poles z))⁻¹.val))
public abbrev GateMat (S M : ℕ → Type) (K : Type) (m q : ℕ) :=
  Matrix ((Fin m × S q) × M q) ((Fin m × S 0) × M 0) K
public abbrev Meters (B : Base) (S : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :=
  ∀ i, B.plane → GL (S i) ℂ
variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public def Tape.view (t : Tape ℂ) (m q : ℕ) (H : Meters B S)
    (F : Steps S M (PowerSeries ℂ)) :
    GateMat S M ℂ m q :=
  warped (intoJet m (H q)) (t.gate m q F) (fromJet m (H 0))
open Path.Homotopic.Quotient
public structure Stage (B : Base) (X : Type) [Fintype X] [DecidableEq X] where
  mon : B.Loop → GL X ℂ
  chart : {x : B.plane} → πpath B.anchor x → GL X ℂ
public structure Stage.Valid [Fintype X] [DecidableEq X] (s : Stage B X) : Prop where
  trans (p : B.Loop) {x : B.plane} (q : πpath B.anchor x) :
    s.chart (p.trans q) = s.chart q * s.mon p
  analytic {x} (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
public structure Payload (B : Base) (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  stage : ∀ i, Stage B (S i)
  model : Steps S M ℂ
  station : Steps S M (PowerSeries ℂ)
namespace Payload
variable (P : Payload B S M)
public def along (i : ℕ) {x : B.plane} (p : πpath B.anchor x) :=
  warped ((P.stage (i+1)).chart p).val (P.model i) ((P.stage i).chart p)⁻¹.val
public structure Valid (q : ℕ) : Prop where
  stage (i) : i ≤ q → (P.stage i).Valid
  cusp (i) : i < q → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : B.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p → ∀ j k,
      HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
        (P.along i (Path.Homotopic.Quotient.mk p) j k)
public abbrev flat : Meters B S := fun i x => ((P.stage i).chart (direct B.anchor x))⁻¹
public def flatGate (t : Tape ℂ) (m q : ℕ) : GateMat S M ℂ m q :=
  t.view m q P.flat P.station
end Payload
public def BothLE [Fintype X] [DecidableEq X] (r : ℝ) (g : GL X ℂ) : Prop :=
  ‖g.val‖ ≤ r ∧ ‖g⁻¹.val‖ ≤ r
public def Moderate [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (d : ℕ) : Prop :=
  (∃ C : ℝ, ∀ x : B.plane, BothLE
    (C * (max 1 ‖(x:ℂ)‖)^d / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
    (g x)) ∧
  (∃ v : (x : B.plane) → πpath B.anchor x → GL X ℂ,
    (∀ x p, BothLE 1 (v x p * (g x)⁻¹)) ∧
    ∀ x (p : πpath B.anchor x) (i j),
      AnalyticAt ℂ (fun y => (v _ (p.trans (direct x (toU _ y)))).val i j) (x : ℂ))
public def Around [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (R : ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => (g (toU _ z)).val i j) (Metric.ball B.a (1/R))
public structure Payload.Mild (P : Payload B S M) (q m d : ℕ) (R L : ℝ) (g : Meters B S) :
    Prop extends P.Valid q where
  regular : g = 1 ∨ ∀ i, i ≤ q → Moderate (g i) d ∧ Around (g i) R
  growth (i) : i ≤ q → ∀ x (p : πpath B.anchor x),
    Short L ⌈L⌉₊ p → BothLE (Real.exp (m / L)) (g i x * (P.stage i).chart p)
  size (i) : i < q → ‖P.model i‖ ≤ Real.exp (m / L)
public def Cap (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] (q : ℕ) (D : ℝ) : Prop :=
  ∀ i, i ≤ q → (Fintype.card (S i × M i) : ℝ) ≤ D
namespace Payload
variable (P : Payload B S M)
public def letter (i : ℕ) (u v : B.Loop) :=
  warped ((P.stage (i+1)).mon u).val (P.model i) ((P.stage i).mon v)⁻¹.val
public def word (q : ℕ) (u v : ℕ → B.Loop) :=
  msteps (V := fun i => S i × M i)
    (fun i => P.letter i (u i) (v i)) q
public def ideal (m q : ℕ) (u : ℕ → B.Loop) : GateMat S M ℂ m q :=
  layout (1 ⊗ₖ P.word q u u)
end Payload
public structure Alphabet (B : Base) where
  Tag : Type
  [finite : Fintype Tag]
  out : Tag → ℕ → B.Loop
  inp : Tag → ℕ → B.Loop
public noncomputable instance _inst_5384_finite_1 : {B : OAI.NumberTheory.Transcendence.MumfordTate.L.Base} → (self : OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet B) → Fintype.{0} self.Tag := @_root_.OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet.finite
public def Payload.expansion (P : Payload B S M) (m q : ℕ) (A : Alphabet B)
    (f : A.Tag → Matrix (Fin m) (Fin m) ℂ) :
    GateMat S M ℂ m q :=
  layout (∑ a, f a ⊗ₖ P.word q (A.out a) (A.inp a))
public def Quick (N : ℝ) (p : B.Loop) : Prop :=
  Short N ⌈N⌉₊ p
namespace Payload
public def via (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ) (i : ℕ) (p : B.Loop) :=
  (P'.stage i).mon p * W i * ((P.stage i).mon p)⁻¹
public def defect (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ)
    (i : ℕ) (p : B.Loop) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  ((via P P' W (i+1) p).val ⊗ₖ (1 : Matrix (M (i+1)) (M (i+1)) ℂ)) * P.model i -
  P'.model i * ((via P P' W i p).val ⊗ₖ (1 : Matrix (M i) (M i) ℂ))
public def Linked (P P' : Payload B S M) (q : ℕ) (D N h : ℝ) : Prop :=
  ∃ W : ∀ i, GL (S i) ℂ,
    (∀ i, i ≤ q → BothLE (Real.exp h) (W i)) ∧
    ∀ i, i < q → ∃ E : Matrix (S i × M i) (S i × M i) ℂ,
      LowRank (D / N) E ∧
      ∀ p, Quick N p → P.defect P' W i p * E = P.defect P' W i p
end Payload
public structure JetGeometry (B : Base) (R : ℝ) : Prop extends Geometry B.poles R where
  clear : 10 ≤ R * (B.a:ℝ)
  denom : (B.a.den:ℝ) ≤ R
public structure Tape.Special (t : Tape qbar) (a : ℚ) (H : ℝ) : Prop where
  depth_pos : 0 < t.depth
  depth_le : (t.depth:ℝ) ≤ H
  size_pos (j) : 0 < t.size j
  size_le (j) : (t.size j:ℝ) ≤ H
  size_mono : Monotone t.size
  start (i) : t.center i 0 = a
  arch (σ : qbar →+* ℂ) (i j) : ‖σ (t.center i j)‖ ≤ H
  cleared : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ H ∧ ∀ i j, ∃ s t' : ℤ,
    (n:ℂ) * (t.center i j:ℂ) = s + t' * Complex.I
public def reach (H K ρ : ℝ) : ℝ := (H * K / ρ) ^ 100
public def StateFrom {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (h : ℝ)
    (A B : Matrix (Y × V) (X × U) ℂ) : Prop :=
  ∃ (C : Matrix Y Y ℂ) (D : Matrix X X ℂ),
    MatSmall h C ∧ MatSmall h D ∧ A = warped C B D
public abbrev Tape.here (t : Tape qbar) : Tape ℂ := t.map (algebraMap qbar ℂ)
public structure Guarantees (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B)
    (P : Payload B S M) (g : Meters B S) (m : ℕ) (D : ℝ) : Prop where
  good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u)
  ideal : MatSmall m (P.ideal m q u)
  terminal (σ : qbar →+* ℂ) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f)
  physical (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q)
  ordinary (hg : g = 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q)
  ordinary_small (hg : g = 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station)
  bridge (hg : g = 1) (P' : Payload B S M)
      (h' : P'.Mild q m d R L 1)
      (h : P.Linked P' q D N (m / L))
      (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F)
public structure GuaranteesAll (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B) : Prop where
  le : N ≤ L
  count : (Fintype.card A.Tag:ℝ) ≤ Real.exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  run {S M : ℕ → Type}
      [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      {P : Payload B S M} {g : Meters B S} {m : ℕ} {D : ℝ} :
    L ≤ m → Cap S M q D → P.Mild q m d R L g →
    Guarantees q u t d R H K ρ N L A P g m D
public structure Runs (R H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends t.Special B.a H where
  guarantees (d : ℕ) {K ρ : ℝ} : 1 ≤ K → 0 < ρ → ρ ≤ 1 →
    ∃ L A, GuaranteesAll q u t d R H K ρ (reach H K ρ) L A
public def jetCost (R : ℝ) : ℝ := Real.exp^[100] R
public class JetTheorem : Prop where
  program {B : Base} {R : ℝ} (geom : JetGeometry B R)
      (q : ℕ) (u : ℕ → B.Loop) (hq : q ≤ R) (hu : ∀ i, i < q → Quick R (u i)) :
    ∃ t, Runs R (jetCost R) q u t
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- Curves.Continuation.Dominance
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise
variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}
public structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)
private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]
variable {P}
theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith
theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
end
end

-- Curves.Continuation.Parameters
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
public def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊
public structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊
namespace Room
variable {D X Y : ℝ} {t m h : ℕ} (r : Room D X Y t m h)
section
include r
lemma one_le_Y : 1 ≤ Y := by linarith [r.one_le_D, r.Ylarge]
lemma Ypos : 0 < Y := one_pos.trans_le r.one_le_Y
lemma Dpos : 0 < D := one_pos.trans_le r.one_le_D
lemma Xpos : 0 < X := one_pos.trans_le r.one_le_X
lemma h_le_m : (h : ℝ) ≤ m :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ 4 * D by linarith [r.one_le_D])).trans r.cost
lemma slope : 2 * (m / X^20) ≤ h / (D * Y) := by
  rw [le_div_iff₀' (mul_pos r.Dpos r.Ypos)]
  have hX := r.Xpos
  have hl : D * Y ≤ pathLen D Y t := calc
    _ ≤ D * Y^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ r.one_le_Y (by decide)) r.Dpos.le
    _ ≤ ⌈D * Y^2⌉₊ := Nat.le_ceil _
    _ ≤ _ := by unfold pathLen; exact_mod_cast Nat.le_add_left ..
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (r.charge.trans (div_le_self (by positivity) (by norm_num)))
end
private lemma ceil2 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)
lemma exists_room (hd : 1 ≤ D)
    (hx : 1000 * D * (t + 1) ≤ X) (hm : X^20 ≤ m) :
    ∃ Y h, Room D X Y t m h := by
  have hd' := zero_le_one.trans hd
  have hdx : 1000 * D ≤ X :=
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans hx
  have ht : (t : ℝ) + 1 ≤ X :=
    (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1000 * D by linarith only [hd])).trans hx
  have hx' : 1000 ≤ X := by linarith only [hdx, hd]
  have hx1 : 1 ≤ X := by linarith only [hx']
  have hx0 : 0 < X := one_pos.trans_le hx1
  have hxs : X ≤ m / X^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hx1 (by decide : 3 ≤ 20)).trans hm
  let h := ⌈m / X^2⌉₊
  have hl : m / X^2 ≤ h := Nat.le_ceil _
  have hh : 1000 ≤ (h : ℝ) := hx'.trans (hxs.trans hl)
  have maxcost : (t+1) * (4 * D * h) ≤ m / X := calc
    _ = (8 * D * (t+1)) * (h / 2) := by ring
    _ ≤ X * (m / X^2) := by
      have hh' : (h : ℝ) / 2 ≤ m / X^2 :=
        (div_le_iff₀' (by norm_num)).mpr (ceil2 (hx1.trans hxs))
      gcongr
      refine le_trans ?_ hx
      gcongr; norm_num
    _ = _ := by field_simp
  have hpow (k : ℕ) (hk : k ≠ 0) : 1000 ≤ X^k :=
    hx'.trans (le_self_pow₀ hx1 hk)
  have hdX : D ≤ X := by linarith only [hdx, hd]
  have hlen : (pathLen D (X^4) t : ℝ) ≤ X^10 := by
    rw [pathLen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ X + (D * (X^4)^2 + 1) :=
        add_le_add ht (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ X^9 + (X * (X^4)^2 + X^9) := by
        exact add_le_add (le_self_pow₀ hx1 (by decide))
          (add_le_add (mul_le_mul_of_nonneg_right hdX (by positivity)) (one_le_pow₀ hx1))
      _ = 3 * X^9 := by ring
      _ ≤ X * X^9 := by gcongr; linarith only [hx']
      _ = X^10 := (pow_succ' ..).symm
  refine ⟨X^4, h, hd, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 100 * D ≤ X by linarith only [hdx, hd]).trans
      (le_self_pow₀ hx1 (by decide))
  · exact_mod_cast (by linarith only [hh] : 4 ≤ (h : ℝ))
  · exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (maxcost.trans (div_le_self (by positivity) hx1))
  · calc
      _ ≤ (X / 4) * X * m := by gcongr; linarith only [hx']
      _ = X^4 * (m / X^2) / 4 := by field_simp
      _ ≤ _ := by gcongr
  · have : (⌈D * h⌉₊ : ℝ) ≤ 4 * D * h :=
      (ceil2 (one_le_mul_of_one_le_of_one_le hd (by linarith only [hh]))).trans
        (by rw [mul_assoc]; gcongr; norm_num)
    refine le_trans ?_ maxcost
    gcongr; exact le_add_of_nonneg_right zero_le_one
  · calc
      _ ≤ X * X^4 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by decide)
  · calc
      _ ≤ X^10 * ((X^8 / 100) * (m / X^20)) := by
        gcongr
        linarith only [hpow 8 (by decide)]
      _ = (m / X^2) / 100 := by field_simp
      _ ≤ _ := by gcongr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, ← one_add_mul]
    calc
      _ ≤ (1 + 2 * X^4) * X^10 := by
        gcongr
        exact ceil2 (one_le_pow₀ hx1)
      _ ≤ (X^6 * X^4) * X^10 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 3 * X^4 ≤ X^6 * X^4 := by
          gcongr; linarith only [hpow 6 (by decide)]
        linarith only [this, hpow 4 (by decide)]
      _ = X^20 := by ring
      _ ≤ _ := Nat.le_ceil _
end Room
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- MumfordTate.L.TapeRank
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix
open scoped Kronecker Polynomial PowerSeries
namespace MatrixApprox.LowRank
variable {K S T U X Y Z : Type*} [Field K] {a b : ℝ}
section
variable [Fintype T] {A B C : Matrix S T K}
theorem sub_symm (h : LowRank a (A - B)) : LowRank a (B - A) := by
  simpa using h.neg
theorem sub_trans (h : LowRank a (A - B)) (k : LowRank b (B - C)) :
    LowRank (a + b) (A - C) := by simpa only [sub_add_sub_cancel] using h.add k
theorem sub_right [Fintype U] (h : LowRank a (A - B)) (C : Matrix T U K) :
    LowRank a (A * C - B * C) := by rw [← Matrix.sub_mul]; exact h.mul_right C
theorem sub_left [Fintype S] (h : LowRank a (A - B)) (C : Matrix X S K) :
    LowRank a (C * A - C * B) := by rw [← Matrix.mul_sub]; exact h.mul_left C
end
theorem squares [Fintype T] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {A : Matrix S T K} {B : Matrix T U K}
    {A' : Matrix X Y K} {B' : Matrix Y Z K}
    {P : Matrix S X K} {Q : Matrix T Y K} {R : Matrix U Z K}
    (h : LowRank a (A * Q - P * A')) (k : LowRank b (B * R - Q * B')) :
    LowRank (a + b) ((A * B) * R - P * (A' * B')) := by
  rw [add_comm a, Matrix.mul_assoc]
  refine (k.sub_left A).sub_trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.sub_right B'
variable [Fintype T] {n d : ℕ}
theorem high_cols {A : Matrix S (Fin n × T) K}
    (h : ∀ i j, j.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A := by
  let P := fun j : Fin n × T => ¬(j.1.val + d < n)
  refine (of_cols P (fun i j hj => h i j (not_not.mp hj))).mono ?_
  let f : {j // P j} → Fin d × T := fun j => (⟨j.val.1.rev.val, by
    have := j.property
    dsimp only [P] at this
    rw [Fin.val_rev]
    omega⟩, j.val.2)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Prod.ext
    (Fin.rev_injective (Fin.ext (congrArg (fun x => x.1.val) e))) (by have := congrArg Prod.snd e; exact this))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this
theorem high_rows [Fintype S] {A : Matrix (Fin n × T) S K}
    (h : ∀ i j, i.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A :=
  (high_cols (A := Aᵀ) (fun i j => h j i)).transpose
end MatrixApprox.LowRank
namespace MumfordTate.L
open MatrixApprox
theorem translateMat_eq_shiftMatrix {K : Type} [CommSemiring K] (m n : ℕ) (x : K) :
    translateMat m n x = shiftMatrix m n x :=
  Matrix.ext fun _ _ => translateMat_apply ..
variable {K I J S T : Type} [Field K] [Fintype J] {d : ℕ}
open Polynomial in
theorem lowRank_testPoly {n : ℕ} (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) {M N : Matrix S (Fin n × J) K}
    (h : ∀ U : Matrix J Unit K[X], (∀ i j, (U i j).degree < n) →
      (∀ i j, ((A * U) i j).degree < n) →
      M * packPoly n U = N * packPoly n U) :
    LowRank (d * Fintype.card J) (M - N) := by
  classical
  refine LowRank.high_cols fun i j hj => ?_
  let U : Matrix J Unit K[X] := of fun k _ => if k = j.2 then X^j.1.val else 0
  have col (L : Matrix S (Fin n × J) K) : (L * packPoly n U) i () = L i j := by
    have hw (k : Fin n × J) : packPoly n U k () = if k = j then 1 else 0 := by
      by_cases e : k.2 = j.2 <;>
        simp [packPoly_apply, U, e, Prod.ext_iff, coeff_X_pow, Fin.ext_iff]
    simp [Matrix.mul_apply, hw]
  rw [Matrix.sub_apply, ← col M, ← col N, sub_eq_zero, h U]
  · intro k t
    simp only [U, of_apply]
    split
    · rw [degree_X_pow]; exact Nat.cast_lt.mpr j.1.isLt
    · simp
  intro k t
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_X_pow, add_comm]
  exact (Nat.add_le_add_left (ha k _) _).trans_lt hj
variable [Fintype I]
theorem lowRank_conv_poly (m n : ℕ) (B : Matrix S I K⟦X⟧) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      (conv m n B * conv n n (asSeries A) - conv m n (B * asSeries A)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, conv_mul_packPoly _ _ hu, conv_mul_packPoly _ _ hu,
    Matrix.mul_assoc, ← asSeries_mul]
  exact conv_mul_packPoly B _ hau
variable [DecidableEq I] [DecidableEq J]
theorem lowRank_shift_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries (move x A)) * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K))) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_packPoly _ _ hu, ← asSeries_mul,
    ← packPoly, shiftMatrix_mul_packPoly _ _ _ hau, shiftMatrix_mul_packPoly _ _ _ hu,
    move_mul, packPoly, packPoly, asSeries_mul, conv_mul_pack le_rfl]
theorem lowRank_shift_poly' (m n : ℕ) (x y : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries (move x A)) -
        conv m m (asSeries (move y A)) * (shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix J J K))) := by
  simpa only [move_move, sub_add_cancel] using lowRank_shift_poly (d := d) m n (y - x)
    (move x A) (fun i j => by rw [move_apply, Polynomial.natDegree_taylor]; exact ha i j)
open Curves.Continuation
private theorem lowRank_zeroSteps (m : ℕ) (C : Matrix (Fin m × I) (Fin m × J) K) :
    LowRank 0 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix I I K)) * C -
      C * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix J J K))) := by
  simp [LowRank.zero]
theorem kronMulOne {R α β γ δ : Type*} [CommSemiring R] [Fintype β]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B) ⊗ₖ (1 : Matrix δ δ R) =
      (A ⊗ₖ (1 : Matrix δ δ R)) * (B ⊗ₖ (1 : Matrix δ δ R)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
theorem lowRank_tau_poly (m t : ℕ) (z : ℕ → K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (t * d * (Fintype.card J : ℝ))
      ((tau m t z ⊗ₖ (1 : Matrix I I K)) * conv (len m t) (len m t) (asSeries (move (z 0) A)) -
        conv m m (asSeries (move (z t) A)) * (tau m t z ⊗ₖ (1 : Matrix J J K))) := by
  induction t generalizing z with
  | zero =>
    rw [tau, Nat.cast_zero, zero_mul, zero_mul]
    exact lowRank_zeroSteps m _
  | succ t ih =>
    rw [tau, translateMat_eq_shiftMatrix, kronMulOne, kronMulOne, Nat.cast_succ, add_mul,
      one_mul, add_mul]
    exact (ih (fun i => z (i+1))).squares (lowRank_shift_poly' _ _ _ _ _ ha)
theorem lowRank_trim_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      ((trim m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries A) * (trim m n x ⊗ₖ (1 : Matrix J J K))) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  rw [trim, kronMulOne, kronMulOne, two_mul]
  exact h.squares (lowRank_shift_poly m n x A ha)
namespace Tape
variable (t : Tape K) (m i : ℕ)
theorem lowRank_shifts_poly (j : ℕ) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (j * (2 * (d * (Fintype.card J : ℝ))))
      ((t.shifts m i j ⊗ₖ (1 : Matrix I I K)) * conv (t.len m j) (t.len m j) (asSeries A) -
        conv m m (asSeries A) * (t.shifts m i j ⊗ₖ (1 : Matrix J J K))) := by
  induction j with
  | zero =>
    rw [shifts, Nat.cast_zero, zero_mul]
    exact lowRank_zeroSteps m _
  | succ j ih =>
    rw [shifts, kronMulOne, kronMulOne, Nat.cast_succ, add_mul, one_mul]
    exact ih.squares (lowRank_trim_poly _ _ _ _ ha)
variable [Fintype S]
theorem lowRank_sandwich_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank (t.depth * (2 * (d * (Fintype.card J : ℝ))))
      (conv m m (asSeries A) * t.sandwich m i F - t.sandwich m i (asSeries A * F)) := by
  unfold sandwich
  rw [← conv_mul_conv le_rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (t.lowRank_shifts_poly m i _ A ha).sub_symm.sub_right _
omit [DecidableEq I] [DecidableEq J] in
theorem lowRank_sandwich_right [DecidableEq S] (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * (Fintype.card J : ℝ))
      (t.sandwich m i F * conv m m (asSeries A) - t.sandwich m i (F * asSeries A)) := by
  unfold sandwich
  rw [Matrix.mul_assoc]
  exact (lowRank_conv_poly _ _ F A ha).sub_left _
public def sandwichAt (x : K) (F : Matrix I J K⟦X⟧) : Matrix (Fin m × I) (Fin m × J) K :=
  (shiftMatrix m m x ⊗ₖ (1 : Matrix I I K)) * t.sandwich m i F * (shiftMatrix m m (-x) ⊗ₖ (1 : Matrix J J K))
variable [DecidableEq S] (x : K)
theorem lowRank_sandwichAt_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank ((1 + t.depth * 2) * (d * (Fintype.card J : ℝ)))
      (conv m m (asSeries (move x A)) * t.sandwichAt m i x F -
        t.sandwichAt m i x (asSeries A * F)) := by
  unfold sandwichAt
  rw [add_mul, one_mul, mul_assoc (t.depth : ℝ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply LowRank.sub_right
  refine ((lowRank_shift_poly m m x A ha).sub_symm.sub_right _).sub_trans ?_
  rw [Matrix.mul_assoc]
  exact (t.lowRank_sandwich_left m i A ha F).sub_left _
theorem lowRank_sandwichAt_right (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      (t.sandwichAt m i x F * conv m m (asSeries (move x A)) -
        t.sandwichAt m i x (F * asSeries A)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  simp only [sandwichAt, Matrix.mul_assoc]
  rw [two_mul]
  apply LowRank.sub_left
  refine (h.sub_left _).sub_trans ?_
  rw [← Matrix.mul_assoc]
  exact (t.lowRank_sandwich_right m i F A ha).sub_right _
theorem shifts_eq_tau (j : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ j, t.len m k = Curves.Continuation.len m k)
    (hz : ∀ k < j, t.center i k = z (j - k)) :
    shiftMatrix m m (z j) * t.shifts m i j =
      tau m j z * shiftMatrix (Curves.Continuation.len m j) (t.len m j) (z 0) := by
  induction j generalizing z with
  | zero =>
    rw [shifts, tau]
    change shiftMatrix m m (z 0) * (1 : Matrix (Fin m) (Fin m) K) =
      (1 : Matrix (Fin m) (Fin m) K) * shiftMatrix m m (z 0)
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    have e := ih (fun k => z (k+1)) (fun k hk => hlen k (by omega))
      (fun k hk => by rw [hz k (by omega), show j+1-k = j-k+1 by omega])
    rw [shifts, ← Matrix.mul_assoc, e, tau, translateMat_eq_shiftMatrix, hz j (by omega),
      Nat.add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc,
      shiftMatrix_mul_shiftMatrix _ (hlen (j+1) le_rfl).le, sub_add_cancel,
      hlen j (by omega), shiftMatrix_mul_trim]
end Tape
theorem conv_const_shift_zero {R I J : Type} [CommSemiring R] (m n : ℕ)
    (A : Matrix I J R) :
    conv m n (A.map PowerSeries.C) = shiftMatrix m n (0 : R) ⊗ₖ A := by
  ext i j
  simp only [conv, of_apply, map_apply, kroneckerMap_apply, PowerSeries.coeff_C,
    shiftMatrix_zero_apply]
  split_ifs <;> first | omega | simp
theorem conv_one_shift_zero {R I : Type} [CommSemiring R] [DecidableEq I] (m n : ℕ) :
    conv m n (1 : Matrix I I R⟦X⟧) = shiftMatrix m n (0 : R) ⊗ₖ (1 : Matrix I I R) := by
  simpa using conv_const_shift_zero m n (1 : Matrix I I R)
omit [Fintype I] [DecidableEq I] in
theorem conv_mul_shiftMatrix (m n : ℕ) (x : K) (F : Matrix I J K⟦X⟧) :
    conv m m F * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K)) =
      conv m n F * (shiftMatrix n n x ⊗ₖ (1 : Matrix J J K)) := by
  have hs : shiftMatrix m n x = shiftMatrix m n (0 : K) * shiftMatrix n n x := by
    rw [shiftMatrix_mul_shiftMatrix _ le_rfl, zero_add]
  rw [hs, kronMulOne, ← conv_one_shift_zero, ← Matrix.mul_assoc, conv_mul_conv le_rfl,
    Matrix.mul_one]
open Curves in
theorem Tape.sandwichAt_eq_tau (t : Tape K) (m i : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ t.depth, t.len m k = Continuation.len m k)
    (hz : ∀ k < t.depth, t.center i k = z (t.depth - k))
    (h0 : z 0 = 0) (F : Matrix I J K⟦X⟧) :
    t.sandwichAt m i (z t.depth) F =
      (tau m t.depth z ⊗ₖ (1 : Matrix I I K)) * conv (Continuation.len m t.depth) (Continuation.len m t.depth) F *
        (shiftMatrix (Continuation.len m t.depth) m (-z t.depth) ⊗ₖ (1 : Matrix J J K)) := by
  rw [sandwichAt, sandwich, ← Matrix.mul_assoc, ← kronMulOne,
    t.shifts_eq_tau m i _ z hlen hz, h0, hlen _ le_rfl, shiftMatrix_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_shiftMatrix (Continuation.len m t.depth) m]
end MumfordTate.L
end OAI.NumberTheory.Transcendence
end
end
end

-- Curves.Localization.CarrierSpec
section
noncomputable section
open Set Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}
public def polygon (v : Fin (n + 1) → U A) : πpath (v 0) (v (Fin.last n)) :=
  Fin.dfoldl n (fun i => πpath (v 0) (v i))
    (fun i q => q.trans (direct (v i.castSucc) (v i.succ))) (.refl (v 0))
lemma polygon_zero (v : Fin 1 → U A) : polygon v = refl (v 0) := by
  rw [polygon, Fin.dfoldl_zero]
lemma polygon_succ (v : Fin (n + 2) → U A) :
    polygon v =
      (polygon (v ∘ Fin.castSucc)).trans
        (direct (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))) := by
  rw [polygon, Fin.dfoldl_succ_last]
  rfl
lemma concat_eq_polygon (v : Fin (n + 1) → U A)
    (F : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (h : ∀ i, mk (F i) = direct _ _) :
    mk (Path.concat v F) = polygon v := by
  induction n with
  | zero => erw [Path.concat_zero, mk_refl, polygon_zero]
  | succ n ih =>
    erw [Path.concat_succ, mk_trans, polygon_succ, h, ih _ _ (fun i => h _)]
    rfl
lemma polygon_eq_concat (v : Fin (n + 1) → U A)
    (h : ∀ i : Fin n,
      segment ℝ (v i.castSucc : ℂ) (v i.succ) ⊆ U A) :
    polygon v = mk (Path.concat v fun i => segPathRep _ _ (h i)) :=
  (concat_eq_polygon v _ fun i => (direct_eq (h i)).symm).symm
lemma polygon_congr {v w : Fin (n + 1) → U A} (h : v = w) :
    (polygon v).cast (congrFun h.symm 0) (congrFun h.symm _) = polygon w := by
  subst v; simp
public inductive Link (V : U A → Prop) (E : U A → U A → Prop) {x : U A} :
    ℕ → {y : U A} → πpath x y → Prop where
| refl : Link V E 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Link V E n p)
    (hy : 0 < n → V y) (e : E y z) :
    Link V E (n + 1) (p.trans (direct y z))
namespace Link
variable {V : U A → Prop} {E : U A → U A → Prop}
lemma cast (hp : Link V E n p) {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    Link V E n (p.cast hx hy) := by
  subst x' y'
  simpa using hp
lemma one (e : E x y) : Link V E 1 (direct x y) := by
  simpa only [refl_trans] using (refl (V := V)).step (by simp) e
lemma mono (hp : Link V E n p) {W : U A → Prop} {F : U A → U A → Prop}
    (hw : ∀ x, V x → W x) (hf : ∀ x y, E x y → F x y) :
    Link W F n p := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih => exact ih.step (fun hn => hw _ (hy hn)) (hf _ _ e)
lemma trans' (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : 0 < n → 0 < m → V y) : Link V E (n + m) (p.trans q) := by
  induction hq with
  | refl => simpa only [Nat.add_zero, trans_refl] using hp
  | @step m z _ _ hq hz e ih =>
    rw [← Nat.add_assoc, ← trans_assoc]
    have hy' : 0 < n → V y := fun hn => hy hn (Nat.zero_lt_succ _)
    refine (ih fun hn _ => hy' hn).step ?_ e
    intro hnm
    cases m with
    | zero =>
      cases hq
      exact hy' hnm
    | succ => exact hz (Nat.zero_lt_succ _)
lemma trans (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : V y) : Link V E (n + m) (p.trans q) := hp.trans' hq fun _ _ => hy
lemma symm (hp : Link V E n p) (h : ∀ x y, E x y → E y x) :
    Link V E n p.symm := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih =>
    rw [Nat.add_comm, πpath.symm_of_trans, direct_symm]
    exact (one (h _ _ e)).trans' ih fun _ => hy
lemma mono_length (hp : Link V E n p) (hnm : n ≤ m) (hy : V y) (e : E y y) :
    Link V E m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => simpa only [direct_refl, trans_refl] using ih.step (fun _ => hy) e
lemma short {R : ℝ} (hp : Link V (Edge R) n p) (hx : InCore R x) :
    Short R n p := by
  induction hp with
  | refl => exact .refl hx
  | step _ _ e ih => exact ih.step e
lemma of_polygon (v : Fin (n + 1) → U A)
    (hV : ∀ i, 0 < i.val → i.val < n → V (v i))
    (hE : ∀ i : Fin n, E (v i.castSucc) (v i.succ)) :
    Link V E n (polygon v) := by
  induction n with
  | zero => rw [polygon_zero]; exact .refl
  | succ n ih =>
    rw [polygon_succ]
    exact step
      (ih _ (fun i hi hi' => hV i.castSucc hi (Nat.lt_succ_of_lt hi'))
        (fun i => hE i.castSucc))
      (fun hn => hV (Fin.last n).castSucc hn (Nat.lt_succ_self n))
      (hE (Fin.last n))
lemma polygon (hp : Link V E n p) :
    ∃ (v : Fin (n + 1) → U A) (hx : x = v 0) (hy : y = v (Fin.last n)),
      (polygon v).cast hx hy = p ∧
      (∀ i, 0 < i.val → i.val < n → V (v i)) ∧
      ∀ i : Fin n, E (v i.castSucc) (v i.succ) := by
  induction hp with
  | refl =>
    refine ⟨fun _ => x, rfl, rfl, ?_, by simp, Fin.elim0⟩
    simp [polygon_zero]
  | @step n y z p _ hy e ih =>
    obtain ⟨v, rfl, rfl, rfl, hv, hE⟩ := ih
    let w : Fin (n + 2) → U A := Fin.snoc v z
    have hc (i) : w i.castSucc = v i := Fin.snoc_castSucc ..
    have hl : w (Fin.last _) = z := Fin.snoc_last ..
    have eqn : w ∘ Fin.castSucc = v := funext hc
    refine ⟨w, (hc 0).symm, hl.symm, ?_, ?_, ?_⟩
    · erw [polygon_succ, πpath.cast_trans _ _ _ (hc (Fin.last n)).symm, direct_cast,
        polygon_congr eqn, cast_rfl_rfl]
    · refine Fin.lastCases (by simp) ?_
      intro i hi hi'
      rw [hc]
      by_cases h : i.val < n
      · exact hv i hi h
      · have he : i = Fin.last n := Fin.ext (show i.val = n by omega)
        subst i
        exact hy hi
    · refine Fin.lastCases ?_ ?_
      · change E _ (w (Fin.last _))
        rwa [hc, hl]
      · intro i
        change E _ (w i.succ.castSucc)
        rw [hc, hc]
        exact hE i
end Link
lemma Short.link {R : ℝ} (hp : Short R n p) :
    Link (InCore R) (Edge R) n p := by
  induction hp with
  | refl => exact .refl
  | step _ e ih => exact ih.step (fun _ => e.source) e
section
variable {X : Type*} [TopologicalSpace X] {a : X}
variable {L : Finset (πpath a a)} {p q : πpath a a}
open Classical in
public def words (L : Finset (πpath a a)) : ℕ → Finset (πpath a a)
| 0 => {refl a}
| n + 1 => (words L n ×ˢ L).image (fun t => t.1.trans t.2)
@[simp] lemma mem_words_zero : p ∈ words L 0 ↔ p = refl a := by simp [words]
lemma mem_words_succ :
    p ∈ words L (n + 1) ↔ ∃ r ∈ words L n, ∃ q ∈ L, r.trans q = p := by
  simp [words, and_assoc]
lemma words_step (hp : p ∈ words L n) (hq : q ∈ L) :
    p.trans q ∈ words L (n + 1) :=
  mem_words_succ.mpr ⟨p, hp, q, hq, rfl⟩
@[simp] lemma words_one (L : Finset (πpath a a)) : words L 1 = L := by
  ext; simp [mem_words_succ]
lemma words_induction {P : ℕ → πpath a a → Prop}
    (h₀ : P 0 (refl a))
    (hstep : ∀ n p, P n p → ∀ q ∈ L, P (n + 1) (p.trans q))
    {n p} (hp : p ∈ words L n) : P n p := by
  induction n generalizing p with
  | zero => rw [mem_words_zero.mp hp]; exact h₀
  | succ n ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := mem_words_succ.mp hp
    exact hstep n r (ih hr) q hq
lemma words_trans (hp : p ∈ words L n) (hq : q ∈ words L m) :
    p.trans q ∈ words L (n + m) := by
  refine words_induction (P := fun m q => p.trans q ∈ words L (n + m)) ?_ ?_ hq
  · simpa
  · intro m q h r hr
    rw [← trans_assoc, ← Nat.add_assoc]
    exact words_step h hr
lemma words_symm (hL : ∀ p ∈ L, p.symm ∈ L) (hp : p ∈ words L n) :
    p.symm ∈ words L n := by
  refine words_induction (P := fun n p => p.symm ∈ words L n) (by simp) ?_ hp
  intro n p h q hq
  rw [πpath.symm_of_trans, Nat.add_comm]
  exact words_trans (by rw [words_one]; exact hL q hq) h
lemma card_words (L : Finset (πpath a a)) (n : ℕ) :
    (words L n).card ≤ L.card ^ n := by
  classical
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    gcongr
end
section
variable {X : Type*} [TopologicalSpace X] {b x y z : X}
variable (j : ∀ x, πpath b x)
public def rebase (p : πpath x y) : πpath b b :=
  (j x).trans (p.trans (j y).symm)
@[simp] lemma rebase_refl (x : X) : rebase j (refl x) = refl b := by simp [rebase]
lemma rebase_trans (p : πpath x y) (q : πpath y z) :
    rebase j (p.trans q) = (rebase j p).trans (rebase j q) := by
  simp [rebase]
lemma rebase_symm (p : πpath x y) :
    rebase j p.symm = (rebase j p).symm := by simp [rebase]
lemma rebase_through (p : πpath x y) :
    (j x).symm.trans ((rebase j p).trans (j y)) = p := by simp [rebase]
lemma rebase_injective : Function.Injective (rebase (x := x) (y := y) j) := by
  intro p q h
  rw [← rebase_through j p, ← rebase_through j q, h]
end
lemma Link.rebase_words {V : U A → Prop} {E : U A → U A → Prop} {b : U A}
    (hp : Link V E n p) (j : ∀ x, πpath b x) {L : Finset (πpath b b)}
    (h : ∀ x y, E x y → rebase j (direct x y) ∈ L) :
    rebase j p ∈ words L n := by
  induction hp with
  | refl => simp
  | step _ _ e ih =>
    rw [rebase_trans]
    exact words_step ih (h _ _ e)
public def GridPoint (D H : ℕ) (z : ℂ) : Prop :=
  ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧ z = (↑u + ↑v * Complex.I) / ↑D
public def Vertex (R : ℝ) (b x : U A) : Prop :=
  x = b ∨ GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ x
public structure Carrier (R : ℝ) (b : U A) where
  geometry : Geometry A R
  base : InCore R b
  letters : Finset (πpath b b)
  card_letters : (letters.card : ℝ) ≤ R ^ 2000
  letter_grid {p : πpath b b} : p ∈ letters → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ p
  symm_mem {p : πpath b b} : p ∈ letters → p.symm ∈ letters
  spoke : ∀ y, πpath b y
  spoke_grid {y : U A} : InCore R y → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (spoke y)
  spoke_base : spoke b = .refl b
  edge {S : ℝ} {x y : U A} : Edge S x y → rebase spoke (direct x y) ∈ letters
public class CarrierClaim : Prop where
  carrier {A : Finset ℂ} {R : ℝ} {b : U A} :
    Geometry A R → InCore R b → Nonempty (Carrier R b)
variable {R S : ℝ}
namespace Carrier
variable {b : U A} (C : Carrier R b)
lemma letter_short {p : πpath b b} (hp : p ∈ C.letters) :
    Short R ⌈R ^ 30⌉₊ p :=
  (C.letter_grid hp).short C.base
lemma spoke_short (hy : InCore R y) :
    Short R ⌈R ^ 30⌉₊ (C.spoke y) :=
  (C.spoke_grid hy).short C.base
lemma refl_mem : refl b ∈ C.letters := by
  simpa using C.edge (Edge.refl C.base)
@[simp] lemma rebase_loop (p : πpath b b) : rebase C.spoke p = p := by
  simp [rebase, C.spoke_base]
lemma rebase_short (hp : Short S n p) :
    rebase C.spoke p ∈ words C.letters n :=
  hp.link.rebase_words C.spoke fun _ _ => C.edge
lemma loop_short {p : πpath b b} (hp : Short S n p) :
    p ∈ words C.letters n := by
  simpa using C.rebase_short hp
lemma word_exists (p : πpath b b) : ∃ n, p ∈ words C.letters n := by
  obtain ⟨S, _, n, h⟩ := exists_short p
  exact ⟨n, C.loop_short h⟩
lemma word_short {p : πpath b b} (hp : p ∈ words C.letters n) :
    Short R (n * ⌈R ^ 30⌉₊) p := by
  refine words_induction (P := fun n => Short R (n * ⌈R ^ 30⌉₊)) ?_ ?_ hp
  · rw [zero_mul]; exact .refl C.base
  · intro n p h q hq
    rw [Nat.succ_mul]
    exact h.trans (C.letter_short hq)
include C
lemma shrink (hp : Short S n p) (hx : InCore R x) (hy : InCore R y) :
    Short R ((n + 2) * ⌈R ^ 30⌉₊) p := by
  have h := C.word_short (C.rebase_short hp)
  rw [← rebase_through C.spoke p, Nat.succ_mul, Nat.succ_mul, Nat.add_comm]
  exact (C.spoke_short hx).symm.trans (h.trans (C.spoke_short hy))
lemma finite_count {s : Set (πpath x y)}
    (hs : ∀ p ∈ s, ∃ S, Short S n p) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  have hm : MapsTo (rebase C.spoke) s (words C.letters n) := by
    intro p hp
    obtain ⟨S, h⟩ := hs p hp
    exact C.rebase_short h
  have hi := (rebase_injective C.spoke).injOn (s := s)
  have ht := (words C.letters n).finite_toSet
  refine ⟨ht.of_injOn hm hi, ?_⟩
  have h : s.ncard ≤ (words C.letters n).card := by
    simpa using Set.ncard_le_ncard_of_injOn _ (fun _ hx => hm hx) hi ht
  have h' := h.trans (card_words _ _)
  exact (Nat.cast_le.mpr h').trans (by
    rw [Nat.cast_pow]
    gcongr
    exact C.card_letters)
end Carrier
lemma Geometry.core_nonempty (h : Geometry A R) : (core A R).Nonempty := by
  have he : ‖(R : ℂ)‖ = R := by simp [abs_of_pos h.pos]
  have hd : ∀ a ∈ A, 1 / R ≤ dist (R : ℂ) a := by
    intro a ha
    rw [dist_eq_norm]
    linarith [norm_le_norm_sub_add (R : ℂ) a, h.norm_le ha, h.large,
      one_div_le_one_div_of_le one_pos h.one_le]
  exact ⟨⟨_, mem_U_of_separated h.pos hd⟩, he.le, fun {_} => hd _⟩
section
variable [CarrierClaim]
lemma Short.shrink (hp : Short S n p) (h : Geometry A R) (hx : InCore R x)
    (hy : InCore R y) : Short R ((n + 2) * ⌈R ^ 30⌉₊) p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  C.shrink hp hx hy
lemma exists_short_core (h : Geometry A R) (hx : InCore R x) (hy : InCore R y)
    (p : πpath x y) : ∃ n, Short R n p := by
  obtain ⟨_, _, _, hp⟩ := exists_short p
  exact ⟨_, hp.shrink h hx hy⟩
lemma exists_path_short (h : Geometry A R) (hx : InCore R x) (hy : InCore R y) :
    ∃ p : πpath x y, Short R ⌈R ^ 30⌉₊ p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  ⟨_, C.spoke_short hy⟩
lemma finite_short (S : ℝ) (x y : U A) (n : ℕ) :
    {p : πpath x y | Short S n p}.Finite := by
  obtain ⟨_, h, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨C⟩ := CarrierClaim.carrier h hx
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).1
lemma ncard_short (h : Geometry A R) (S : ℝ) (x y : U A) (n : ℕ) :
    ({p : πpath x y | Short S n p}.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).2
lemma card_le_of_short (h : Geometry A R) {s : Finset (πpath x y)}
    (hs : ∀ p ∈ s, Short S n p) : (s.card : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  simpa using (C.finite_count (s := ↑s) fun p hp => ⟨_, hs p hp⟩).2
end
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- Curves.Localization.Cauchy
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
section
variable [NormedSpace ℝ E] [CompleteSpace E]
theorem average_closure {ι : Type*} {s : Set (ι → E)} (hs : Convex ℝ s)
    {f : ι → ℂ → E} (hr : 0 ≤ r)
    (hf : ∀ i, ContinuousOn (f i) (sphere c r))
    (hm : ∀ b ∈ sphere c r, (fun i => f i b) ∈ s) :
    (fun i => Real.circleAverage (f i) c r) ∈ closure s := by
  refine mem_closure_iff.mpr fun V ho hV => ?_
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho _ hV
  let R : (ι → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (b : ℂ) := R (fun i => f i b)
  have cg : ContinuousOn g (sphere c r) := continuousOn_pi.mpr fun i => hf i
  have avg := circleAverage_mem_closure (hs.linear_image R) hr cg
    (fun b hb => ⟨_, hm b hb, rfl⟩)
  have op : IsOpen (univ.pi (fun i : I => u i)) :=
    isOpen_set_pi finite_univ (fun i _ => (hu i i.2).1)
  have mem : Real.circleAverage g c r ∈ univ.pi (fun i : I => u i) := by
    intro i _
    change ContinuousLinearMap.proj (R := ℝ) i (Real.circleAverage g c r) ∈ _
    rw [← ContinuousLinearMap.circleAverage_comp_comm _ (cg.circleIntegrable hr)]
    exact (hu i i.2).2
  obtain ⟨_, ha, a, ha', rfl⟩ := mem_closure_iff.mp avg _ op mem
  exact ⟨a, sub (fun i hi => ha ⟨i,hi⟩ trivial), ha'⟩
end
variable [NormedSpace ℂ E] {V : Set ℂ}
theorem average_diff [CompleteSpace E]
    (ho : IsOpen V) (hr : 0 ≤ r) {f : ℂ → ℂ → E}
    (hf : ∀ z ∈ V, ContinuousOn (f z) (sphere c r))
    (hd : ∀ b ∈ sphere c r, DifferentiableOn ℂ (fun z => f z b) V)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ b ∈ sphere c r, ‖f z b‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (f z) c r) V := by
  classical
  let g (z : ℂ) := if z ∈ V then f z else fun _ => 0
  have cg (z) : ContinuousOn (g z) (sphere c r) := by
    unfold g; split
    · exact hf z ‹_›
    · exact continuousOn_const
  let G (z : ℂ) := Real.circleAverage (g z) c r
  let s := {u : ℂ → E | DifferentiableOn ℂ u V ∧ ∀ z ∈ V, ‖u z‖ ≤ M}
  have hs : Convex ℝ s := by
    rintro u ⟨du,bu⟩ v ⟨dv,bv⟩ a b ha hb hab
    refine ⟨(du.const_smul a).add (dv.const_smul b), fun z hz => ?_⟩
    exact mem_closedBall_zero_iff.mp (convex_closedBall (0:E) M
      (mem_closedBall_zero_iff.mpr (bu z hz))
      (mem_closedBall_zero_iff.mpr (bv z hz)) ha hb hab)
  have : (𝓝[s] G).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (average_closure hs hr cg (fun b hb => ?_))
    exact ⟨(hd b hb).congr (fun z hz => by simp [g,hz]),
      fun z hz => by simpa [g,hz] using hM z hz b hb⟩
  have diff : DifferentiableOn ℂ G V :=
    Disc.holomorphic_of_bounded ho (L := 𝓝[s] G) (F := id) (C := M) self_mem_nhdsWithin
      (fun z _ => (continuous_apply z).continuousWithinAt)
  exact diff.congr fun z hz => by simp [G,g,hz]
public structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r
namespace Loop
variable (L : Loop)
public def rim : Set ℂ := sphere L.c L.r
public def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0
public def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r
private def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r
variable {f : ℂ → E} {z : ℂ}
private lemma ne (hz : z ∉ L.rim) {b} (hb : b ∈ L.rim) : b ≠ z :=
  fun e => hz (e ▸ hb)
private lemma kernel_cont (hz : z ∉ L.rim) :
    ContinuousOn (fun b => (b - L.c) / (b - z)) L.rim :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const)
    (fun _ hb => sub_ne_zero.mpr (L.ne hz hb))
private lemma ind_local (hz : z ∉ L.rim) :
    ∀ᶠ w in 𝓝 z, w ∉ L.rim ∧ L.ind w = L.ind z := by
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with w hw
    exact ⟨(mem_ball.mp hw).ne, by simp [ind, h, mem_ball.mp hw]⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist
      (continuous_const (y := L.c)))).eventually_mem h] with w hw
    change L.r < dist w L.c at hw
    exact ⟨hw.ne', by simp [ind, h.not_gt, hw.not_gt]⟩
variable [CompleteSpace E]
private lemma avg_kernel (hz : z ∉ L.rim) (a : E) :
    Real.circleAverage (fun b => ((b - L.c) / (b - z)) • a) L.c L.r =
      L.ind z • a := by
  unfold ind
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · rw [if_pos h, one_smul]
    exact DiffContOnCl.circleAverage_smul_div (f := fun _ => a)
      ⟨differentiableOn_const _, continuousOn_const⟩ (by rwa [abs_of_pos L.pos])
  · rw [if_neg h.not_gt, zero_smul]
    rw [DiffContOnCl.circleAverage]
    · simp
    rw [abs_of_pos L.pos]
    apply DifferentiableOn.diffContOnCl
    refine ((differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
      (fun b hb => sub_ne_zero.mpr (fun e => ?_))).smul (differentiableOn_const _)
    subst b
    exact h.not_ge (closure_ball_subset_closedBall hb)
private lemma regular_eq (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    L.regular f z = L.cauchy f z - L.ind z • f z := by
  have kc := L.kernel_cont hz
  rw [regular, cauchy, ← L.avg_kernel hz,
    ← Real.circleAverage_fun_sub]
  swap
  · exact (kc.smul hf).circleIntegrable L.pos.le
  swap
  · exact (kc.smul continuousOn_const).circleIntegrable L.pos.le
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos L.pos]
  intro b hb
  dsimp only
  rw [dslope_of_ne _ (L.ne hz hb), slope_def_module, smul_smul, ← smul_sub, div_eq_mul_inv]
private lemma cauchy_diff (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    DifferentiableAt ℂ (L.cauchy f) z := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_sphere.isOpen_compl.mem_nhds hz)
  have cont : ContinuousOn (fun p : ℂ × ℂ => ((p.2 - L.c) / (p.2 - p.1)) • f p.2)
      (closedBall z r ×ˢ L.rim) := by
    exact ((continuousOn_snd.sub continuousOn_const).div
      (continuousOn_snd.sub continuousOn_fst)
      (fun _ hp => sub_ne_zero.mpr (L.ne (sub hp.1) hp.2))).smul
      (hf.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod
    (isCompact_sphere ..)).exists_bound_of_continuousOn cont
  unfold cauchy
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le
    (fun w hw => (L.kernel_cont (sub (ball_subset_closedBall hw))).smul hf) ?_
    (fun _ hw _ hb => hM (_,_) ⟨ball_subset_closedBall hw, hb⟩)
  intro b hb
  exact ((differentiableOn_const _).div (differentiableOn_id.const_sub _)
    (fun _ hw => sub_ne_zero.mpr (L.ne (sub (ball_subset_closedBall hw)) hb))).smul
    (differentiableOn_const _)
private lemma regular_diff (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (sub : L.rim ⊆ V) (hz : z ∈ V) :
    DifferentiableAt ℂ (L.regular f) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let K := closedBall z r ∪ L.rim
  have hc : IsCompact K := (isCompact_closedBall ..).union (isCompact_sphere ..)
  have hK : K ⊆ V := union_subset hball sub
  have inc : ball z r ⊆ K := subset_union_of_subset_left ball_subset_closedBall _
  have ll : LocallyLipschitzOn K f := by
    intro w hw
    obtain ⟨C,s,hs,h⟩ :=
      (hf.analyticAt (ho.mem_nhds (hK hw))).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := ll.exists_lipschitzOnWith_of_compact hc
  have d (w) (hw : w ∈ V) : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  unfold regular
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le (fun w hw =>
    (continuousOn_id.sub continuousOn_const).smul
      ((d w (hK (inc hw))).continuousOn.mono sub)) ?_ (M := L.r * C) ?_
  · intro b hb
    apply DifferentiableOn.const_smul
    refine ((d b (sub hb)).mono (inc.trans hK)).congr ?_
    intro w _
    rcases eq_or_ne b w with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro w hw b hb
    rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hb]
    apply mul_le_mul_of_nonneg_left _ L.pos.le
    rcases eq_or_ne b w with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds hw) inc) hC
    · rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv,
        ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hne), ← dist_eq_norm, mul_comm]
      exact hC.dist_le_mul b (.inr hb) w (inc hw)
private lemma tendsto_regular (hf : ContinuousOn f L.rim) :
    Tendsto (L.regular f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hf
  have lim := tendsto_dist_right_cocompact_atTop L.c
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (a := L.r * M)
      (tendsto_atTop_add_const_right _ (-L.r) lim))
  filter_upwards [lim.eventually (eventually_gt_atTop L.r)] with z hz
  have hn : z ∉ L.rim := hz.ne'
  rw [L.regular_eq hf hn, ind, if_neg hz.not_gt, zero_smul, sub_zero, cauchy,
    ← mem_closedBall_zero_iff, ← isClosed_closedBall.closure_eq]
  refine circleAverage_mem_closure (convex_closedBall ..) L.pos.le
    ((L.kernel_cont hn).smul hf) ?_
  intro b hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_div, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere.mp hb, div_mul_eq_mul_div]
  have den : dist z L.c + -L.r ≤ dist b z := by
    rw [dist_comm b]
    linarith [dist_triangle z b L.c, mem_sphere.mp hb]
  exact div_le_div₀ (mul_nonneg L.pos.le ((norm_nonneg _).trans (hM _ hb)))
    (mul_le_mul_of_nonneg_left (hM _ hb) L.pos.le) (sub_pos.mpr hz) den
end Loop
variable {ι : Type*} [Fintype ι]
theorem formula [CompleteSpace E] {f : ℂ → E} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V)
    (L : ι → Loop) (a : ι → ℂ) (sub : ∀ i, (L i).rim ⊆ V)
    (cycle : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0)
    {w : ℂ} (hw : ∀ i, w ∉ (L i).rim) :
    (∑ i, a i • (L i).cauchy f w) = (∑ i, a i * (L i).ind w) • f w := by
  have cont (i) := hf.continuousOn.mono (sub i)
  let G (z) := ∑ i, a i • (L i).regular f z
  have eq (z) (hz : ∀ i, z ∉ (L i).rim) :
      G z = (∑ i, a i • (L i).cauchy f z) - (∑ i, a i * (L i).ind z) • f z := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).regular_eq (cont i) (hz i), smul_sub, smul_smul]
  have lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ((L i).tendsto_regular (cont i)).const_smul (a i))
  have diff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · exact DifferentiableAt.fun_sum fun i _ =>
        ((L i).regular_diff ho hf (sub i) hz).const_smul _
    · have hn (i) : z ∉ (L i).rim := fun hb => hz (sub i hb)
      have d : DifferentiableAt ℂ (fun b => ∑ i, a i • (L i).cauchy f b) z :=
        DifferentiableAt.fun_sum fun i _ => ((L i).cauchy_diff (cont i) (hn i)).const_smul _
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr (fun i => (L i).ind_local (hn i))] with b hb
      rw [eq b (fun i => (hb i).1)]
      simp only [fun i => (hb i).2, cycle z hz, zero_smul, sub_zero]
  exact sub_eq_zero.mp ((eq w hw).symm.trans (diff.apply_eq_of_tendsto_cocompact w lim))
variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}
public def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y
variable [FiniteDimensional ℂ E] {f : ℂ → E}
private lemma loop_approx (L : Loop) (hf : ContinuousOn f L.rim)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, g y ∉ L.rim)
    (extn : TestContour n g p d f L) :
    PolyApprox (n-1) g p d (fun y => L.cauchy f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  change _ ∈ {q | PolyApprox (n-1) g p d q}
  rw [← (PolyApprox.isClosed _ g hp d).closure_eq]
  unfold Loop.cauchy
  refine average_closure (PolyApprox.convex ..) L.pos.le
    (fun y => (L.kernel_cont (hg y)).smul hf) ?_
  intro b hb
  obtain ⟨Q, hQ, hQb, hcost⟩ := extn b hb
  obtain ⟨P, hP, hdiv⟩ := hQ.divide b
  refine ⟨_, hP.const_smul (b - L.c), fun y => ?_⟩
  have ne : b - g y ≠ 0 := sub_ne_zero.mpr (L.ne (hg y) hb)
  have eq :
      ((b - L.c) / (b - g y)) • f b - (b - L.c) • P (g y) =
        ((b - L.c) / (b - g y)) • Q (g y) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub, ← hQb,
      ← neg_sub (Q (g y)) (Q b), ← hdiv, ← neg_smul, neg_sub, smul_smul, div_mul_cancel₀ _ ne]
  rw [eq, map_smul_eq_mul, norm_div, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hb]
  exact hcost y
public structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0
public structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1
variable {L : ι → Loop} {a : ι → ℂ}
theorem Cycle.approx (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, Inside L a (g y))
    (extn : ∀ i, TestContour n g p d f (L i)) :
    PolyApprox (n-1) g p (fun y => Fintype.card ι * d y) (fun y => f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  have eq (y) : ∑ i, a i • (L i).cauchy f (g y) = f (g y) := by
    rw [formula hc.op hf L a hc.sub hc.vanishing (hg y).off, (hg y).ind, one_smul]
  have approx (i) := (loop_approx (L i) (hf.continuousOn.mono (hc.sub i)) hp
    (fun y => (hg y).off i) (extn i)).smul (a i)
  simpa [eq, hc.norm] using PolyApprox.sum Finset.univ (fun i _ => approx i)
variable {A : Finset ℂ} {J K : Set (U A)} {N : U A → Seminorm ℂ E} {x : U A}
theorem Cycle.interpolate (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    {m : ℕ} (hm : 0 < m) {B e : ℝ} (he : 0 ≤ e)
    (extn : Extends J N n B)
    (sub : K ⊆ J) (hx : x ∈ K)
    (subJ : V ⊆ (fun z : U A => (z : ℂ)) '' J)
    (enclosed : ∀ y ∈ K, Inside L a y)
    (cost : ∀ i (b : U A), (b : ℂ) ∈ (L i).rim → ∀ y ∈ K,
      (L i).r / dist b y * ((dist y x / dist b x) ^ m * (B * N b (f b))) ≤ e) :
    ∃ P, Poly (m + n - 1) P ∧ P x = f x ∧
      ∀ y ∈ K, N y (f y - P y) ≤ Fintype.card ι * e := by
  classical
  let d (y : K) := if y.val = x then 0 else e
  let g (y : K) := (y.val : ℂ)
  have test (i) : TestContour (m + n) g (fun y => N y) d f (L i) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := subJ (hc.sub i hz)
    obtain ⟨Q,hQ,hQb,hQcost⟩ := extn.poly hb (f b)
    have pow : Poly m (fun z : ℂ => ((z - x) / ((b : ℂ) - x)) ^ m) :=
      (Poly.pow_id m).comp_linear
        ((Poly.id.sub (Poly.const _)).mul_const _)
    refine ⟨_, pow.smul hQ, ?_, ?_⟩
    · have ne := (L i).ne ((enclosed x hx).off i) hz
      rw [hQb, div_self (sub_ne_zero.mpr ne), one_pow, one_smul]
    · rintro ⟨y,hy⟩
      rw [map_smul_eq_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
      dsimp only [d,g]
      split
      · subst y; simp [hm.ne']
      refine le_trans ?_ (cost i b hz y hy)
      simp only [Subtype.dist_eq]
      gcongr
      · exact div_nonneg (L i).pos.le dist_nonneg
      · exact hQcost y (sub hy)
  obtain ⟨P, hP, hcost⟩ := hc.approx (g := g) (p := fun y => N y) hf (fun y => extn.sep (sub y.prop))
    (fun y => enclosed y y.prop) test
  refine ⟨P,hP,?_,?_⟩
  · refine (sub_eq_zero.mp (extn.sep (sub hx) _ (le_antisymm ?_ (apply_nonneg ..)))).symm
    simpa [d,g] using hcost ⟨x,hx⟩
  · intro y hy
    exact (hcost ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left (by unfold d; split <;> simp [he]) (by positivity))
end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

-- MumfordTate.L.MatSeries
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric
section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}
theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl
theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz
theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..
@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp
@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp
theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]
@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..
theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..
theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]
variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]
theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial
theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)
theorem _root_.AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)
theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)
theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring
theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]
theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n
open Real
theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)
theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)
public abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)
variable (m : ℕ)
section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]
theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]
@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]
omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end
theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]
variable [DecidableEq I]
theorem _root_.AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit
theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h h.op_unit_inv]
  simp only [Units.mul_inv, germJet_one]
variable {B : Base} {u v : B.plane → GL I ℂ}
public abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val
theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl
theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)
theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  _root_.mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)
theorem _root_.AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h
theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h k.localMat_inv).symm
theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]
theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]
end
variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)
theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
namespace Tape
variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))
theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]
theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]
theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]
theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- Curves.Continuation.Accuracy
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}
public structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h
theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this
private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith
private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]
public structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}
theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    rw [show (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j) = v i by simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul]; exact (Finset.sum_ite_eq Finset.univ i (fun j : Fin m => v j)).trans (if_pos (Finset.mem_univ i))]
    simpa [len] using hv i
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw
theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _
omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

-- Curves.Continuation.Localization
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open scoped Pointwise
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}
namespace System
variable (s : System A ι)
public def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}
lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩
lemma atoms_pow (hx : InCore R x) (i k : ℕ) :
    s.atoms R i x x ^ k ⊆ s.atoms R (k*i) x x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact fun a ha => ⟨_, .refl hx, (show a = 1 from ha).trans (s.refl _).symm⟩
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    exact Set.mul_subset_iff.mpr fun a ha b hb => s.mul_atoms le_rfl a ha b (ih hb)
lemma backward_test (x : U A) (hY : 0 ≤ Y)
    (hs : s.Control (testRadius R Y) (h / (overhead R * Y))) :
    Test R Y h (fun _ => normSeminorm ℂ _) (fun y (p : πpath x y) => s.T p.symm) where
  extn := .norm (Real.one_le_exp (by positivity))
  analytic {y} p := by
    simp only [πpath.symm_of_trans, direct_symm, s.trans]
    exact analyticAt_const.op_mul (s.backward_center y)
  growth hp := (hs.short hp.symm).trans <| Real.exp_le_exp.mpr (by
    rw [← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity))
public structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹
lemma exists_backwardGauge [KernelClaim]
    (hg : Geometry A R)
    (hx : InCore R x)
    (hl : 1000 * overhead R * (t + 1) ≤ X)
    (hm : X^20 ≤ m)
    (hs : s.Control (exp (X^20)) (2 * (m / X^20))) :
    Nonempty (s.BackwardGauge R X t m x) := by
  obtain ⟨Y,h,r⟩ := Room.exists_room (hg.one_le.trans (overhead_ge hg.one_le)) hl hm
  obtain ⟨K⟩ := KernelClaim.packet hg r.one_le_Y r.hlarge
  have ht := hs.restrict (testRadius_pos R Y) (Real.exp_le_exp.mpr r.testing)
  obtain ⟨P,hp,_,herr⟩ :=
    K.localize hx (s.backward_test x r.Ypos.le (ht.weaken r.slope))
  let L := pathLen (overhead R) Y t
  have bound {y w : U A} {p : πpath y w} (hshort : Short R L p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    ((ht.restrict hg.pos (testRadius_ge hg.one_le r.one_le_Y)).short hshort).trans
      (Real.exp_le_exp.mpr r.charge)
  have lite {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    bound (hshort.mono_length (Nat.le_add_right ..))
  have short {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      Short R L (p.trans q.symm) :=
    hshort.trans (K.short hq).symm
  have atom {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      s.T (p.trans q.symm) ∈ s.atoms R L y x :=
    ⟨_, short hshort q hq, rfl⟩
  have packet {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      K.Matches (fun q : πpath x w => s.T (p.trans q.symm)) (P w * s.T p) := by
    refine ⟨fun q hq => bound (short hshort q hq), ?_⟩
    simp only [s.trans, ← Matrix.smul_mul, ← Matrix.sum_mul, ← Matrix.sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul (herr w hshort.target)
      (lite hshort) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith only [hh, mul_le_mul_of_nonneg_right r.one_le_Y hh]
  refine ⟨P, _, hp, r.degree, L, _, r.length, ?_, ?_, ?_⟩
  · exact fun hshort => (lite hshort).trans (Real.exp_le_exp.mpr
      ((div_le_self (by positivity) (by norm_num)).trans r.h_le_m))
  · exact fun hshort => ((packet hshort).approx r.one_le_D r.Ylarge r.hlarge
      (atom hshort)).mono r.cost r.prec
  · intro w hw hd
    have hshort := hw.short.mono_length (Nat.le_add_left _ t)
    obtain ⟨hu, ha⟩ := (packet hshort).approx_inv r.one_le_D r.Ylarge r.hlarge
      (atom hshort) hx hw.target hd opNorm_one_le
      (by rw [Path.Homotopic.Quotient.trans_symm, s.refl])
    rw [s.forward_coe, nonsing_inv_eq_ringInverse]
    exact ⟨hu, (ha.widen (s.atoms_pow hx L _)).mono r.cost r.prec⟩
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- Curves.Localization.Carrier
section
noncomputable section
open Set Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}
section
namespace GridPoint
variable {D H : ℕ}
lemma exists_near (z : ℂ) (hD : 0 < D) (hH : ‖z‖ * D + 1 ≤ (H : ℝ)) :
    ∃ w, GridPoint D H w ∧ dist z w ≤ 1 / D := by
  let t := z * D
  have ht : ‖t‖ + 1 ≤ (H : ℝ) := by simpa [t] using hH
  have hr (a : ℝ) (ha : |a| ≤ ‖t‖) : |round a| ≤ (H : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (round a : ℝ) a
    rw [abs_sub_comm (round a : ℝ)] at h
    have : |(round a : ℝ)| ≤ (H : ℝ) := by linarith [abs_sub_round a]
    exact_mod_cast this
  let w : ℂ := ↑(round t.re) + ↑(round t.im) * Complex.I
  refine ⟨w / D, ⟨_, _, hr _ (Complex.abs_re_le_norm t),
    hr _ (Complex.abs_im_le_norm t), rfl⟩, ?_⟩
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : z - w / D = (t - w) / D := by rw [sub_div, mul_div_cancel_right₀ z hne]
  rw [dist_eq_norm, he, norm_div, Complex.norm_natCast]
  gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (abs_sub_round t.re) (abs_sub_round t.im)
  rw [add_halves] at h
  simpa [w] using h
public def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D
@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]
lemma card_points (D H : ℕ) :
    (points D H).card ≤ (2 * H + 1) ^ 2 := by
  have h : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, h, pow_two]
end GridPoint
variable {V : U A → Prop} {E : U A → U A → Prop}
lemma Link.subdivide (hn : 0 < n) (hd : segment ℝ (x : ℂ) y ⊆ U A)
    (hv : ∀ u : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y → V u)
    (he : ∀ u v : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y →
      (v : ℂ) ∈ segment ℝ (x : ℂ) y → dist u v ≤ dist x y / n → E u v) :
    Link V E n (direct x y) := by
  let γ := segPathRep x y hd
  have hγ (a) : (γ a : ℂ) ∈ segment ℝ (x : ℂ) y := segPathRep_mem ..
  have h : Link V E n (direct x (γ 1)) := by
    refine iterate_unit (fun k t => Link V E k (direct x (γ t))) hn ?_ ?_
    · rw [γ.source, direct_refl]
      exact Link.refl
    · intro k _ a b _ hab hk
      have h : dist (γ a) (γ b) ≤ dist x y / n := by
        rw [Subtype.dist_eq, segPathRep_apply, segPathRep_apply, Path.segment_apply,
          Path.segment_apply, dist_lineMap_lineMap]
        change dist a b * dist x y ≤ dist x y / n
        exact (mul_le_mul_of_nonneg_right hab dist_nonneg).trans_eq (by ring)
      rw [← direct_trans (convex_segment ..) hd (left_mem_segment ..) (hγ a) (hγ b)]
      exact hk.step (fun _ => hv _ (hγ a)) (he _ _ (hγ a) (hγ b) h)
  rwa [γ.target] at h
lemma Link.snap (hp : Link V E n p) (hx : V x) (hy : V y)
    {W : U A → Prop} {F : U A → U A → Prop} (f : U A → U A)
    (hv : ∀ x, V x → W (f x))
    (he : ∀ x y, E x y →
      F (f x) (f y) ∧ (direct x y).trans (direct y (f y)) =
        (direct x (f x)).trans (direct (f x) (f y)))
    (hx' : F x (f x)) (hy' : F (f y) y) :
    Link W F (n + 2) p := by
  have h : Link W F (n + 1) (p.trans (direct y (f y))) := by
    clear hy hy'
    induction hp with
    | refl => rw [refl_trans]; exact .one hx'
    | @step n y z p hp hy e ih =>
      obtain ⟨h, heq⟩ := he _ _ e
      have hy : V y := by
        cases hp with
        | refl => exact hx
        | step => exact hy (Nat.zero_lt_succ _)
      rw [trans_assoc, heq, ← trans_assoc]
      exact ih.step (fun _ => hv _ hy) h
  have h' := h.step (fun _ => hv _ hy) hy'
  rwa [trans_assoc, ← direct_symm y (f y), trans_symm, trans_refl] at h'
variable {ε : ℝ}
private def narrow (A : Finset ℂ) (R ε : ℝ) (x y : U A) : Prop :=
  InCore (2 * R) x ∧ InCore (2 * R) y ∧ dist x y ≤ ε / 50
private lemma Short.narrowLink (hp : Short R n p) (hR : 0 < R) (hε : 0 < ε) :
    Link (InCore (2 * R)) (narrow A R ε) (n * ⌈100 * R / ε⌉₊) p := by
  let m := ⌈100 * R / ε⌉₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : 100 * R ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  induction hp with
  | refl => rw [zero_mul]; exact .refl
  | @step n y z _ _ e ih =>
    rw [Nat.succ_mul]
    have hd : dist y z ≤ 2 * R := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [e.source.norm_le, e.target.norm_le])
    have hd' : dist y z / m ≤ ε / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    refine ih.trans (Link.subdivide hm e.segment_subset (fun _ => e.segment_core) ?_)
      (e.segment_core (left_mem_segment ..))
    exact fun _ _ hu hv huv => ⟨e.segment_core hu, e.segment_core hv, huv.trans hd'⟩
lemma Short.refine_net (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R)
    (h : ∀ x : U A, InCore (2 * R) x → ∃ y, V y ∧ dist x y ≤ ε / 100) :
    Link V (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  choose! f hf hfd using h
  have hr : 0 < R := by linarith
  have he (u) (hu : InCore (2 * R) u) : Edge (4 * R) u (f u) := by
    rw [show 4 * R = 2 * (2 * R) by ring]
    apply Edge.of_close hu (by linarith)
    rw [mul_comm 2 R, ← div_div]
    linarith [hfd u hu]
  have hx := hp.source.mono hr (show R ≤ 2 * R by linarith)
  have hy := hp.target.mono hr (show R ≤ 2 * R by linarith)
  refine (hp.narrowLink hr hε).snap hx hy f hf ?_ ⟨he _ hx, by linarith [hfd x hx]⟩
    ⟨(he _ hy).symm, by rw [dist_comm]; linarith [hfd y hy]⟩
  rintro u v ⟨hu, hv, hd⟩
  have hd' : dist (f u) (f v) ≤ ε / 25 := by
    linarith [dist_triangle (f u) u (f v), dist_triangle u v (f v),
      hfd u hu, hfd v hv, dist_comm u (f u)]
  have e : Edge (2 * R) u v := .of_dist hu hv (by
    rw [mul_comm 2 R, ← div_div]; linarith)
  have e' : Edge (4 * R) (f u) (f v) :=
    .of_dist (he _ hu).target (he _ hv).target (by
      rw [mul_comm 4 R, ← div_div]; linarith)
  exact ⟨⟨e', by linarith⟩,
    (e.direct_trans (he _ hv)).trans ((he _ hu).direct_trans e').symm⟩
lemma Short.refine (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R) :
    Link (fun x => GridPoint ⌈100 / ε⌉₊ ⌈500 * R / ε⌉₊ x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  refine hp.refine_net hR hε hεR ?_
  intro z hz
  let D := ⌈100 / ε⌉₊
  have hD : 0 < D := by unfold D; positivity
  have hε' : ε ≤ 1 := hεR.trans (one_div_le_one_div_of_le one_pos hR |>.trans (by norm_num))
  have hlo : 100 ≤ ε * D := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  have hhi : (D : ℝ) ≤ 200 / ε := calc
    _ ≤ 100 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  have hz' : ‖(z : ℂ)‖ * D + 1 ≤ 500 * R / ε := calc
    _ ≤ 2 * R * (200 / ε) + 1 := by gcongr; exact hz.norm_le
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      linarith
  obtain ⟨w, hw, hd⟩ := GridPoint.exists_near z hD (hz'.trans (Nat.le_ceil _))
  have hd' : dist (z : ℂ) w ≤ ε / 100 :=
    hd.trans ((div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr (by linarith))
  have hw' : w ∈ U A := by
    apply hz.ball_subset
    rw [Metric.mem_ball', mul_comm 2 R, ← div_div]
    linarith
  exact ⟨⟨w, hw'⟩, hw, hd'⟩
end
namespace CarrierProof
open AffineMap
private def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)
variable {s : ℝ} {a u v : ℂ}
private lemma rad_dist (hs : 0 ≤ s) (hu : 0 < dist u a) :
    dist (rad s a u) a = s := by
  rw [rad, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm a, div_mul_cancel₀ _ hu.ne']
private lemma abs_mul_of_nonneg_right (b : ℝ) (hs : 0 ≤ s) :
    |b * s| = |b| * s := by rw [abs_mul, abs_of_nonneg hs]
private lemma rad_move (s) (hu : 0 < dist u a) :
    dist u (rad s a u) = |dist u a - s| := by
  rw [rad, dist_right_lineMap, Real.norm_eq_abs, dist_comm a,
    ← abs_mul_of_nonneg_right _ hu.le, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne']
private lemma rad_pair (hs : 0 ≤ s) (hu : 0 < dist u a)
    (h : dist u v ≤ dist u a / 20) :
    dist (rad s a u) (rad s a v) ≤ s / 10 := by
  have hv : 0 < dist v a := by linarith [dist_triangle u v a]
  let t := s / dist u a
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * dist u a = s := div_mul_cancel₀ _ hu.ne'
  have huv : t * dist u v ≤ s / 20 := by
    simpa only [← mul_div_assoc, ht'] using mul_le_mul_of_nonneg_left h ht
  have h₁ : dist (lineMap a u t) (lineMap a v t) = t * dist u v := by
    rw [lineMap_apply_module, lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  have h₂ : dist (lineMap a v t) (rad s a v) = t * |dist v a - dist u a| := by
    rw [rad, dist_lineMap_lineMap, Real.dist_eq, dist_comm a,
      ← abs_mul_of_nonneg_right _ hv.le, sub_mul, div_mul_cancel₀ _ hv.ne',
      ← ht', ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine (dist_triangle _ (lineMap a v t) _).trans ?_
  rw [show rad s a u = lineMap a u t from rfl, h₁, h₂, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le u v a) ht]
private lemma tr (u v w : ℂ) : dist u w ≤ dist u v + dist v w := dist_triangle u v w
private lemma tl (u v w : ℂ) : dist u w ≤ dist v u + dist v w := dist_triangle_left u w v
private lemma tt (u v w : ℂ) : dist u w ≤ dist u v + dist w v := dist_triangle_right u w v
private lemma gap (u v : ℂ) : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using tr u v 0
private lemma gap' (u v : ℂ) : ‖v‖ ≤ dist u v + ‖u‖ := by rw [dist_comm]; exact gap v u
private structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ ((R) * 19 / 20)
  dist_ge (a : ℂ) : a ∈ A → (1 / (R) * 21 / 20) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) →
    u = rad (1 / (R) * 21 / 20) a x
  far : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ → u = rad ((R) * 19 / 20) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10
private lemma exists_clip (g : Geometry A R) (x : U A) :
    ∃ u, Clip R x u := by
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  by_cases hf : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖
  · have h0 : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
    let u := rad ((R) * 19 / 20) 0 x
    have hu : ‖u‖ = ((R) * 19 / 20) := by rw [← dist_zero_right]; exact rad_dist (by linarith) h0
    refine ⟨u, hu.le, ?_, ?_, fun _ => rfl, ?_⟩
    · intro a ha
      linarith [gap u a, g.norm_le ha]
    · intro a ha hd
      exfalso
      linarith [gap x a, g.norm_le ha]
    · intro hx a ha
      unfold u
      rw [rad_move _ h0, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hf)]
      linarith [gap x a, g.norm_le ha, hx.norm_le]
  by_cases h : ∃ a ∈ A, dist (x : ℂ) a ≤ (1 / (R) * 21 / 20)
  · obtain ⟨a, ha, hd⟩ := h
    have hp := dist_pos_puncture x ha
    let u := rad (1 / (R) * 21 / 20) a x
    have hu : dist u a = (1 / (R) * 21 / 20) := rad_dist (by linarith) hp
    have hu' : ‖u‖ ≤ ((R) * 19 / 20) := by linarith [gap u a, g.norm_le ha]
    have hs (b) (hb : b ∈ A) (hne : a ≠ b) : 4 * (1 / R) ≤ dist a b := by
      rw [← mul_div_assoc, mul_one]
      exact g.sep ha hb hne
    refine ⟨u, hu', ?_, ?_, fun h => (hf h).elim, ?_⟩
    · intro b hb
      by_cases h : a = b
      · subst b; exact hu.ge
      · linarith [hs b hb h, tl a u b]
    · intro b hb hd'
      have he : a = b := by
        by_contra h
        linarith [hs b hb h, tl a x b]
      rw [← he]
    · intro hx b hb
      unfold u
      rw [rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [hx.le_dist ha, hx.le_dist hb]
  · push Not at h
    refine ⟨x, le_of_not_ge hf, fun a ha => (h a ha).le, ?_, fun h => (hf h).elim, ?_⟩
    · exact fun a ha hd => ((h a ha).not_ge hd).elim
    · intro hx a ha; rw [dist_self]; positivity
private structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt
private lemma exists_mark (g : Geometry A R) (x : U A) :
    Nonempty (Mark R x) := by
  obtain ⟨c, hc⟩ := exists_clip g x
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  have h2 : 100 ≤ R ^ 2 := hr.trans (le_self_pow₀ g.one_le (by decide))
  have h3 : (⌈R ^ 3⌉₊ : ℝ) ≤ 2 * (R ^ 3) :=
    (Nat.ceil_lt_add_one (pow_nonneg g.pos.le 3)).le.trans
      (by linarith [one_le_pow₀ (n := 3) g.one_le])
  have h4 : 1 ≤ R ^ 4 := one_le_pow₀ g.one_le
  have hb : ‖c‖ * (⌈R ^ 3⌉₊ : ℝ) + 1 ≤ R ^ 5 := calc
    _ ≤ R * (2 * (R ^ 3)) + 1 := by gcongr; linarith [hc.norm]
    _ ≤ R ^ 4 * 3 := by linarith
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr; linarith
  have hr' := g.pos
  obtain ⟨z, hz, hd⟩ := GridPoint.exists_near c (by positivity) (hb.trans (Nat.le_ceil _))
  have hd' : dist c z ≤ 1 / R / 100 := by
    rw [div_div]
    have h : R * 100 ≤ R ^ 3 := by rw [pow_succ, mul_comm _ R]; gcongr
    exact hd.trans (one_div_le_one_div_of_le (by positivity) (h.trans (Nat.le_ceil _)))
  have hn : ‖z‖ ≤ R := by
    linarith only [hr, hi', gap' c z, hc.norm, hd']
  have hs (a) (ha : a ∈ A) : 1 / R ≤ dist z a := by
    linarith only [tr c z a, hc.dist_ge a ha, hd', hi]
  exact ⟨⟨⟨z, mem_U_of_separated hr' hs⟩, hz, c, hc, hd', hn, fun {_} => hs _⟩⟩
private lemma edge_of_left (hx : InCore R x) (hy : InCore R y)
    (h : ∀ a ∈ A, dist (x : ℂ) y ≤ dist (x : ℂ) a / 3) :
    Edge R x y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, dist_pos_puncture x ha]
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, tr x y a]
private lemma Mark.close (M : Mark R x) (hx : InCore R x) (ha : a ∈ A) :
    dist (x : ℂ) M.pt ≤ dist (x : ℂ) a / 9 := by
  linarith [tr x M.c M.pt, M.clip.close hx a ha, M.snap, hx.le_dist ha, dist_pos_puncture x ha]
private lemma Mark.edge (M : Mark R x) (hx : InCore R x) :
    Edge R x M.pt :=
  edge_of_left hx M.core fun _ ha => by linarith [M.close hx ha, dist_pos_puncture x ha]
private structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32
private lemma Tiny.symm (h : Tiny x y) : Tiny y x :=
  ⟨fun ha => (dist_comm ..).trans_le (h.right ha),
    fun ha => (dist_comm ..).trans_le (h.left ha)⟩
private structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s
private lemma Square.symm {M : Mark R x} {N : Mark R y} (h : Square M N) :
    Square N M := by
  obtain ⟨s, hs, hU, hx, hy, hM, hN⟩ := h.hull
  exact ⟨h.edge.symm, s, hs, hU, hy, hx, hN, hM⟩
private lemma Tiny.mem (h : Tiny x y) : (y : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => by linarith [h.left ha, dist_pos_puncture x ha]
private lemma square_core (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (hx : InCore R x) (hy : InCore R y) : Square M N := by
  have hN (a) (ha : a ∈ A) : dist (x : ℂ) N.pt ≤ dist (x : ℂ) a / 6 := by
    linarith [tr x y N.pt, h.left ha, N.close hy ha, tl y x a, dist_pos_puncture x ha]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, (M.edge hx).mem_bubble, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith [tl M.pt x N.pt, M.close hx ha, hN a ha, tr x M.pt a, dist_pos_puncture x ha]
  · intro a ha; linarith [hN a ha, dist_pos_puncture x ha]
private lemma square_hole (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (ha : a ∈ A) (hx : dist (x : ℂ) a < 1 / R) : Square M N := by
  have hp := dist_pos_puncture x ha
  have hx' : dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith
  have hy' : dist (y : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith [h.left ha, tl y x a]
  have hd : dist M.c N.c ≤ (1 / (R) * 21 / 20) / 10 := by
    rw [M.clip.hole a ha hx', N.clip.hole a ha hy']
    exact rad_pair (by linarith) hp (by linarith [h.left ha])
  have hxmov : dist (x : ℂ) M.c = (1 / (R) * 21 / 20) - dist (x : ℂ) a := by
    rw [M.clip.hole a ha hx', rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  have hp' := hp.trans hx
  have hN : dist M.c N.pt ≤ (1 / R) / 8 := by
    linarith only [hp', hd, N.snap, tr M.c N.c N.pt]
  have e : Edge R M.pt N.pt := .of_dist M.core N.core (by
    rw [Subtype.dist_eq]
    linarith only [hp', tl M.pt M.c N.pt, M.snap, hN])
  refine ⟨e, _, convex_ball M.c (1 / (R) * 21 / 20), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz h => (M.clip.dist_ge z h).not_gt (Metric.mem_ball'.mp hz)
  · rw [Metric.mem_ball, hxmov]; linarith only [hp]
  · rw [Metric.mem_ball]
    linarith only [tl y x M.c, hxmov, hp, h.left ha]
  · rw [Metric.mem_ball']; linarith only [M.snap, hp']
  · rw [Metric.mem_ball']; linarith only [hN, hp']
private lemma square_far (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (g : Geometry A R) (hne : A.Nonempty) (hx : R < ‖(x : ℂ)‖) :
    Square M N := by
  have hr := g.large
  have hs : (1 / R) / 100 ≤ R / 100 := by
    linarith [one_div_le_one_div_of_le one_pos g.one_le]
  have hp : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
  have hxy : dist (x : ℂ) y ≤ ‖(x : ℂ)‖ / 20 := by
    obtain ⟨a, ha⟩ := hne
    have ht := tt x 0 a
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [h.left ha, g.norm_le ha]
  have hx' : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ := by linarith
  have hy' : ((R) * 19 / 20) ≤ ‖(y : ℂ)‖ := by linarith [gap x y]
  have hd : dist M.c N.c ≤ ((R) * 19 / 20) / 10 := by
    rw [M.clip.far hx', N.clip.far hy']
    exact rad_pair (by linarith) hp (by rwa [dist_zero_right])
  have hxmov : dist (x : ℂ) M.c = ‖(x : ℂ)‖ - ((R) * 19 / 20) := by
    rw [M.clip.far hx', rad_move _ hp, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hx')]
  have he : dist (M.pt : ℂ) N.pt ≤ R / 8 := by
    linarith only [tl M.pt M.c N.pt, tr M.c N.c N.pt, M.snap, N.snap, hr, hs, hd]
  have hM (a) (ha : a ∈ A) : dist (x : ℂ) M.pt ≤ dist (x : ℂ) a - R / 2 := by
    linarith only [tr x M.c M.pt, M.snap, hxmov, gap x a, g.norm_le ha, hr, hs]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, mem_bubble.mpr ?_, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith only [he, tr x M.pt a, hM a ha, hr]
  · intro a ha; linarith only [hM a ha, hr]
  · intro a ha; linarith only [tr x M.pt N.pt, hM a ha, he, hr]
private lemma square (g : Geometry A R) (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
    Square M N := by
  by_cases hne : A.Nonempty
  · have half {x y : U A} (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
        InCore R x ∨ Square M N := by
      by_cases hf : R < ‖(x : ℂ)‖
      · exact .inr (square_far M N h g hne hf)
      by_cases hh : ∃ a ∈ A, dist (x : ℂ) a < 1 / R
      · obtain ⟨_, ha, hx⟩ := hh
        exact .inr (square_hole M N h ha hx)
      exact .inl ⟨not_lt.mp hf, fun ha => not_lt.mp fun hx => hh ⟨_, ha, hx⟩⟩
    exact (half M N h).elim (fun hx =>
      (half N M h.symm).elim (square_core M N h hx) Square.symm) id
  · exact ⟨edge_of_left M.core N.core (fun a ha => (hne ⟨a, ha⟩).elim),
      univ, convex_univ, fun z _ hz => hne ⟨z, hz⟩, trivial, trivial, trivial, trivial⟩
private lemma Square.eq_direct {M : Mark R x} {N : Mark R y} (h : Square M N) :
    (direct M.pt x).trans ((direct x y).trans (direct y N.pt)) = direct M.pt N.pt := by
  obtain ⟨_, hs, hU, hx, hy, hM, hN⟩ := h.hull
  rw [direct_trans hs hU hx hy hN, direct_trans hs hU hM hx hN]
private lemma tiny_link (e : Edge R x y) :
    Link (fun _ => True) Tiny 32 (direct x y) := by
  have hmargin (u : U A) (hu : (u : ℂ) ∈ segment ℝ (x : ℂ) y)
      (a) (ha : a ∈ A) : dist x y ≤ dist (u : ℂ) a := by
    have hd : dist (x : ℂ) u ≤ dist x y :=
      Metric.mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hu)
    linarith [e.left ha, tr x u a]
  refine Link.subdivide (by decide) e.segment_subset (by simp) ?_
  intro u v hu hv hd
  norm_num at hd
  exact ⟨fun ha => hd.trans (by gcongr; exact hmargin u hu _ ha),
    fun ha => hd.trans (by gcongr; exact hmargin v hv _ ha)⟩
private lemma stable {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (hstep : ∀ n, ∀ x ∈ s, P n x → P (n + 1) x) :
    ∃ n ≤ s.card, ∀ x ∈ s, P (n + 1) x → P n x := by
  classical
  by_contra! h
  have hlo (n : ℕ) (hn : n ≤ s.card + 1) : n ≤ (s.filter (P n)).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x, hx, hx', hx''⟩ := h n (by omega)
      refine Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_, ?_⟩)
      · intro y hy
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy, hstep n y hy hy'⟩
      · exact fun hh => hx'' (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hx, hx'⟩))).2
  exact Nat.not_succ_le_self _ ((hlo _ le_rfl).trans (Finset.card_filter_le ..))
private lemma tiny_induction (P : U A → Prop) (hx : P x)
    (hstep : ∀ x y, Tiny x y → P x → P y) :
    ∀ y, P y := by
  have hlink {x y : U A} {n : ℕ} {p : πpath x y}
      (h : Link (fun _ => True) Tiny n p) (h₀ : P x) : P y := by
    induction h with
    | refl => exact h₀
    | step _ _ h ih => exact hstep _ _ h ih
  have hshort {y : U A} {p : πpath x y} {R : ℝ} {n : ℕ} (h : Short R n p) : P y := by
    induction h with
    | refl => exact hx
    | step _ e ih => exact hlink (tiny_link e) ih
  intro y
  obtain ⟨_, _, _, h⟩ := exists_short (direct x y)
  exact hshort h
variable {b : U A}
private lemma marker_nodes (g : Geometry A R) (M : ∀ x : U A, Mark R x) :
    ∃ s : Finset (U A), (s.card : ℝ) ≤ R ^ 12 ∧
      ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y := by
  classical
  let t := GridPoint.points ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊
  let s := (t.image (toU A)).filter fun y => ∃ x, (M x).pt = y
  refine ⟨s, ?_, ?_⟩
  · have h : s.card ≤ (2 * ⌈R ^ 5⌉₊ + 1) ^ 2 :=
      (Finset.card_filter_le ..).trans
        (Finset.card_image_le.trans (GridPoint.card_points ..))
    have h' : 2 * (⌈R ^ 5⌉₊ : ℝ) + 1 ≤ R ^ 6 := calc
      _ ≤ R ^ 5 * 5 := by
        linarith [Nat.ceil_lt_add_one (pow_nonneg g.pos.le 5),
          one_le_pow₀ (n := 5) g.one_le]
      _ ≤ _ := by
        rw [pow_succ _ 5]
        exact mul_le_mul_of_nonneg_left (by linarith [g.large]) (pow_nonneg g.pos.le _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (pow_mul R 6 2).symm
  · intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨_, (GridPoint.mem_points _).mpr (M x).grid, toU_coe _⟩
private lemma stems (g : Geometry A R) (hb : InCore R b) (M : ∀ x : U A, Mark R x)
    (s : Finset (U A)) (hs : ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y) :
    ∃ n ≤ s.card + 1, ∃ j : ∀ y, πpath b y,
      j (M b).pt = direct b (M b).pt ∧ ∀ y ∈ s, Link (Vertex R b) (Edge R) n (j y) := by
  classical
  let P (n : ℕ) (y : U A) :=
    ∃ p : πpath b y, Link (Vertex R b) (Edge R) (n + 1) p
  have hstep : ∀ n, ∀ y ∈ s, P n y → P (n + 1) y := by
    intro n y hy
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    rintro ⟨_, hp⟩
    exact ⟨_, hp.step (fun _ => .inr (M x).grid) (.refl (M x).core)⟩
  obtain ⟨n, hn, hstab⟩ := stable s P hstep
  have hbase : Link (Vertex R b) (Edge R) (n + 1) (direct b (M b).pt) :=
    (Link.one ((M b).edge hb)).mono_length (Nat.succ_pos n) (.inr (M b).grid) (.refl (M b).core)
  have hreach : ∀ x, P n (M x).pt := by
    refine tiny_induction _ (x := b) ⟨_, hbase⟩ ?_
    rintro x y h ⟨_, hp⟩
    exact hstab _ ((hs _).mpr ⟨y, rfl⟩)
      ⟨_, hp.step (fun _ => .inr (M x).grid) (square g (M x) (M y) h).edge⟩
  have hj (y : U A) : ∃ p : πpath b y, (y = (M b).pt → p = direct b y) ∧
      (y ∈ s → Link (Vertex R b) (Edge R) (n + 1) p) := by
    by_cases he : y = (M b).pt
    · subst y; exact ⟨_, fun _ => rfl, fun _ => hbase⟩
    by_cases hy : y ∈ s
    · obtain ⟨x, rfl⟩ := (hs y).mp hy
      obtain ⟨p, hp⟩ := hreach x
      exact ⟨p, fun h => (he h).elim, fun _ => hp⟩
    exact ⟨direct b y, fun _ => rfl, fun h => (hy h).elim⟩
  choose j h₁ h₂ using hj
  exact ⟨n + 1, by omega, j, h₁ _ rfl, h₂⟩
private lemma reverse {x y : U A} {p : πpath x y}
    (h : Link (Vertex R b) (Edge R) n p) :
    Link (Vertex R b) (Edge R) n p.symm :=
  h.symm (fun _ _ => Edge.symm)
private lemma pad {x : U A} {p : πpath b x}
    (h : Link (Vertex R b) (Edge R) n p) (hb : InCore R b) (hn : n ≤ m) :
    Link (Vertex R b) (Edge R) m p := by
  rw [← πpath.symm_symm p]
  exact reverse ((reverse h).mono_length hn (.inl rfl) (.refl hb))
private lemma of_alphabet (g : Geometry A R) (hb : InCore R b)
    (L : Finset (πpath b b)) (k : ∀ x, πpath b x)
    (hcard : (L.card : ℝ) ≤ R ^ 24) (hsymm : ∀ p ∈ L, p.symm ∈ L)
    (hgrid : ∀ p ∈ L, Link (Vertex R b) (Edge R) n p) (hn : 32 * n ≤ ⌈R ^ 30⌉₊)
    (hk : k b = .refl b)
    (hkgrid : ∀ x, InCore R x → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (k x))
    (ht : ∀ x y, Tiny x y → rebase k (direct x y) ∈ L) :
    Nonempty (Carrier R b) := by
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = 32 := ⟨_, rfl⟩
  rw [← ht'] at hn
  refine ⟨{
    geometry := g
    base := hb
    letters := words L t
    card_letters := ?_
    letter_grid := ?_
    symm_mem := words_symm (n := t) (L := L) hsymm
    spoke := k
    spoke_grid := hkgrid _
    spoke_base := hk
    edge := fun e =>
      (show Link (fun _ => True) Tiny t (direct _ _) from ht'.symm ▸ tiny_link e).rebase_words k ht
  }⟩
  · calc
      _ ≤ (L.card : ℝ) ^ t := by exact_mod_cast card_words L t
      _ ≤ (R ^ 24) ^ t := pow_le_pow_left₀ (by positivity) hcard t
      _ ≤ _ := by rw [← pow_mul, ht']; exact pow_le_pow_right₀ g.one_le (by decide)
  · intro p hp
    refine pad ?_ hb hn
    refine words_induction (P := fun m => Link (Vertex R b) (Edge R) (m * n)) ?_ ?_ hp
    · rw [zero_mul]; exact Link.refl
    · intro m p hp q hq
      rw [Nat.succ_mul]
      exact hp.trans (hgrid q hq) (.inl rfl)
private lemma exists_carrier (g : Geometry A R) (hb : InCore R b) :
    Nonempty (Carrier R b) := by
  classical
  let M (x) := (exists_mark g x).some
  obtain ⟨s, hcard, hs⟩ := marker_nodes g M
  have hM (x) : (M x).pt ∈ s := (hs _).mpr ⟨x, rfl⟩
  have hv (y) (hy : y ∈ s) : Vertex R b y := by
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    exact .inr (M x).grid
  obtain ⟨n, hn, j, hj₀, hj⟩ := stems g hb M s hs
  have hlen : 32 * (n + 1 + n) ≤ ⌈R ^ 30⌉₊ := by
    have h₁ : (n : ℝ) ≤ s.card + 1 := by exact_mod_cast hn
    have h₂ : 160 ≤ R ^ 18 := calc
      _ ≤ (100 : ℝ) ^ 2 := by norm_num
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) g.large _
      _ ≤ _ := pow_le_pow_right₀ g.one_le (by decide)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ R ^ 12 * 160 := by linarith [one_le_pow₀ (n := 12) g.one_le]
      _ ≤ R ^ (12 + 18) := by rw [pow_add]; gcongr
      _ ≤ _ := Nat.le_ceil _
  let pairs := (s ×ˢ s).filter (fun p => Edge R p.1 p.2)
  let L := pairs.image (fun p => rebase j (direct p.1 p.2))
  have hL (p) :
      p ∈ L ↔ ∃ x y, (x ∈ s ∧ y ∈ s) ∧ Edge R x y ∧ rebase j (direct x y) = p := by
    simp [L, pairs, and_assoc]
  let k (x) := (j (M x).pt).trans (direct (M x).pt x)
  refine of_alphabet g hb L k ?_ ?_ ?_ hlen ?_ ?_ ?_
  · have h : L.card ≤ s.card * s.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_product ..))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, show 24 = 12 + 12 from rfl, pow_add]
    gcongr
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    refine (hL _).mpr ⟨y, x, ⟨hy, hx⟩, e.symm, ?_⟩
    rw [← rebase_symm, direct_symm]
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    rw [rebase, ← trans_assoc]
    exact ((hj x hx).step (fun _ => hv x hx) e).trans (reverse (hj y hy)) (hv y hy)
  · dsimp [k]
    rw [hj₀, ← direct_symm b _, trans_symm]
  · intro x hx
    exact pad
      ((hj _ (hM x)).step (fun _ => hv _ (hM x)) ((M x).edge hx).symm)
      hb (by omega)
  · intro x y h
    have hsq := square g (M x) (M y) h
    refine (hL _).mpr ⟨_, _, ⟨hM x, hM y⟩, hsq.edge, ?_⟩
    rw [← hsq.eq_direct]
    simp [rebase, k, direct_symm]
end CarrierProof
theorem CarrierClaim.assemblyStep : CarrierClaim :=
  ⟨CarrierProof.exists_carrier⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- Curves.Localization.Trim
section
noncomputable section
open Set Metric
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
open CircleCycle Poincare
public structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
namespace Plan
variable (P : Plan A R X h B T)
include P
lemma Xp : 0 < X := one_pos.trans_le P.X1
lemma h1 : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h from (by have := P.four; omega)
lemma hp : (0:ℝ) < h := one_pos.trans_le P.h1
lemma B_big : 100000 * R ^ 2 ≤ B := by
  rw [P.Bdef, show R ^ 6 = R ^ 4 * R ^ 2 by ring]
  gcongr
  exact le_trans (by norm_num : (100000:ℝ) ≤ 100 ^ 4)
    (pow_le_pow_left₀ (by norm_num) P.geo.large 4)
lemma B_lin : 100000 * R ≤ B :=
  le_trans (by gcongr; exact le_self_pow₀ P.geo.one_le (by decide)) P.B_big
lemma B_large : 100000 ≤ B := by linarith [P.B_lin, P.geo.one_le]
lemma B1 : 1 ≤ B := by linarith [P.B_large]
lemma Bp : 0 < B := one_pos.trans_le P.B1
lemma T_sq : 100 * B ^ 2 ≤ T := calc
  _ ≤ B * B ^ 2 := by gcongr; linarith [P.B_large]
  _ ≤ T := by
    rw [P.Tdef, ← pow_succ']
    exact le_mul_of_one_le_right (by have := P.Bp; positivity) P.X1
lemma T_lin : 100 * B ≤ T :=
  le_trans (by gcongr; exact le_self_pow₀ P.B1 (by decide)) P.T_sq
lemma T_X : 100 * X ≤ T := by
  rw [P.Tdef]
  have := P.Xp
  gcongr
  exact le_trans (by linarith [P.B_large]) (le_self_pow₀ P.B1 (by decide))
lemma T1 : 1 ≤ T := by linarith [P.T_X, P.X1]
lemma Tp : 0 < T := one_pos.trans_le P.T1
lemma budget (k : ℕ) (hk : k ≤ 30) : B ^ k ≤ overhead R := by
  rw [P.Bdef, ← pow_mul]
  exact pow_le_pow_right₀ P.geo.one_le (by omega)
lemma budget_lin : 2 * B ≤ overhead R :=
  le_trans (by
    rw [sq]
    have := P.Bp
    gcongr; linarith [P.B_large]) (P.budget 2 (by decide))
lemma budget_T : 2 * T ≤ overhead R * X := by
  rw [P.Tdef, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (P.budget 4 (by decide))) P.Xp.le
  rw [pow_succ' B 3]
  have := P.Bp
  gcongr; linarith [P.B_large]
private lemma outer_large : 100 * R ≤ exp T := by
  linarith [Real.add_one_le_exp T, P.T_lin, P.B_lin, P.geo.one_le]
private lemma inner_small : exp (-T) ≤ (1 / R) / 100 := by
  rw [Real.exp_neg, div_div, mul_comm, ← one_div]
  have := P.geo.pos
  exact one_div_le_one_div_of_le (by positivity) P.outer_large
private lemma inner_one : exp (-T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.Tp.le)
end Plan
public def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ}
include P
lemma region : Region A R (domain A R T) where
  geo := P.geo
  open_target := by
    unfold domain
    rw [ofPred_and, ofPred_forall]
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  sub z hz ha := (hz.2 z ha).not_ge (by rw [dist_self]; positivity)
  margin := by
    intro y hy z hz
    have hz' : dist (y : ℂ) z < (1/R)/2 := by
      rw [dist_comm]
      refine (mem_ball.mp hz).trans_le ?_
      rw [div_div, sq]
      have := P.geo.pos
      gcongr; linarith [P.geo.large]
    constructor
    · have h := (div_le_one P.geo.pos).mpr P.geo.one_le
      rw [dist_comm, dist_eq_norm] at hz'
      linarith [norm_le_norm_sub_add z (y : ℂ), hy.norm_le, P.outer_large, P.geo.one_le]
    · intro a ha
      linarith [P.inner_small, Real.exp_pos (-T), dist_triangle (y : ℂ) z a, core_sep P.geo hy ha]
private lemma margin (hn : ‖z‖ ≤ exp T)
    (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  intro w hw
  rw [mem_ball] at hw
  constructor
  · rw [dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z, P.inner_one, Real.add_one_le_exp T, P.Tp]
  · intro a ha
    rw [dist_comm] at hw
    linarith [dist_triangle z w a, hd a ha]
private lemma exp_two : 4 * exp T ≤ exp (2 * T) := by
  rw [two_mul, Real.exp_add]
  gcongr
  linarith [P.outer_large, P.geo.one_le]
lemma domain_dist (hz : z ∈ domain A R T) {a : ℂ} (ha : a ∈ A) :
    exp (-(2*T)) ≤ dist z a ∧ dist z a ≤ exp (2*T) := by
  constructor
  · refine le_trans ?_ (hz.2 a (holes_sub _ _ ha)).le
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr
    linarith [P.exp_two, Real.exp_pos T]
  · exact (dist_le_norm_add_norm ..).trans (by
      linarith [hz.1, P.outer_large, P.exp_two, P.geo.norm_le ha, P.geo.one_le])
lemma test_in {y : U A} (hy : (y : ℂ) ∈ domain A R T) :
    InCore (testRadius R X) y where
  norm_le := le_trans (by linarith [P.exp_two, hy.1, Real.exp_pos T])
    (Real.exp_le_exp.mpr P.budget_T)
  le_dist ha := by
    rw [testRadius, one_div, ← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg P.budget_T)).trans (P.domain_dist hy ha).1
lemma core_sub :
    core A R ⊆ core A (testRadius R X) :=
  core_mono P.geo.pos (testRadius_ge P.geo.one_le P.X1)
end Plan
private abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)
private def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩
private def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ} {a : ℂ}
include P
private lemma near_hole_norm (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ ≤ 3 * R := by
  rw [dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z a, P.inner_one, holes_norm P.geo ha, P.geo.one_le]
private lemma near_hole_inside (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ < exp T := by
  linarith [P.near_hole_norm ha hz, P.outer_large, P.geo.one_le]
private lemma near_hole_unique (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T))
    {b : ℂ} (hb : b ∈ holes A R) (hne : b ≠ a) : exp (-T) < dist z b := by
  have sep := holes_sep P.geo hb ha hne
  rw [show (4:ℝ)/R = 4 * (1/R) by ring] at sep
  linarith [P.inner_small, dist_triangle b z a, dist_comm b z, Real.exp_pos (-T)]
private lemma curve_margin (i : Circles A R) (hz : z ∈ (curve T i).rim) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  cases i with
  | none =>
    have eq : ‖z‖ = exp T := mem_sphere_zero_iff_norm.mp hz
    exact P.margin eq.le (fun a ha => le_of_not_gt
      (fun bad => (P.near_hole_inside ha bad.le).ne eq))
  | some a =>
    have eq : dist z a = exp (-T) := hz
    refine P.margin (P.near_hole_inside a.prop eq.le).le (fun b hb => ?_)
    rcases eq_or_ne b a.val with rfl | hne
    · exact eq.ge
    exact (P.near_hole_unique a.prop eq.le hb hne).le
omit P in
private lemma index_far (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ∑ i : Circles A R, sign i * (curve T i).ind z = if ‖z‖ < exp T then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp [curve, sign, Loop.ind]
  · intro a _
    simp [curve, Loop.ind, (hd a a.prop).not_gt]
private lemma cycle : Cycle (domain A R T) (curve T : Circles A R → _) sign where
  op := P.region.open_target
  sub i _ hz := P.curve_margin i hz (mem_ball_self (by positivity))
  norm i := by cases i <;> simp [sign]
  vanishing z hz := by
    by_cases hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a
    · rw [index_far hd, if_neg]
      intro bad
      exact hz (P.margin bad.le hd (mem_ball_self (by positivity)))
    push Not at hd
    obtain ⟨a, ha, bad⟩ := hd
    rw [Fintype.sum_option, Finset.sum_eq_single_of_mem (⟨a,ha⟩ : holes A R) (Finset.mem_univ _)]
    · simp [curve, sign, Loop.ind, bad, P.near_hole_inside ha bad.le]
    · intro b _ hne
      have hb := P.near_hole_unique ha bad.le b.prop (fun e => hne (Subtype.ext e))
      simp [curve, Loop.ind, hb.not_gt]
private lemma inside (y : U A) (hy : InCore R y) :
    Inside (curve T : Circles A R → _) sign y := by
  have lt : ‖(y : ℂ)‖ < exp T := by linarith [hy.norm_le, P.outer_large, P.geo.one_le]
  have hd (a) (ha : a ∈ holes A R) : exp (-T) < dist (y : ℂ) a := by
    linarith [P.inner_small, core_sep P.geo hy ha, Real.exp_pos (-T)]
  constructor
  · rintro (_|a) hbad
    · exact lt.ne (mem_sphere_zero_iff_norm.mp hbad)
    · exact (hd a a.prop).ne' hbad
  · rw [index_far (fun a ha => (hd a ha).le), if_pos lt]
private lemma circles_card : (Fintype.card (Circles A R) : ℝ) ≤ exp (T * h) := by
  rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_right P.Tp.le P.h1))
  have : ((holes A R).card : ℝ) ≤ A.card + 2 := by exact_mod_cast holes_card A R
  linarith [P.outer_large, P.geo.card_le, P.geo.one_le]
lemma core_cost :
    (R ^ (110 * (A.card + 2))) ^ h ≤ exp (B * h) := by
  have Rp := P.geo.pos
  rw [mul_comm B, Real.exp_nat_mul]
  gcongr
  calc
    _ ≤ exp R ^ (110 * (A.card + 2)) := by gcongr; linarith [Real.add_one_le_exp R]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (A.card : ℝ) + 2 ≤ 2 * R := by linarith [P.geo.card_le, P.geo.large]
      linarith [mul_le_mul_of_nonneg_right this Rp.le, P.B_big, sq_nonneg R]
variable {x : U A} (D : Model (domain A R T) R h x)
lemma core_total {y : U A} (hy : InCore R y) : D.total y ≤ exp (B * h) :=
  (D.total_core hy).trans P.core_cost
private lemma curve_total (i : Circles A R) (hz : z ∈ (curve T i).rim)
    {u d C : ℝ} (hu : 0 ≤ u) (hR : R ≤ exp u) (hzu : ‖z‖ ≤ exp u)
    (hd : Decay A R z (exp d))
    (hc : 200 * R * u + 20 * d + 2 * T ≤ C) :
    D.total z ≤ exp (C * h) := by
  have r : exp (-(2*T)) ≤ exp (-T) / 2 := by
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr; linarith [P.exp_two, Real.exp_pos T]
  refine (D.total_bound (Real.exp_pos _)
    ((ball_subset_ball r).trans (P.curve_margin i hz)) hR hzu hd).trans ?_
  rw [mul_comm C, Real.exp_nat_mul, ← Real.exp_nat_mul u, ← Real.exp_nat_mul d,
    ← Real.exp_add, ← Real.exp_sub, sub_neg_eq_add]
  push_cast
  gcongr
  refine le_trans ?_ hc
  gcongr ?_ * _ + _ + _
  linarith [P.geo.card_le, P.geo.large]
private lemma outer_total
    (hz : z ∈ (curve T (none : Circles A R)).rim) :
    D.total z ≤ exp (B / 10 * T * h) := by
  refine P.curve_total D _ hz P.Tp.le (by linarith [P.outer_large, P.geo.pos])
    (mem_sphere_zero_iff_norm.mp hz).le (.inl Real.exp_zero) ?_
  have : 200 * R + 2 ≤ B / 10 := by linarith [P.B_lin, P.geo.one_le]
  linarith [mul_le_mul_of_nonneg_right this P.Tp.le]
private lemma inner_total (a : holes A R) (hz : z ∈ (curve T (some a)).rim) :
    D.total z ≤ exp (-16 * T * h) := by
  have dz : dist z a = exp (-T) := hz
  have hR : 3 * R ≤ exp (3 * R) := by linarith [Real.add_one_le_exp (3*R)]
  refine P.curve_total D _ hz (by linarith [P.geo.pos]) (by linarith [P.geo.pos])
    ((P.near_hole_norm a.prop dz.le).trans hR) (.inr ⟨a,a.prop,dz.symm⟩) ?_
  linarith [P.T_lin, P.B_big, sq_nonneg R]
variable {b y : U A}
private lemma outer_sep (hb : (b : ℂ) ∈ (curve T (none : Circles A R)).rim)
    (hy : InCore R y) :
    exp T / 2 ≤ dist b y := by
  have hn : ‖(b : ℂ)‖ = exp T := mem_sphere_zero_iff_norm.mp hb
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [norm_le_norm_sub_add (b : ℂ) y, hy.norm_le, P.outer_large, P.geo.pos]
private lemma inner_sep (a : holes A R) (hb : (b : ℂ) ∈ (curve T (some a)).rim)
    (hy : InCore R y) :
    (1 / R) / 2 ≤ dist b y := by
  have hd : dist (b : ℂ) a = exp (-T) := hb
  rw [dist_comm, Subtype.dist_eq]
  linarith [dist_triangle (y : ℂ) b a, core_sep P.geo hy a.prop,
    P.inner_small, Real.exp_pos (-T)]
private lemma radius_cost (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (curve T i).r / dist b y ≤ exp (T * h) := by
  have lo : (curve T i).r / 2 ≤ dist b y := by
    cases i with
    | none => exact P.outer_sep hb hy
    | some a =>
      change exp (-T)/2 ≤ _
      linarith [P.inner_sep a hb hy, P.inner_small, Real.exp_pos (-T)]
  refine le_trans (b := 2) ?_ ?_
  · rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (curve T i).pos) lo)]; linarith
  · linarith [one_le_mul_of_one_le_of_one_le P.T1 P.h1, Real.add_one_le_exp (T * h)]
private lemma ratio_cost {m : ℕ}
    (ml : B * h ≤ m) (mu : (m:ℝ) ≤ 2 * B * h)
    (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (dist y x / dist b x) ^ m * D.total b ≤ exp (-8 * T * h) := by
  have dy : dist y x ≤ 2 * R := by
    rw [Subtype.dist_eq, two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add hy.norm_le D.core_x.norm_le)
  cases i with
  | none =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp (-(T/2)) := calc
      _ ≤ (2 * R) / (exp T / 2) := by gcongr; exact P.outer_sep hb D.core_x
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, ← Real.exp_add]
        linarith [Real.add_one_le_exp (-(T/2) + T), P.T_lin, P.B_lin, P.geo.pos]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.outer_total D hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have b20 : 20 ≤ B := by linarith [P.B_large]
    linarith [mul_le_mul_of_nonneg_right ml P.Tp.le,
      mul_le_mul_of_nonneg_right b20 (mul_nonneg P.Tp.le P.hp.le)]
  | some a =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp B := calc
      _ ≤ (2 * R) / ((1/R) / 2) := by gcongr; exact P.inner_sep a hb D.core_x
      _ = 4 * R ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp B, P.B_big, sq_nonneg R]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.inner_total D a hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right mu P.Bp.le,
      mul_le_mul_of_nonneg_right P.T_sq P.hp.le, mul_nonneg P.Tp.le P.hp.le]
theorem polynomialize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : U A → Seminorm ℂ E}
    (extn : Extends (core A (testRadius R X)) N h (exp (X * h)))
    {F : ℂ → E} (hf : DifferentiableOn ℂ F (domain A R T))
    (bound : ∀ y, N y (F y) ≤ D.total y * exp (2 * X * h)) :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = F x ∧
      ∀ y, InCore R y → N y (F y - Q y) ≤ exp (-3 * T * h) := by
  let m := ⌈B * h⌉₊
  have ml : B * h ≤ m := Nat.le_ceil _
  have one := one_le_mul_of_one_le_of_one_le P.B1 P.h1
  have mu : (m:ℝ) ≤ B * h + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one) |>.le
  have mp : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le one_pos (one.trans ml))
  obtain ⟨Q,hQ,hQx,error⟩ := P.cycle.interpolate hf mp (Real.exp_pos (-4 * T * h)).le
    extn P.core_sub D.core_x
    (fun z hz => ⟨⟨z,P.region.subU hz⟩, P.test_in hz, rfl⟩) P.inside (by
      intro i b hb y hy
      let q := (dist y x / dist b x) ^ m
      have qp : 0 ≤ q := by unfold q; positivity
      have rc := P.radius_cost i hb hy
      have pos := apply_nonneg (N b) (F b)
      calc
        _ ≤ exp (T * h) * (q * (exp (X*h) * (D.total b * exp (2 * X * h)))) := by
          gcongr
          exact bound b
        _ = exp (T * h) * exp (X*h) * exp (2 * X * h) * (q * D.total b) := by ring
        _ ≤ exp (T * h) * exp (X*h) * exp (2 * X * h) * exp (-8 * T * h) := by
          gcongr; exact P.ratio_cost D ml (by linarith) i hb hy
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have : X ≤ T := by linarith [P.T_X, P.Xp]
          linarith [mul_le_mul_of_nonneg_right this P.hp.le])
  · refine ⟨Q, hQ.mono ?_, hQx, fun y hy => (error y hy).trans ?_⟩
    · refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le,
        le_mul_of_one_le_left P.hp.le P.B1]
    · refine (mul_le_mul_of_nonneg_right P.circles_card (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; exact le_of_eq (by ring)
end Plan
end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

-- Curves.Continuation.Matrix
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}
variable [Fintype X] [Fintype Y]
theorem translateMat_taylor (a z : ℂ) (i : Fin n) (j : Fin m) :
    translateMat n m (z-a) i j =
      PowerSeries.coeff i.val (taylorSeries z (fun w => (w-a)^j.val)) := by
  have hid : AnalyticAt ℂ (fun w => w) z := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => a) z := analyticAt_const
  rw [taylorSeries_fun_pow (hid.fun_sub hc), taylorSeries_fun_sub hid hc,
    taylorSeries_const, translateMat, of_apply, Polynomial.taylor_pow,
    Polynomial.taylor_X, ← Polynomial.coeff_coe]
  simp [add_sub_assoc]
variable {f : ℂ → Matrix Y X ℂ} {S : Set (Matrix Y X ℂ)}
theorem blockHull_conv {r : ℝ}
    (hk : 0 ≤ k) (hr : exp (-k) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) (m n : ℕ) :
    BlockHull S (m * k + h + 1) p (conv m n (matSeries z f)) := by
  have ha := hf z (mem_closedBall_self ((Real.exp_nonneg _).trans hr))
  intro i j
  by_cases hl : j.val ≤ i.val
  · have eqn : (conv m n (matSeries z f)).prodBlock i j =
        (matSeries z f).map (PowerSeries.coeff (i.val - j.val)) := by
      ext; simp [conv, hl]
    rw [eqn, matSeries_coeff ha, tcoeff]
    exact (hullApprox_iteratedDeriv _ hr
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb).weaken
        (by gcongr; omega)
  · have eqn : (conv m n (matSeries z f)).prodBlock i j = 0 := by
      ext; simp [conv, hl]
    rw [eqn]
    exact .zero
variable [DecidableEq X]
theorem germJet_translate_block (hf : AnalyticAt ℂ f z) (a : ℂ)
    (i : Fin n) (j : Fin m) :
    (germJet n z f *
        (translateMat n m (z-a) ⊗ₖ (1 : Matrix X X ℂ))).prodBlock i j =
      tcoeff (fun w => (w-a)^j.val • f w) z i := by
  have hu : AnalyticAt ℂ (fun w => (w-a)^j.val) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  rw [← matSeries_coeff (hu.fun_smul hf), prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  ext l x
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodBlock_apply, germJet, conv,
    of_apply, translateMat_taylor, smul_eq_mul, map_apply, matSeries_apply]
  rw [taylorSeries_fun_mul hu (hf.op_apply l x), mul_comm,
    ← coeff_mul_range i n _ _ (by intros; omega)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem OnDisk.analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : OnDisk k h z f) : AnalyticAt ℂ f z :=
  hf.diff.differentiableOn.analyticAt (ball_mem_nhds _ (Real.exp_pos _))
variable [DecidableEq Y] {t : ℕ}
theorem Trail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : Trail k h t z f) (hk : 1 ≤ k) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 90*k*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 := zero_le_one.trans hk
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 91*k*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    nlinarith
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]
theorem paid_tau {K : Type} [NormedField K] (m t : ℕ) (z : ℕ → K)
    (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    Paid ((5 + 2*h) * len m t) (tau m t z) := by
  refine (Paid.entries (tau_small m t z hh hz)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
theorem paid_translate {K : Type} [NormedField K] (m n : ℕ)
    {a : K} (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    Paid ((2 + h) * n) (translateMat m n a) := by
  refine (Paid.entries (translateMat_small m n hh ha)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- Curves.Localization.Packet
section
noncomputable section
open Set Metric Filter
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
namespace Trim
open Disc Poincare
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
private lemma motion_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hT : 1 ≤ T)
    (bound : ∀ z ∈ D, exp (-(2*T)) ≤ ‖f z‖ ∧ ‖f z‖ ≤ exp (2*T))
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) :
    dist (f z) (f w) ≤ ‖f z‖ / 2 := by
  have fn (u) (hu : u ∈ D) : f u ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (bound u hu).1)
  obtain ⟨g, gd, ge, -⟩ := exists_log one_pos hf fn
  let r := 1 - ‖z‖
  have rp : 0 < r := sub_pos.mpr (mem_D.mp hz)
  rw [dist_comm, dist_eq_norm] at near
  have near' : 100 * ‖w - z‖ ≤ r := by
    refine le_trans ?_ near
    gcongr; linarith
  have map : MapsTo (fun v => v + z) (ball 0 r) D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    exact mem_D.mpr ((norm_add_le v z).trans_lt (lt_sub_iff_add_lt.mp hv))
  have diff : DifferentiableOn ℂ (fun v => g (v + z) - g z) (ball 0 r) :=
    (gd.comp (differentiableOn_id.add_const _) map).sub_const _
  have re (u) (hu : u ∈ D) : -(2*T) ≤ (g u).re ∧ (g u).re ≤ 2*T := by
    simpa [← ge u hu, Complex.norm_exp, Real.exp_le_exp] using bound u hu
  have re' (v) (hv : v ∈ ball 0 r) : (g (v + z) - g z).re ≤ 4*T := by
    rw [Complex.sub_re]
    linarith [(re _ (map hv)).2, (re _ hz).1]
  have lt : ‖w - z‖ < r := by linarith
  have h := Complex.borelCaratheodory_zero (by linarith : 0 < 4*T) diff re' rp
    (mem_ball_zero_iff.mpr lt) (by simp)
  rw [sub_add_cancel] at h
  have le : ‖g w - g z‖ ≤ 1/4 := by
    refine h.trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
    change 100 * T * _ ≤ r at near
    linarith
  have expLe := Complex.norm_exp_sub_one_le (x := g w - g z) (by linarith)
  rw [Complex.exp_sub, ge w hw, ge z hz, div_sub_one (fn z hz), norm_div] at expLe
  rw [dist_comm, dist_eq_norm, div_eq_mul_one_div ‖f z‖, ← div_le_iff₀' (norm_pos_iff.mpr (fn z hz))]
  linarith
private lemma radial (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ D) :
    ∃ g : unitInterval → ℂ, g 0 = 0 ∧ g 1 = z ∧ Continuous g ∧
      (∀ t, g t ∈ D) ∧
      ∀ s t : unitInterval, 200 * T * (depth z * dist s t) ≤ 1 →
        100 * T * dist (g s) (g t) ≤ 1 - ‖g s‖ := by
  obtain ⟨u,un,uz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
    by_cases e : z = 0
    · exact ⟨1, norm_one, by simp [e]⟩
    have h := norm_pos_iff.mpr e
    refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ h.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']
  have dn := depth_nonneg hz
  let e (t : unitInterval) := exp (-(depth z * t))
  let g (t) := (1 - e t) • u
  have ng (t) : ‖g t‖ = 1 - e t := by
    have : e t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg dn (unitInterval.nonneg t)))
    rw [norm_smul, un, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr this)]
  refine ⟨g, by simp [g,e], by
      change (1 - exp (-(depth z * 1))) • u = z
      rw [mul_one, exp_depth hz, sub_sub_cancel, uz], by unfold g e; fun_prop,
    fun t => mem_D.mpr (by rw [ng]; exact sub_lt_self _ (Real.exp_pos _)), ?_⟩
  intro s t h
  let d := depth z * ((s:ℝ) - t)
  have ed : |d| = depth z * dist s t := by
    unfold d
    rw [abs_mul, abs_of_nonneg dn]
    rfl
  rw [← ed] at h
  have h1 : |d| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg d) (by linarith : 1 ≤ 200 * T)) h
  have et : e t = exp d * e s := by unfold e d; rw [← Real.exp_add]; congr 1; ring
  rw [ng, sub_sub_cancel, dist_eq_norm]
  unfold g
  rw [← sub_smul, sub_sub_sub_cancel_left, et, ← sub_one_mul, norm_smul, un, mul_one,
    norm_mul, Real.norm_of_nonneg (show 0 ≤ e s from Real.exp_nonneg _), ← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h1) (by linarith))
    (by linarith)
namespace Plan
variable (P : Plan A R X h B T) {x y : U A} (m : Model (domain A R T) R h x)
include P
private lemma motion {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) {a} (ha : a ∈ A) :
    dist (m.f z) (m.f w) ≤ dist (m.f z) a / 2 := by
  rw [← dist_sub_right _ _ a, dist_eq_norm (m.f z) a]
  exact motion_bound (m.cov.diff.sub_const a) P.T1
    (fun _ hu => by simpa only [dist_eq_norm] using P.domain_dist (m.cov.maps hu) ha) hz hw near
private lemma length (i : Fiber m.f y) :
    ∃ n, Short (testRadius R X) n (m.path i) ∧
      (n : ℝ) + 2 ≤ B * T * (1 + depth i.z) := by
  have tp := P.Tp
  have dn := depth_nonneg i.mem
  let s := T * (1 + depth i.z)
  have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le P.T1 (by linarith)
  let n := ⌈200 * s⌉₊
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  obtain ⟨g,g0,g1,gc,gd,near⟩ := radial P.T1 i.mem
  refine ⟨n,m.short_of_lift i g0 g1 gc gd (Nat.cast_pos.mp np) ?_, ?_⟩
  · intro u v huv a b ha hb
    have h : 200 * T * (depth i.z * dist u v) ≤ 1 := by
      rw [← mul_assoc]
      calc
        _ ≤ (n : ℝ) * (1 / n) := by
          gcongr
          exact le_trans (by unfold s; linarith) (Nat.le_ceil _)
        _ = _ := by field_simp
    refine ⟨P.test_in (ha ▸ m.cov.maps (gd u)), P.test_in (hb ▸ m.cov.maps (gd v)), ?_, ?_⟩
    · rw [Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd u) (gd v) (near u v h)
    · rw [dist_comm a, Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd v) (gd u) (near v u (by rwa [dist_comm]))
  · have h : (n:ℝ) < 200 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_assoc]
    change _ ≤ B * s
    linarith [mul_le_mul_of_nonneg_right P.B_large (zero_le_one.trans s1)]
private lemma short [CarrierClaim] (i : Fiber m.f y) (hy : InCore R y)
    (hi : depth i.z ≤ 40 * T) :
    Short R ⌈overhead R * X ^ 2⌉₊ (m.path i) := by
  have bp := P.Bp
  have tp := P.Tp
  have cut : 1 + depth i.z ≤ B * T := by
    linarith [P.T1, mul_le_mul_of_nonneg_right P.B_large tp.le]
  have ceil : (⌈R ^ 30⌉₊ : ℝ) ≤ B ^ 6 := by
    rw [show R ^ 30 = B ^ 5 by rw [P.Bdef, ← pow_mul]]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ' B 5]
    linarith [mul_le_mul_of_nonneg_right P.B_large (pow_nonneg bp.le 5),
      one_le_pow₀ (n := 5) P.B1]
  obtain ⟨n,hs,hn⟩ := P.length m i
  refine (hs.shrink P.geo m.core_x hy).mono_length
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ B * T * (B * T) * B^6 := by
      gcongr
      exact hn.trans (by gcongr)
    _ = B ^ 14 * X ^ 2 := by rw [P.Tdef]; ring
    _ ≤ _ := by gcongr; exact P.budget _ (by decide)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ∀ y, πpath x y → E} {N : U A → Seminorm ℂ E}
    (test : Test R X h N q)
include test
private lemma cost (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 4 + 2 * X * h) := by
  obtain ⟨n,hs,hn⟩ := P.length m i
  have b : 4 * (B * T) ≤ overhead R * X := calc
    _ ≤ B * (B * T) := by
      have := P.Bp; have := P.Tp
      gcongr; linarith [P.B_large]
    _ = B ^ 5 * X := by rw [P.Tdef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.budget _ (by decide)) P.Xp.le
  have d1 : 0 ≤ 1 + depth i.z := by have := depth_nonneg i.mem; positivity
  have le : (n : ℝ) ≤ (1 + depth i.z) / 4 * (overhead R * X) := by
    linarith [mul_le_mul_of_nonneg_right b d1]
  have fee : (n : ℝ) * h / (overhead R * X) ≤ (1 + depth i.z) / 4 * h := by
    rw [div_le_iff₀ (mul_pos (overhead_pos P.geo.pos) P.Xp), mul_right_comm _ (h : ℝ)]
    gcongr
  refine (test.growth hs).trans (Real.exp_le_exp.mpr ?_)
  linarith [le_mul_of_one_le_left P.hp.le P.X1]
private lemma cost' (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (2 * X * h) := by
  rw [← Real.exp_add]
  exact (P.cost m test i).trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg (depth_nonneg i.mem) P.hp.le]))
variable [FiniteDimensional ℂ E]
private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, m.Growth (q y) C := by
  obtain ⟨D,hD,u⟩ := test.extn.uniform (isCompact_core A (testRadius_pos ..))
  refine ⟨D * exp (2 * X * h), by positivity, fun y i => ?_⟩
  rw [mul_left_comm _ D]
  exact (u y (P.test_in (i.overS ▸ m.cov.maps i.mem)) _).trans
    (mul_le_mul_of_nonneg_left (P.cost' m test i) hD.le)
private lemma push_diff :
    DifferentiableOn ℂ (m.push q) (domain A R T) := by
  obtain ⟨C,hC,u⟩ := P.growth m test
  exact fun _ hz =>
    (m.push_diff hz univ_mem (fun _ _ => test.analytic) hC
      (.of_forall fun _ _ => u _)).differentiableWithinAt
private lemma push_bound (y : U A) :
    N y (m.push q y) ≤ m.total y * exp (2 * X * h) := by
  rw [m.push_at]
  exact m.seminorm_fiberSum (N y) (by positivity) (P.cost' m test)
private lemma tail (hy : InCore R y) :
    N y (m.push q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-3 * T * h) := by
  obtain ⟨C,-,u⟩ := P.growth m test
  have sum := m.summable_term (u y)
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  have tb : B ≤ T := by linarith [P.T_lin, P.Bp]
  have small (i) (hi : i ∉ m.cut y (40*T)) :
      N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (-4 * T * h) := by
    have dep := le_of_not_ge (mt (m.mem_cut).mpr hi)
    rw [← Real.exp_add]
    exact (P.cost m test i).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right dep P.hp.le,
        mul_le_mul_of_nonneg_right tx P.hp.le, mul_nonneg P.Tp.le P.hp.le]))
  rw [m.push_at]
  refine (m.tail sum (N y) (by positivity) _ small).trans ?_
  refine (mul_le_mul_of_nonneg_right (P.core_total m hy) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tb P.hp.le]
private lemma localize :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (Q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-X * h) := by
  obtain ⟨Q,hQ,hQx,herr⟩ := P.polynomialize m test.extn
    (P.push_diff m test) (P.push_bound m test)
  refine ⟨Q,hQ,hQx.trans (m.push_diag q), fun y hy => ?_⟩
  rw [← sub_add_sub_cancel (Q y) (m.push q y)]
  refine (map_add_le_add ..).trans ?_
  rw [← neg_sub (m.push q y) (Q y), map_neg_eq_map]
  refine (add_le_add (herr y hy) (P.tail m test hy)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  linarith [mul_le_mul_of_nonneg_right tx P.hp.le, one_le_mul_of_one_le_of_one_le P.T1 P.h1]
end
end Plan
variable {x y : U A} (m : Model (domain A R T) R h x)
private def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)
private lemma group_norm (s : Finset (Fiber m.f y)) (u : Finset (πpath x y)) :
    ∑ p ∈ u, ‖groupWeights m s p‖ ≤ ∑ i ∈ s, ‖m.weight i.z‖ := by
  classical
  unfold groupWeights
  simp only [Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Finsupp.single_apply, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq]
  split <;> simp
private def raw (y : U A) := groupWeights m (m.cut y (40*T))
private lemma raw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : πpath x y → E) :
    ∑ p ∈ (raw m y).support, raw m y p • q p =
      ∑ i ∈ m.cut y (40*T), m.term q i := by
  change Finsupp.linearCombination ℂ q (raw m y) = _
  rw [raw, groupWeights, map_sum]
  simp [Model.term]
namespace Plan
variable (P : Plan A R X h B T)
include P
private lemma raw_short [CarrierClaim] (hy : InCore R y)
    {p} (hp : p ∈ (raw m y).support) :
    Short R ⌈overhead R * X ^ 2⌉₊ p := by
  classical
  rw [Finsupp.mem_support_iff, raw, groupWeights, Finsupp.finsetSum_apply] at hp
  obtain ⟨i,hi,hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hpi
  split at hpi
  · subst p
    exact P.short m i hy (m.mem_cut.mp hi)
  · exact absurd rfl hpi
private lemma raw_mass (hy : InCore R y) (s : Finset (πpath x y)) :
    ∑ p ∈ s, ‖raw m y p‖ ≤ exp (overhead R * h) := by
  refine (group_norm m _ _).trans ((Finset.sum_le_sum
    (fun i _ => m.norm_weight_le i.mem)).trans ((m.sum_mass_le_total _).trans
    ((P.core_total m hy).trans ?_)))
  gcongr; linarith [P.budget_lin, P.B1]
private lemma raw_diag : raw m x = Finsupp.single (.refl x) 1 := by
  rw [raw, groupWeights,
    Finset.sum_eq_single_of_mem m.origin (m.mem_cut.mpr (by simp [Model.origin, P.Tp.le]))]
  · rw [m.path_origin]
    simp [Model.origin, m.weight_zero]
  · intro i _ hi
    rw [m.weight_diag (fun e => hi (Fiber.ext e)) i.overS]
    simp
private lemma tiny : (1 / 10 : ℝ)^h * 2 ≤ exp (-(h : ℝ)) := by
  have small : (2:ℝ) * (1 / 10) ≤ exp (-1) := by
    have h := Real.add_one_le_exp (-1/2)
    rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (Real.exp_nonneg _))
  rw [show -(h : ℝ) = h * (-1 : ℝ) by ring, Real.exp_nat_mul, mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) small h)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by have := P.four; omega)
private lemma raw_near (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    exp (-overhead R * h) ≤ ‖raw m y (direct x y)‖ ∧
      ∀ u : Finset (πpath x y), direct x y ∉ u →
        ∑ p ∈ u, ‖raw m y p‖ ≤ exp (-(h : ℝ)) * ‖raw m y (direct x y)‖ := by
  classical
  obtain ⟨yball,s,i,hs,sx,sy,di,lo,off⟩ := m.dominant hy hxy
  have dir : m.path i = direct x y := by
    have := P.geo.pos
    have eq := m.path_trans (convex_ball ..) (m.region.margin m.core_x)
      (mem_ball_self (by positivity)) yball hs (i := m.origin) sx sy
    rwa [m.path_origin, Path.Homotopic.Quotient.refl_trans, eq_comm] at eq
  let a := m.weight i.z
  let S := (m.cut y (40*T)).erase i
  let w := groupWeights m S
  have eq : raw m y = Finsupp.single (direct x y) a + w := by
    have mem := m.mem_cut.mpr (di.trans (by linarith [P.T1] : (1:ℝ) ≤ 40*T))
    rw [raw, groupWeights, ← Finset.add_sum_erase _ _ mem, dir]
    rfl
  have cost (u : Finset (πpath x y)) :
      ∑ p ∈ u, ‖w p‖ ≤ (1 / 10 : ℝ)^h * ‖a‖ :=
    (group_norm m S u).trans (off S (Finset.notMem_erase _ _))
  have hdir : ‖a‖ ≤ 2 * ‖raw m y (direct x y)‖ := by
    have at_dir := cost {direct x y}
    rw [Finset.sum_singleton] at at_dir
    have small : (1 / 10 : ℝ)^h * 2 ≤ 1 :=
      P.tiny.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.hp.le))
    have n := norm_sub_le (raw m y (direct x y)) (w (direct x y))
    have val : raw m y (direct x y) - w (direct x y) = a := by simp [eq]
    rw [val] at n
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg a)]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ ‖a‖ * (R ^ (110 * (A.card + 2))) ^ h := lo
      _ ≤ (2 * ‖raw m y (direct x y)‖) * exp (B*h) :=
        mul_le_mul_of_nonneg hdir P.core_cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        gcongr
        have : 2 ≤ exp (B*h) := by
          linarith [Real.add_one_le_exp (B*h), one_le_mul_of_one_le_of_one_le P.B1 P.h1]
        refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le]
  · intro u hu
    calc
      _ = ∑ p ∈ u, ‖w p‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ne : direct x y ≠ p := by rintro rfl; exact hu hp
        simp [eq, ne]
      _ ≤ (1 / 10 : ℝ)^h * (2 * ‖raw m y (direct x y)‖) :=
        (cost u).trans (mul_le_mul_of_nonneg_left hdir (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right P.tiny (norm_nonneg _)
private theorem packet [CarrierClaim] : Nonempty (Packet A R X h) := by
  classical
  let m (x : U A) (hx : InCore R x) :=
    Classical.choice (exists_model P.region P.four hx)
  let w (x y : U A) :=
    if h : InCore R x ∧ InCore R y then raw (m x h.1) y else 0
  have val (x y : U A) (hx : InCore R x) (hy : InCore R y) :
      w x y = raw (m x hx) y := dif_pos ⟨hx,hy⟩
  exact ⟨{
    w := w
    short := by
      intro x y p hp
      unfold w at hp
      split at hp
      · rename_i hxy
        exact P.raw_short (m x hxy.1) hxy.2 hp
      · simp at hp
    diag := fun {x} hx => (val x x hx hx).trans (P.raw_diag (m x hx))
    mass := by
      intro x y
      unfold w
      split
      · rename_i hxy
        exact P.raw_mass (m x hxy.1) hxy.2 _
      · simpa using Real.exp_nonneg (overhead R * h)
    direct_lower := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).1
    off_direct := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).2
    localize := by
      intro E _ _ _ x N q hx test
      obtain ⟨Q,hQ,hQx,error⟩ := P.localize (m x hx) test
      refine ⟨Q,hQ,hQx,fun y hy => ?_⟩
      rw [val x y hx hy, raw_eval]
      exact error y hy
  }⟩
end Plan
end Trim
theorem KernelClaim.assemblyStep [CarrierClaim] : KernelClaim := by
  constructor
  intro A R X h hg hX hh
  exact Trim.Plan.packet ⟨hg,hX,hh,rfl,rfl⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- Curves.Continuation.Passage
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L MatrixApprox
open Real (log)
variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}
public def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))
lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)
lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)
public def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)
public structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k
public structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g
variable {S S' : Set (Matrix ι ι ℂ)}
namespace DiskHull
variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf
lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1
lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1
lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le
lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound
lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n
end DiskHull
variable {z : ℕ → ℂ}
lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large
lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))
namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)
lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ
lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]
variable [DecidableEq ι]
public def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)
lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])
lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]
lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))
end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- Curves.Continuation.Course
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}
public structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z
namespace Course
variable (c : Course R k t z) {i : ℕ}
include c
lemma pos : 0 < R := one_pos.trans_le c.radius
lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])
lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]
lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])
lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)
lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))
lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))
lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩
variable {s : System A ι}
lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩
public def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))
lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]
public def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩
lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)
end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- Curves.Continuation.Conclusion
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox MumfordTate.L
open Real (log)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m t n : ℕ}
theorem cut_small {d : ℂ} {F : Matrix (Fin m × ι) (Fin n × ι) ℂ}
    {T : Matrix ι ι ℂ} {j : ℝ}
    (h : Paid j (F * (translateMat n m d ⊗ₖ (1 : Matrix ι ι ℂ)) -
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T)) :
    MatSmall j (cut d F.prodSwap - T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [← MatSmall.prodSwap_iff, cut, prodSwap_sub, prodSwap_mul,
    prodSwap_prodSwap, prodSwap_kron, prodSwap_kron]
  exact h.small
variable {R k X : ℝ}
theorem Passage.model {z : ℕ → ℂ} {S S' : Set (Matrix ι ι ℂ)}
    {T : Matrix ι ι ℂ} {r : ℝ}
    (a : Passage k t m (4*X*m) z S' T)
    (b : Passage k t m (4*X*m) z S T)
    (j : Journey k t z) (hm : 1 ≤ (m : ℝ))
    (hx : 1000*k*len m t ≤ X*m)
    (hr : LowRank r (a.eval - b.eval)) :
    HasModel (20*k*len m t) (-2*X*m) r (-40*k*m) S (z 0 - z t) T a.eval.prodSwap := by
  have h1 : (m : ℝ) ≤ k*m := le_mul_of_one_le_left (by positivity) j.large
  have h2 : k*m ≤ k*len m t := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_len ..)) j.nonneg
  have bound :
      16*k*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*k*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [j.large, Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M, hb, hn, he⟩ := (b.hull j hm).approx
  have err : Paid (-2*X*m) (M - b.eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound, hx, h2, h1, hm])
  have hr' : LowRank r (b.eval - a.eval) := neg_sub a.eval b.eval ▸ hr.neg
  refine ⟨((MatSmall.of_op (a.hull j hm).norm_le).mono bound).prodSwap,
    (cut_small (a.low j)).mono (by linarith only [h1, hm]),
    M.prodSwap, mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),
    ((MatSmall.of_op hn).mono bound).prodSwap, ?_,
    (Near.of_corrected err.small hr').symm.prodSwap⟩
  have test := paid_translate (len m t) m j.nonneg (j.size _ (Nat.zero_le _))
  have htest : -2*X*m + (2+k)*m ≤ -80*k*m := by linarith only [hx, h2, h1, hm]
  have acc := ((err.mul (test.kron_one ι)).mono htest).add (b.low j)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at acc
  exact (cut_small acc).mono (by linarith only [h1, hm, fee_le (K := ℂ)])
theorem prodSwap_conv {K I J : Type} [Semiring K] (m : ℕ) (F : Matrix I J (PowerSeries K)) :
    (conv m m F).prodSwap = jetMat m F :=
  Matrix.ext fun i j => (jetMat_apply m F i j).symm
variable {A : Finset ℂ} {s : System A ι} {z : ℕ → U A}
theorem Course.raw_eval (c : Course R k t z)
    (g : s.BackwardGauge (4 * R) X t m (z t)) :
    (c.raw g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl
end
theorem ContinuationClaim.assemblyStep [KernelClaim] : ContinuationClaim := by
  intro R k0 hR hk0
  let k := max k0 (overhead (4 * R))
  have hk : 1 ≤ k := hk0.trans (le_max_left ..)
  refine ⟨exp (-1000*k), Real.exp_pos _, fun t => ?_⟩
  have ht : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  refine ⟨20*k*2^t + 4, by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * overhead (4 * R) * (t + 1)),
    eventually_ge_atTop (1000*k*2^t), eventually_ge_atTop (4 : ℝ)]
      with X hlarge hprec hx
  intro m hm A hg ι ι' ι'' _ _ _ _ s z hz a b hd hs ha hb
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  have hle : R ≤ 4 * R := by linarith only [hR]
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono hle)
    ((hz.inCore le_rfl).mono hg.pos hle) hlarge hm control
  have c : Course R k t z := ⟨hg.one_le, le_max_right .., hz⟩
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have modeled := (c.raw g).model (c.localized g) c.journey (huge.trans hm)
    (by rw [hl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hprec (by positivity))
    (c.rank g)
  rw [c.raw_eval] at modeled
  have overhead_le :
      m / X^20 + m / X^20 + log (Fintype.card ι) + log (Fintype.card ι) ≤ 4 * m := by
    have hf : m / X^20 ≤ m := div_le_self (by positivity) huge
    have hlog : log (Fintype.card ι) ≤ m := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h|h
      · rw [← h, Real.log_zero]; exact Nat.cast_nonneg _
      exact ((Real.log_le_iff_le_exp h).mpr hd).trans hf
    linarith only [hf, hlog]
  refine (modeled.transform ha hb overhead_le ?_).mono ?_ ?_ le_rfl ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rw [hl, add_mul, ← mul_assoc]
  · linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hk, show k0 ≤ k from le_max_left ..]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

theorem OMA.solution : OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1.H1 := by
  have hCarrierClaim : OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
    @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep
  have hKernelClaim : OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
    @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
      hCarrierClaim
  have hContinuationClaim : OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
    @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
      hKernelClaim
  exact hContinuationClaim
