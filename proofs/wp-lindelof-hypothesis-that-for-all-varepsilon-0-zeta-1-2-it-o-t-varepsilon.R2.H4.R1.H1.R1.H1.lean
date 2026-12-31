import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H1_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H1.R1.H1.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Kernel ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]
open scoped Classical in
structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
variable {q e : ℕ} [Fact q.Prime]
section Naturality
variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)
private def via (g : WittVector q R →+* S) (f : (TruncatedWittVector q e) R → S)
    (h : ∀ x, f (truncate e x) = g x) : (TruncatedWittVector q e) R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]
def map (f : R →+* S) : (TruncatedWittVector q e) R →+* (TruncatedWittVector q e) S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)
@[simp]
theorem coeff_map (f : R →+* S) (x : (TruncatedWittVector q e) R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl
private theorem pow_zero [CharP R q] : (q : (TruncatedWittVector q e) R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne
variable (q e) in
def teich : R →*₀ (TruncatedWittVector q e) R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
@[simp]
theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]
end Naturality
section Approximation
variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)
private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩
private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']
include b in
variable (e) in
private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ (TruncatedWittVector q e) R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* (TruncatedWittVector q e) R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl
end Approximation
variable (q e) in
theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ (TruncatedWittVector q e) (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]
structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc
variable (q e) in
theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨{ grid := Finset.univ.image f
            card := ?_
            unit_pow := ?_
            enc := (map f).toAddMonoidHom.comp b.toAddMonoidHom
            injective := ?_
            inside := ?_
            covers := ?_ }⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne f h)
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _ this, map_one]
  · intro x y h
    change map f (b x) = map f (b y) at h
    apply b.injective
    ext i
    apply f.injective
    rw [← coeff_map, h, coeff_map]
  · intro x i
    change (map f (b x)).coeff i ∈ _
    rw [coeff_map]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), ?_⟩
    change map f (b _) = y
    rw [AddEquiv.apply_symm_apply]
    ext i
    rw [coeff_map, TruncatedWittVector.coeff_mk, hx]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem _simp_0273_mat_inv_1.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su0 + 1} m], Eq.{max (_su0 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su0 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat_inv.{_su0, _su1, _su2}
@[simp] theorem _simp_0273_inv_mat_2.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su1 + 1} n], Eq.{max (_su1 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su1 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv_mat.{_su0, _su1, _su2}
def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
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
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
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
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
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
def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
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
structure Tame (h : ℝ) (z : ι → K) : Prop where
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
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MvPolynomial
variable {B ι K : Type*} [Fintype B] [Fintype ι]
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)
theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl
theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)
section
variable [Field K]
open Classical in
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittInterpolation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
variable {q e n : ℕ} [Fact q.Prime]
variable {R S F : Type} [CommRing R] [CommRing S] [Field F]
def sel (n : ℕ) (x : (TruncatedWittVector q e) R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))
theorem map_sel (f : R →+* S) (n : ℕ) (x : (TruncatedWittVector q e) R) :
    f (sel n x) = sel n (map f x) := by
  simp [sel]
theorem sel_sub_enc (hn : n ≠ 0) (g : Grid q e n F)
    (x y : Fin n → (ZMod (q ^ e))) :
    sel n (g.enc x - g.enc y) = if x = y then 1 else 0 := by
  have hq : q ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : q.Prime).one_lt hn)
  split
  · rename_i h
    simp [h, sel, hq]
  rename_i h
  rw [← map_sub]
  have : g.enc (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun e => h (g.injective e))
  rw [ne_eq, TruncatedWittVector.ext_iff, not_forall] at this
  obtain ⟨i, hi⟩ := this
  rw [TruncatedWittVector.coeff_zero] at hi
  have h0 : 0 ∈ g.grid := by simpa using g.inside 0 i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 := g.unit_pow (g.inside (x - y) i) h0 hi
  rw [sub_zero] at h1
  exact sub_eq_zero.mpr h1.symm
variable {A I : Type}
private def coords (x : A → (TruncatedWittVector q e) F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2
open MvPolynomial hiding map
section Degree
variable [Fintype A] [Fintype I]
omit [Fact q.Prime] [Fintype A] in
private theorem degree_sel (f : I → (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R)) :
    totalDegree (∏ i, sel n (f i)) ≤ q ^ n * ∑ i, ∑ j, totalDegree ((f i).coeff j) := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold sel
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
variable (q e F) in
private theorem degree_bound (L : I → A → ℤ) :
    ∃ d : ℕ, ∀ n (a b : I → (TruncatedWittVector q e) F),
      ∃ p : (MvPolynomial (A × Fin e)) F, p.totalDegree ≤ q ^ n * d ∧
        ∀ y, eval (coords y) p =
          ∏ i, sel n (a i * (∑ j, L i j • y j) - b i) := by
  let B := (I → (TruncatedWittVector q e) F) × (I → (TruncatedWittVector q e) F)
  let R := B → F
  let const (f : B → (TruncatedWittVector q e) F) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    .mk q fun j => C (fun u => (f u).coeff j)
  let Y (i : A) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) := .mk q fun j => X (i, j)
  let v (i : I) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    const (fun u => u.1 i) * (∑ j, L i j • Y j) - const (fun u => u.2 i)
  refine ⟨∑ i, ∑ j, totalDegree ((v i).coeff j), fun n a b => ?_⟩
  let p := ∏ i, sel n (v i)
  let specialize := Pi.evalRingHom (fun _ : B => F) (a, b)
  refine ⟨MvPolynomial.map specialize p, ?_, ?_⟩
  · refine le_trans ?_ (degree_sel v)
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset ..)
  intro y
  let ev := (eval (coords y)).comp (MvPolynomial.map specialize)
  have econst (f : B → (TruncatedWittVector q e) F) : map ev (const f) = f (a, b) := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (C _)) = _
    rw [map_C, eval_C]
    rfl
  have eY (i : A) : map ev (Y i) = y i := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (X _)) = _
    rw [map_X, eval_X]
    rfl
  change ev (∏ i, sel n (v i)) = _
  simp only [map_prod, map_sel, v, map_sub, map_mul, econst, map_sum, map_zsmul, eY]
end Degree
def Grid.vec (g : Grid q e n F) (y : Fin n → A → (ZMod (q ^ e))) (j : A) : (TruncatedWittVector q e) F :=
  g.enc (fun i => y i j)
private def nodes (g : Grid q e n F) :
    (Fin n → A → (ZMod (q ^ e))) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : (TruncatedWittVector q e) F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩
open OAI.NumberTheory.Transcendence.Grid
variable [Fintype A] [DecidableEq A]
private theorem interpolation_kernel (g : Grid q e n F) (z : A → (TruncatedWittVector q e) F) :
    ∃ k : (Fin n → A → (ZMod (q ^ e))) → F, ∀ p : (MvPolynomial (A × Fin e)) F, p.totalDegree < q ^ n →
      ∑ y, k y * eval (coords (g.vec y)) p = eval (coords z) p := by
  let node (_ : A × Fin e) (i : g.grid) := i.val
  refine ⟨(fun y => eval (coords z) (mvL node (nodes g y))), ?_⟩
  intro p hp
  have hdeg (b) : degreeOf b p < Fintype.card g.grid := by
    rw [Fintype.card_coe, g.card]
    exact (degreeOf_le_totalDegree ..).trans_lt hp
  refine Eq.trans ?_ (eval_mvL_interp (z := node) (fun _ => Subtype.val_injective) hdeg _)
  apply Fintype.sum_equiv (nodes g)
  intro y
  exact mul_comm ..
variable (q e F) in
theorem interpolation [Fintype I] (L : I → A → ℤ) :
    ∃ c : ℕ, ∀ n (g : Grid q e (n + c) F) (z : A → (TruncatedWittVector q e) F),
      ∃ k : (Fin (n + c) → A → (ZMod (q ^ e))) → F, ∀ (a b : I → (TruncatedWittVector q e) F),
        (∑ y, k y * ∏ i, sel n (a i * (∑ j, L i j • g.vec y j) - b i)) =
          ∏ i, sel n (a i * (∑ j, L i j • z j) - b i) := by
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd⟩ := degree_bound q e F L
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hq.one_lt
  refine ⟨c, fun n g z => ?_⟩
  obtain ⟨k, hk⟩ := interpolation_kernel g z
  refine ⟨k, fun a b => ?_⟩
  obtain ⟨p, hdeg, hp⟩ := hd n a b
  simp_rw [← hp]
  apply hk
  rw [pow_add]
  exact hdeg.trans_lt (Nat.mul_lt_mul_of_pos_left hc (pow_pos hq.pos _))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Interpolation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
open WittPacking
open Polynomial hiding map
variable {I J A F : Type} {q e n : ℕ} [Fact q.Prime] [Field F]
private def slope (n : ℕ) (u x z : (TruncatedWittVector q e F)) : Polynomial F :=
  sel n ((teich q e) X * map C u + map C x - map C z)
private theorem eval_slope (u x z : (TruncatedWittVector q e F)) (t : F) :
    (slope n u x z).eval t = sel n ((teich q e) t * u + x - z) := by
  have spec (w : (TruncatedWittVector q e F)) : map (evalRingHom t) (map C w) = w := by ext; simp
  change evalRingHom t (sel n _) = _
  rw [map_sel, map_sub, map_add, map_mul, map_teich, spec, spec, spec]
  simp
private def point (g : Grid q e n F) (t : F) (x u : Fin n → A → (ZMod (q ^ e))) (a : A) : (TruncatedWittVector q e F) :=
  g.vec u a + (teich q e) t⁻¹ * g.vec x a
variable [Fintype A]
private theorem pack (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (x : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • g.vec x a = g.enc (L ∘ x) := by
  have : L ∘ x = ∑ a, l a • (fun i => x i a) := by
    funext i
    rw [Finset.sum_apply]
    exact h _
  rw [this, map_sum]
  simp only [map_zsmul, Grid.vec]
private theorem at_point (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (t : F) (x u : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • point g t x u a = g.enc (L ∘ u) + (teich q e) t⁻¹ * g.enc (L ∘ x) := by
  simp only [point, smul_add, Finset.sum_add_distrib]
  rw [← pack g h, ← pack g h, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm ..).symm
variable [DecidableEq A] [Fintype I] [Fintype J]
variable (F) [IsAlgClosed F] [CharP F q]
theorem kernels (L : I → (A → (ZMod (q ^ e))) → (ZMod (q ^ e))) (M : J → (A → (ZMod (q ^ e))) → (ZMod (q ^ e)))
    (hL : ∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a)
    (hM : ∀ j, ∃ c : A → ℤ, ∀ v, M j v = ∑ a, c a • v a) :
    ∃ c, ∀ n, n ≠ 0 → Nonempty (Kernel F L M n (n + c)) := by
  choose l hl using hL
  choose m hm using hM
  obtain ⟨c, hc⟩ := interpolation q e F (Sum.elim l m)
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨g⟩ := grid_nonempty q e F hn
  obtain ⟨g'⟩ := grid_nonempty q e F (show n + c ≠ 0 by omega)
  choose k hk using hc n g'
  refine ⟨{
    center t x y u := k (point g t x u) y
    old t lx ly o := sel n (g'.enc ly - ((teich q e) t⁻¹ * g.enc lx + g.enc o))
    added t my p := sel n ((teich q e) t * g'.enc my - g.enc p)
    poly x u o p :=
      (∏ i, C (sel n (g.enc (L i ∘ u) - g.enc (o i)))) *
        (∏ j, slope n (g.enc (M j ∘ u)) (g.enc (M j ∘ x)) (g.enc (p j)))
    eval := ?_
    at_zero := ?_
  }⟩
  · intro x u o p t ht
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    have h := hk (point g t x u) (Sum.elim (fun _ => 1) (fun _ => (teich q e) t))
      (Sum.elim (fun i => (teich q e) t⁻¹ * g.enc (L i ∘ x) + g.enc (o i)) (fun j => g.enc (p j)))
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      fun i => pack g' (hl i), fun j => pack g' (hm j)] at h
    rw [h]
    apply congrArg₂ (· * ·)
    ·
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [at_point g (hl i), ← sub_sub, add_sub_cancel_right]
    ·
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [at_point g (hm j), mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one,
        one_mul]
  · intro x u o p
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    simp [sel_sub_enc hn, Finset.prod_boole, ← ite_and, and_comm]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical
lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  simp only [hull_eq_sup, Finset.sup_union]
lemma hull_image_smul (r : ℝ) (s : Finset Plane) :
    hull (s.image (r • ·)) = r • hull s := by
  apply SetLike.ext'
  rw [coe_hull, Finset.coe_image, coe_smul, coe_hull, ← convexHull_smul]
  rw [Set.smul_set_insert, smul_zero]
  rfl
lemma coe_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) := by
  rw [coe_hull, Set.insert_eq_of_mem hs]
lemma hull_add (s t : Finset Plane) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    hull (s + t) = hull s + hull t := by
  have h : 0 ∈ s + t := by simpa using Finset.add_mem_add hs ht
  apply SetLike.ext'
  rw [coe_hull_of_zero_mem h, Finset.coe_add, convexHull_add,
    coe_add, coe_hull_of_zero_mem hs, coe_hull_of_zero_mem ht]
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Decompose ===
section
section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f : PL}
lemma Cvx.exists_cell (hf : f.Cvx) (hh : f.Homog) (hn : 0 ≤ f) :
    ∃ K : Cell, K.support = f := by
  obtain ⟨s, hs, eq⟩ := hf.exists_lin hh
  refine ⟨Cell.hull s, PL.ext fun P => eq_of_forall_ge_iff fun r => ?_⟩
  rw [Cell.support_hull_le]
  have h : f P ≤ r ↔ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
    rw [eq, sup'_apply, Finset.sup'_le_iff]
    simp
  rw [← h]
  exact ⟨And.right, fun h => ⟨(hn P).trans h, h⟩⟩
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm
lemma Homog.exists_cvx_add_cell (hf : f.Homog) :
    ∃ K : Cell, (f + K.support).Cvx := by
  obtain ⟨g, hg, gh, hfg⟩ := hf.exists_cvx_add
  obtain ⟨s, hs, eq⟩ := hg.exists_lin gh
  obtain ⟨x, hx⟩ := hs
  let p : Pair := ⟨x, 0⟩
  have h : p.pl ≤ g := by
    rw [eq]
    exact Finset.le_sup' (fun x => (Pair.mk x 0).pl) hx
  obtain ⟨K, hK⟩ := (hg.sub_pair p).exists_cell
    (gh.sub (p.homog rfl)) (sub_nonneg.mpr h)
  refine ⟨K, ?_⟩
  rw [hK, ← add_sub_assoc]
  exact hfg.sub_pair _
end PL
namespace Cell
lemma convexify {s : Finset PL} (h : ∀ f ∈ s, f.Homog) :
    ∃ K : Cell, ∀ f ∈ s, (f + K.support).Cvx := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert f s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨K, hK⟩ := h.1.exists_cvx_add_cell
    obtain ⟨L, hL⟩ := ih h.2
    refine ⟨K + L, ?_⟩
    rw [support_add, Finset.forall_mem_insert]
    constructor
    · rw [← add_assoc]
      exact hK.add L.cvx_support
    · intro g hg
      rw [add_comm K.support, ← add_assoc]
      exact (hL g hg).add K.cvx_support
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Lattice ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable (K L : Cell)
lemma finiteConv_support : K.support.FiniteConv L.support :=
  PL.finiteConv_of_nonneg K.support_nonneg L.support_nonneg
private lemma intersection :
    ∃ M : Cell, (M : Set Plane) = (K : Set Plane) ∩ L ∧
      M.support = K.support.conv L.support := by
  have h := K.finiteConv_support L
  have cv := K.cvx_support.conv L.cvx_support h
  have hg := K.homog_support.conv L.homog_support h
  have hn := PL.conv_nonneg K.support_nonneg L.support_nonneg
  obtain ⟨M, hM⟩ := cv.exists_cell hg hn
  refine ⟨M, Set.ext fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩, hM⟩
  · refine K.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add P 0
  · refine L.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add 0 P
  · rintro ⟨hxK, hxL⟩
    refine M.mem_iff.mpr fun P => ?_
    rw [hM]
    obtain ⟨Q, R, rfl, hQR⟩ := h.attain P
    rw [hQR, inner_add_right]
    exact add_le_add (K.inner_le_support hxK _) (L.inner_le_support hxL _)
instance : Lattice Cell where
  inf K L := {
    carrier := (K : Set Plane) ∩ L
    zero_mem' := ⟨K.zero_mem, L.zero_mem⟩
    fg' := by
      obtain ⟨M, h, _⟩ := K.intersection L
      rw [← h]
      exact M.fg
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h g _ hx := ⟨h hx, g hx⟩
@[simp] lemma coe_inf : ((K ⊓ L : Cell) : Set Plane) = (K : Set Plane) ∩ L := rfl
@[simp] lemma mem_inf {x : Plane} : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl
lemma support_inf : (K ⊓ L).support = K.support.conv L.support := by
  obtain ⟨M, h, hM⟩ := K.intersection L
  have he : K ⊓ L = M := SetLike.ext' h.symm
  rw [he, hM]
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LinearView ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
variable {S : Type}
def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))
def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L
variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}
def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise
section mass
variable (f g : Profile)
lemma integrable : Integrable f angular := f.continuous.integrable_angular
theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable
theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero ▸ mass_mono f.zero_le
theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable
theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  apply Profile.ext; intro _
  exact max_add_min ..
theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..
end mass
section span
theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl
@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl
theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl
theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl
end span
section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)
theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]
theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall
theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)
theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  apply Profile.ext; intro p
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])
theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  apply Profile.ext; intro p
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)
theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  apply Profile.ext; intro p
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])
end masks
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp
theorem exists_add_span (f : Profile) :
    ∃ s t : Finset Plane, f + span s = span t := by
  obtain ⟨K, hf⟩ := f.homog.exists_cvx_add_cell
  change (f + K.profile).toPL.Cvx at hf
  obtain ⟨L, eq⟩ := hf.exists_cell (homog _) (nonneg _)
  refine ⟨K.vertices, L.vertices, ?_⟩
  rw [span_vertices, span_vertices]
  exact toPL_injective eq.symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostComparison ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]
lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)
lemma Valid.readCost_after {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {s : ι → Finset Plane} (hx : p.Valid V x (Profile.mask s))
    (y : E → H) (g : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) g = p.readCost V y g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  simpa only [hx.eq_zero, (hx.read y t).eq_zero, add_zero, zero_add] using
    p.readCost_swap V x s y t
end
variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}
private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le
theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreshCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
lemma Shares.part_unit {E G : Type} [AddCommGroup G]
    {x : E → G} (a : Shares Unit x) (i : Unit) :
    a.part i = x a.base := by
  cases i
  simpa [finsum_eq_sum_of_fintype] using a.sum_part
lemma View.center_read_single {E G : Type} [AddCommGroup G]
    (V : View Plane E) (x : E → G) (s : Finset Plane) :
    (V.read x (fun _ : Unit => s)).center =
      ((V ⊔ View.copies s x).comap Shares.base).center := by
  apply View.center_ext
  intro t ht a b
  simp [ht, Shares.part_unit]
namespace Price
variable {K E G : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
variable [Finite E] [AddCommGroup G] [Finite G]
lemma center_read_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.center (V.read x (fun _ : Unit => s)) = p.center (V ⊔ View.copies s x) :=
  p.center_congr _ Shares.base_surjective (V.center_read_single x s).symm
lemma baseline_single (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) :
    p.baseline G (fun _ : Unit => s) = 0 := by
  rw [baseline, center_read_single]
  rw [bot_sup_eq, show View.copies s (fun _ : Unit => (0 : G)) = ⊥ from
      View.ext fun _ _ _ => by simp, p.center_bot]
lemma maskCost_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.maskCost V x (fun _ : Unit => s) = p.center (V ⊔ View.copies s x) - p.center V := by
  rw [maskCost, center_read_single, baseline_single, sub_zero]
end Price
namespace Read
open Profile
def value (G : Type) (f : Profile) : ℝ := Real.log (Nat.card G) * f.mass
lemma value_add (G : Type) (f g : Profile) :
    value G (f + g) = value G f + value G g := by
  simp [value, mass_add, mul_add]
lemma value_modular (G : Type) (f g : Profile) :
    value G (f ⊔ g) + value G (f ⊓ g) = value G f + value G g := by
  simp [value, ← mul_add, mass_sup_add_mass_inf]
lemma value_span (G : Type) (s : Finset Plane) :
    value G (span s) = (Cell.hull s).width * Real.log (Nat.card G) := by
  rw [mul_comm, Cell.width_eq_angular]
  rfl
variable {ι κ : Type}
def total (G : Type) (s : ι → Finset Plane) : ℝ := ∑ᶠ i, value G (span (s i))
lemma total_sumElim [Finite ι] [Finite κ]
    (G : Type) (s : ι → Finset Plane) (t : κ → Finset Plane) :
    total G (Sum.elim s t) = total G s + total G t := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [total, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
end Read
section
variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]
private def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]
private lemma concat_surjective :
    Function.Surjective (concat (ι := ι) (κ := κ) (G := G)) := by
  intro b
  let u (i : ι) := b.part (.inl i)
  let v (j : κ) := b.part (.inr j)
  have eq : (∑ᶠ i, u i) + (∑ᶠ j, v j) = 0 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using b.sum_part
  refine ⟨⟨⟨_, u, rfl⟩, fun j => -v j, ?_⟩, Shares.ext (Subsingleton.elim ..) ?_⟩
  · exact (finsum_neg_distrib v).trans (eq_neg_of_add_eq_zero_left eq).symm
  · funext i
    cases i <;> simp [concat, u, v]
end
namespace ColdPrice
open Read Profile
variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]
private lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.center ((View.read ⊥ (id : G → G) s).read Shares.base t) =
      p.baseline G (Sum.elim s t) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold Price.baseline
  apply p.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr, concat]
def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s
omit [AddCommGroup G] in
lemma center_copies_value (s : Finset Plane) :
    p.center (View.copies s (id : G → G)) = value G (span s) := by
  rw [p.center_copies, value_span, Cell.width_hull]
private lemma center_read_fresh (s : ι → Finset Plane) :
    p.center (View.read ⊥ (id : G → G) s) = total G s := by
  cases nonempty_fintype ι
  calc
    _ = p.center (View.pi fun i => View.copies (s i) (id : G → G)) := by
      refine p.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
      exact View.center_ext fun r hr a b => by simp [hr]
    _ = _ := by simp only [p.center_pi, center_copies_value, total, finsum_eq_sum_of_fintype]
lemma freshCost_eq (s : ι → Finset Plane) :
    p.freshCost G s = total G s - p.baseline G s := by
  rw [freshCost, Price.maskCost, center_read_fresh, p.center_bot, sub_zero]
lemma freshCost_single (s : Finset Plane) :
    p.freshCost G (fun _ : Unit => s) = value G (span s) := by
  rw [freshCost, p.maskCost_single, bot_sup_eq, center_copies_value, p.center_bot, sub_zero]
lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.read ⊥ (id : G → G) s) Shares.base t =
      p.freshCost G t - p.freshCost G (Sum.elim s t) := by
  rw [Price.maskCost, center_read_read_fresh, center_read_fresh,
      freshCost_eq, freshCost_eq, total_sumElim]
  abel
lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.copies x (id : G → G)) id t =
      p.freshCost G t - p.freshCost G (Sum.elim (fun _ : Unit => x) t) := by
  rw [← maskCost_fresh,
      ← p.maskCost_center (View.read ..), View.center_read_single, bot_sup_eq,
      p.maskCost_center]
  exact (p.maskCost_comap _ _ t _ Shares.base_surjective).symm
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Baseline ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise
variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]
lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)
namespace ColdPrice
variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]
section
variable {G : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E]
variable (V : View Plane E) (x : E → G)
lemma maskCost_group {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  have e := p.maskCost_swap V x s x t
  rw [p.maskCost_eq_zero ((V.shared_read x t).group h), add_zero] at e
  rw [← e]
  exact le_add_of_nonneg_right (p.maskCost_nonneg ..)
lemma maskCost_comp (s : ι → Finset Plane) (f : κ → ι) (hf : Function.Surjective f) :
    p.maskCost V x (s ∘ f) = p.maskCost V x s := by
  refine le_antisymm (p.maskCost_group _ _ ?_) (p.maskCost_group _ _ fun j => ⟨f j, le_rfl⟩)
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, le_rfl⟩
end
variable (G : Type) [AddCommGroup G] [Finite G]
private lemma freshCost_eq_of_min (s : ι → Finset Plane) (i : ι)
    (h : ∀ j, span (s i) ≤ span (s j)) :
    p.freshCost G s = value G (span (s i)) := by
  rw [← p.freshCost_single]
  exact le_antisymm (p.maskCost_group _ _ fun _ => ⟨i, le_rfl⟩)
    (p.maskCost_group _ _ fun j => ⟨(), h j⟩)
private def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z
private lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]
private lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  apply Profile.ext; intro a
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])
omit [Nonempty ι] in
private lemma baseline_shift_le (s : ι → Finset Plane) (z : Finset Plane) :
    p.baseline G (shift z ∘ s) ≤
      p.baseline G s + p.baseline G (fun _ : ι => z) := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : G))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      p.baseline G t = p.center (V.map f) := by
    apply p.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  rw [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move (fun x => x.1 + x.2) _ (by simp [pairs, Finset.image_add_product, shift])]
  exact p.center_map_add_le V Prod.fst Prod.snd
private lemma freshCost_shift_ge (s : ι → Finset Plane) (z : Finset Plane) :
    p.freshCost G s + value G (span z) ≤ p.freshCost G (shift z ∘ s) := by
  cases nonempty_fintype ι
  let t : ι → Finset Plane := fun _ => z
  have totals : total G (shift z ∘ s) = total G s + total G t := by
    simp [total, t, span_shift, value_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have ez : p.freshCost G t = value G (span z) :=
    p.freshCost_eq_of_min G t (Classical.arbitrary ι) (fun _ => le_rfl)
  rw [← ez, freshCost_eq, freshCost_eq, freshCost_eq, totals, sub_add_sub_comm]
  exact sub_le_sub_left (p.baseline_shift_le G s z) _
private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t
private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons, mask_sumElim, mask_const]
section
variable (ih : ∀ t : ι → Finset Plane, p.freshCost G t = value G (mask t))
include ih
private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    value G (mask (cons x t)) ≤ p.freshCost G (cons x t) := by
  let u (i : ι) := t i ∪ x
  have he : p.freshCost G (cons x u) = value G (span x) := by
    refine p.freshCost_eq_of_min G (cons x u) (.inl ()) ?_
    rintro (_ | i)
    · exact le_rfl
    exact span_mono Finset.subset_union_right
  have h : value G (mask t) - p.freshCost G (cons x t) ≤
      value G (span x ⊔ mask t) - value G (span x) := by
    rw [sup_comm, ← mask_union_span, ← ih t, ← ih u, ← he,
      cons, cons, ← maskCost_copies, ← maskCost_copies]
    exact p.maskCost_group _ _ (fun i => ⟨i, span_mono Finset.subset_union_left⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]
private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    p.freshCost G (cons x t) ≤ value G (mask (cons x t)) := by
  have h : value G (span x ⊔ mask t) - value G (span x) ≤
      value G (mask t) - p.freshCost G (cons x t) := by
    rw [← ih, cons, ← maskCost_copies, hy, ← span_union,
      ← p.center_copies_value, ← p.center_copies_value, View.copies_union,
      ← p.maskCost_single]
    exact p.maskCost_group _ _ (fun i => ⟨(), hy ▸ mask_le t i⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]
private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    p.freshCost G (cons x t) = value G (mask (cons x t)) := by
  refine le_antisymm ?_ (p.le_freshCost_cons G ih x t)
  obtain ⟨z, y, eq⟩ := (mask t).exists_add_span
  apply (add_le_add_iff_right (value G (span z))).mp
  refine (p.freshCost_shift_ge G (cons x t) z).trans ?_
  have ec : shift z ∘ cons x t = cons (shift z x) (shift z ∘ t) := by
    funext i
    cases i <;> rfl
  rw [← value_add, ← mask_shift, ec]
  exact p.freshCost_cons_le_convex G ih _ _ y ((mask_shift t z).trans eq)
end
theorem freshCost_eq_value (s : ι → Finset Plane) :
    p.freshCost G s = value G (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      p.freshCost G s = value G (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    rw [show t = fun _ => t i from funext fun _ => congrArg t (Subsingleton.elim ..),
      mask_const]
    exact p.freshCost_eq_of_min G _ i (fun _ => le_rfl)
  · intro α _ _ ih _ t
    classical
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j, hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let f : Unit ⊕ {j // j ≠ i} → α := Sum.elim (fun _ => i) Subtype.val
    have hf : Function.Surjective f := by
      intro j
      by_cases hj : j = i
      · exact ⟨.inl (), hj.symm⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    rw [← mask_comp t f hf, freshCost, ← p.maskCost_comp _ _ t f hf, et]
    exact p.freshCost_cons G ih _ _
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Polynomial ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
variable {K S X : Type} [Field K]
private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e
theorem polynomial_curve [Finite X]
    (p : Schanuel.TensorPrice.Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  classical
  let := Fintype.ofFinite X
  let O := M.finite_supp.toFinset
  let g := (Subtype.val : O → S)
  let w := p.width g
  have hw : 0 ≤ w := p.width_nonneg _
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + w * ε by
    refine ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    refine ((h (ε / (w + 1)) (by positivity)).2.trans ?_)
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ :=
    ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  have hn' : 0 < n := Nat.zero_le D |>.trans_lt hn
  let I := Fin 2 → Fin (n + 1)
  obtain ⟨v, hv, hres⟩ : ∃ v : I → K, Function.Injective v ∧ ∀ i, u.Res (r (v i)).obj := by
    obtain ⟨a, ha⟩ := Countable.exists_injective_nat I
    let e := Set.Infinite.natEmbedding _ hf
    exact ⟨Subtype.val ∘ e ∘ a, Subtype.val_injective.comp (e.injective.comp ha),
      fun i => (e (a i)).property⟩
  let m (i : I) := (Lagrange.basis Finset.univ v i).eval 0
  let t (i : I) (y : Fin n → X) := tpow (fun x => (f x).eval (v i)) n y * m i
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := by
    have hsize : n * D < Fintype.card I := by
      simp only [I, Fintype.card_fun, Fintype.card_fin]
      nlinarith
    rw [show ∑ i, t i = _ from (interpolate v hv f D
      (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n hsize).symm]
    exact (r 0).power_obj n
  have hs : (M.pow n).supp ⊆ Set.range g :=
    (M.supp_pow n).trans (by simp [g, O])
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g hs (e.symm ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj := by
    apply ((hres i).pow n).trans
    rw [← Raw.power_obj]
    exact Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const (m i)))
  refine ⟨fun h => hri.ne hi (by rw [h, zero_pow hn'.ne']), ?_⟩
  rw [e, p.pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_add, ← p.pow u, mul_comm _ (w * ε), mul_assoc]
  exact hp.trans (add_le_add (p.res hri) (mul_le_mul_of_nonneg_left hbits hw))
end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Read Profile
namespace ColdPrice
variable {K E : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable [Finite E] [Nonempty E]
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
lemma baseline_formula (s : ι → Finset Plane) :
    p.baseline G s = total G s - value G (mask s) := by
  rw [← p.freshCost_eq_value, freshCost_eq, sub_sub_cancel]
variable {G}
variable (V : View Plane E) (x : E → G)
lemma enlarge {s t : ι → Finset Plane} (h : ∀ i, s i ⊆ t i) :
    p.maskCost V x t - p.maskCost V x s ≤ value G (mask t) - value G (mask s) := by
  have raw : p.center (V.read x t) - p.center (V.read x s) ≤ total G t - total G s := by
    cases nonempty_fintype ι
    let u (i : ι) (a : Shares ι x) := a.part i
    have hold (i : ι) : (V.read x s).center.HoldsOn (s i) (u i) :=
      fun _ hr => ((V.has_read_part x s i _ hr).center).holds
    have vw : V.read x t = V.read x s ⊔ View.join (fun i => View.copies (t i) (u i)) := by
      apply View.ext; intro r a b
      constructor
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨ha, hb, fun i hr => hc i (h i hr)⟩, hc⟩
      · rintro ⟨⟨ha, hb, -⟩, hc⟩
        exact ⟨ha, hb, hc⟩
    rw [vw, sub_le_iff_le_add']
    have hu (i : ι) : Cell.hull (s i) ⊔ Cell.hull (t i) = Cell.hull (t i) :=
      sup_eq_right.mpr (span_le_span.mp (span_mono (h i)))
    simpa only [hu, sub_mul, total, finsum_eq_sum_of_fintype, value_span,
      Finset.sum_sub_distrib] using p.center_reveal_many _ u (fun i => Cell.hull (s i)) t
        (fun i => View.holdsOn_hull_iff.mpr (hold i))
  rw [Price.maskCost, Price.maskCost, baseline_formula, baseline_formula]
  linarith only [raw]
lemma compare_masks (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost V x s - p.maskCost V x t ≤ value G (mask s ⊔ mask t) - value G (mask t) := by
  let u (i : ι × κ) := s i.1 ∪ t i.2
  have hs : p.maskCost V x s ≤ p.maskCost V x u :=
    p.maskCost_group _ _ fun i => ⟨i.1, span_mono Finset.subset_union_left⟩
  have h := p.enlarge V x (s := t ∘ Prod.snd) (t := u)
    (fun _ => Finset.subset_union_right)
  rw [maskCost_comp _ _ _ _ _ Prod.snd_surjective, mask_comp _ _ Prod.snd_surjective,
    mask_union] at h
  exact (sub_le_sub_right hs _).trans h
lemma maskCost_le (s : ι → Finset Plane) (t : κ → Finset Plane)
    (h : mask s ≤ mask t) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self] using p.compare_masks V x s t
lemma eval_mask (s : ι → Finset Plane) :
    p.readCost V x (mask s) = p.maskCost V x s := by
  have least : IsLeast {r | ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (t : κ → Finset Plane),
      mask t = mask s ∧ p.maskCost V x t = r} (p.maskCost V x s) := by
    refine ⟨⟨_, inferInstance, inferInstance, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, _, _, t, h, rfl⟩
    exact p.maskCost_le _ _ _ _ h.ge
  exact least.csInf_eq
end ColdPrice
open ColdPrice
theorem finiteRead : FiniteRead where
  baseline_eq p G _ _ ι _ _ s := by
    cases nonempty_fintype ι
    rw [baseline_formula, mul_sub]
    simp [total, value, finsum_eq_sum_of_fintype, Finset.mul_sum]
  readCost_mask p := fun V x => fun s => p.eval_mask V x s
  readCost_nonneg p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask]
    exact p.maskCost_nonneg ..
  readCost_zero p := fun V x => by
    have h := p.eval_mask V x (fun _ : Unit => ∅)
    rw [p.maskCost_single, View.copies_empty, sup_bot_eq, sub_self, mask_const, span_empty] at h
    exact h
  readCost_sub_le p := fun V x f g => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
    rw [eval_mask, eval_mask, mul_sub]
    exact p.compare_masks V x s t
  convexOn_readCost p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    refine (p.convexOn_maskCost V x s).congr fun a ha => ?_
    rw [← mask_image_smul _ ha, eval_mask]
    rfl
  readCost_diag p G := fun s f => by
    obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
    rw [eval_mask, maskCost_copies, freshCost_eq_value, freshCost_eq_value,
      mask_sumElim, mask_const, inf_comm, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (value_modular G (mask t) (span s)).symm
  readCost_prod_fst p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_fst V W x s
  readCost_prod_snd p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_snd V W x s
  readCost_swap p := fun V x s y t => by
    simp only [eval_mask]
    exact p.maskCost_swap V x s y t
  le_cost_read p := fun V T x => fun s => p.le_cost_read_aux V T x s
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Specialization ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
variable {S K : Type} [Field K] {W : Finset S → ℝ}
theorem val_specialize (p : Price W (trivAV K))
    {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K)
    (M : Layout S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → L.Res (σ ∘ T) M (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.val M U ≤ p.val L T := by
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  obtain ⟨F, _, τ, hn, _⟩ := exists_big E
  let ι := τ.comp σ
  let t := Obj.base ι (Raw.of L T).obj
  let u := Obj.base ι (Raw.of M U).obj
  obtain ⟨q, hq⟩ := p.toRates.2.lift ι hn
  have hu : u ≠ 0 := (Obj.base_eq_zero ..).not.mpr (Raw.obj_ne.mpr hU)
  have hz' : (fun y => ((f y).map τ).eval 0) = ι ∘ U := by
    rw [← map_zero τ]
    funext y
    rw [Polynomial.eval_map_apply, hz]
    rfl
  have h : t ≠ 0 ∧ q u ≤ q t := by
    have step : {z : F | t.Res (Raw.of M (fun y => ((f y).map τ).eval z)).obj}.Infinite := by
      apply ((Set.finite_singleton 0).infinite_compl.image τ.injective.injOn).mono
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply]
      exact (hf z hz).hom τ
    have hpoly := SpectralPrice.polynomial_curve q t M (fun y => (f y).map τ) step
    rw [hz'] at hpoly
    exact hpoly hu
  have hT : T ≠ 0 := Raw.obj_ne.mp ((Obj.base_eq_zero ..).not.mp h.1)
  have h' := h.2
  unfold u t at h'
  rw [hq, hq, toRates_apply, toRates_apply,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h'
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    WithBot.coe_le_coe]
  exact h'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Bound ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K X Y : Type}
theorem View.res_kernel {Z : Type} [CommRing K] [Finite X] [Fintype Y] [Finite Z]
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → K}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).Res T (V.prod L.view) U := by
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ires_kernel (hk.hom i) h
theorem Price.cost_specialize [Field K] [Finite X] [Finite Y] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    (V : View S X) (T : X → K)
    (V' : View S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → V.Res (σ ∘ T) V' (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.cost V' U ≤ p.cost V T := by
  apply p.val_specialize σ _ _ _ _ (V'.expand f)
  · intro t ht
    change V.layout.Res _ _ (Polynomial.evalRingHom t ∘ V'.expand f)
    rw [← View.expand_hom, ← View.expand_hom]
    exact Layout.ires_top.mp (hf t ht)
  · suffices Polynomial.evalRingHom 0 ∘ V'.expand f = σ ∘ V'.expand U from congrFun this
    rw [← View.expand_hom, ← View.expand_hom]
    exact congrArg _ (funext hz)
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
open OAI.NumberTheory.Transcendence.Tensor
variable {S E X G I J K F : Type} [Zero S] [Field K] [Field F] [Infinite F]
variable [Finite E] [Finite G] [Fintype X] [Fintype I] [Fintype J]
variable {L : I → X → G} {M : J → X → G}
variable {n m : ℕ} {W : Finset S → ℝ}
theorem Kernel.step (k : Kernel F L M n m) (p : Price W (trivAV K)) (σ : K →+* F)
    (s : I → S) (r : J → S) (V : View S E) (T : E → K) (x : E → X)
    (hx : V.Has 0 x) (hold : (observe s L).comap x ≤ V) :
    n • p.cost (V ⊔ (observe r M).comap x) T + n • p.cost (observe s L).center 1 ≤
      n • p.cost V T + m • p.cost (observe s L ⊔ observe r M).center 1 := by
  classical
  simp only [← Price.cost_tpow, ← Price.cost_tmul]
  let out := (Layout.atom 0 (Fin n → X)).prod
    ((Layout.shared s (Fin n → G)).prod (Layout.shared r (Fin n → G)))
  let graph (z : (Fin n → E) × (Fin n → X)) :=
    (z.1, z.2, (fun i => L i ∘ z.2), (fun j => M j ∘ x ∘ z.1))
  have hgraph : ((V ⊔ (observe r M).comap x).pow n).prod ((observe s L).center.pow n) =
      ((V.pow n).prod out.view).comap graph := by
    apply View.ext; intro _ _ _
    constructor
    · rintro ⟨h, g⟩
      exact ⟨fun l => (h l).1, fun h0 => funext fun l => (g l).2 h0,
        fun i hi => funext fun l => (g l).1 i hi,
        fun j hj => funext fun l => (h l).2 j hj⟩
    · rintro ⟨h, h0, hL, hM⟩
      exact ⟨fun l => ⟨h l, fun j hj => congrFun (hM j hj) l⟩,
        fun l => ⟨fun i hi => congrFun (hL i hi) l, fun h => congrFun (h0 h) l⟩⟩
  rw [hgraph, Price.cost_comap]
  apply p.cost_specialize σ _ _ _ _ (fun ⟨e, u, a, b⟩ =>
    Polynomial.C (σ (tpow T n e)) * k.poly (x ∘ e) u a b)
  ·
    intro t ht
    apply View.res_kernel (k := fun ⟨e, y, u, a, b⟩ =>
      k.center t (x ∘ e) y u *
        ((∏ i, k.old t (L i ∘ x ∘ e) (L i ∘ y) (a i)) *
          (∏ j, k.added t (M j ∘ y) (b j))))
    · refine View.Pure.mul ?_ (View.Pure.mul (View.pure_prod ?_) (View.pure_prod ?_))
      · apply View.Has.pure (s := 0)
        rintro a b ⟨h, g, h0, _⟩
        exact congr (congrArg₂ (k.center t) (funext fun l => hx (h l))
          (funext fun l => (g l).2 rfl)) (h0 rfl)
      · intro i _
        apply View.Has.pure (s := s i)
        rintro a b ⟨h, g, _, hL, _⟩
        exact congr (congrArg₂ (k.old t) (funext fun l => hold (h l) i rfl)
          (funext fun l => (g l).1.1 i rfl)) (hL i rfl)
      · intro j _
        apply View.Has.pure (s := r j)
        rintro a b ⟨_, g, _, _, hM⟩
        exact congrArg₂ (k.added t) (funext fun l => (g l).1.2 j rfl) (hM j rfl)
    · intro e z
      rw [Polynomial.eval_mul, Polynomial.eval_C, k.eval _ _ _ _ ht, Finset.mul_sum]
      simp [tpow]
  ·
    let := Fintype.ofFinite E
    rintro ⟨e, u, a, b⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, k.at_zero]
    rw [View.push_apply, Finset.sum_eq_single (e, u)]
    · simp [graph, apply_ite σ, funext_iff, tpow]
    · intro z _ hz
      exact if_neg fun h => hz (congrArg (fun z => (z.1, z.2.1)) h)
    · simp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
private lemma amplifying {x y : WithBot ℝ} {u v : ℝ} (c : ℕ)
    (h : ∀ (n : ℕ), n ≠ 0 → n • y + n • (u : WithBot ℝ) ≤ n • x + (n + c) • (v : WithBot ℝ)) :
    y ≤ x + ↑(v - u) := by
  induction y
  · exact bot_le
  rename_i y
  induction x
  · simpa [← WithBot.coe_add] using h 1 one_ne_zero
  rename_i x
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (c • v)
  specialize h (n + 1) (by simp)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hn h
  linarith
variable {S K : Type} [Zero S] [Field K] {W : Finset S → ℝ}
theorem bound (p : Price W (trivAV K)) (q e : ℕ) [Fact q.Prime] [CharP K q] :
    Bound p (ZMod (q ^ e)) := by
  classical
  rintro E A _ _ V T x _ _ ⟨I, _, s, L, hL, rfl⟩ ⟨J, _, r, M, hM, rfl⟩ hx hold
  obtain ⟨c, hc⟩ := kernels (AlgebraicClosure K) L M hL hM
  apply amplifying c
  intro n hn
  obtain ⟨k⟩ := hc n hn
  rw [p.coe_center, p.coe_center]
  exact k.step p (algebraMap K _) s r V T x hx hold
theorem Bound.center {p : Price W (trivAV K)}
    {G E A : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E] [Fintype A]
    (hb : Bound p G) (V : View S E) (x : E → A → G) (U U' : View S (A → G))
    (hU : LinearView U) (hU' : LinearView U') (hold : U.comap x ≤ V.center) :
    p.center (V ⊔ U'.comap x) - p.center V ≤ p.center (U ⊔ U') - p.center U := by
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, p.coe_center, p.coe_center,
    View.center_sup_left]
  exact hb V.center 1 x U U' hU hU' (V.has_center_zero x) hold
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.ThirdRead ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Marginal
variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}
variable (ι κ ν) in
private abbrev Triple (x : E → (ZMod (q ^ e))) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)
private def fresh (x : E → (ZMod (q ^ e))) : Triple ι κ ν x → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)
private theorem share_combo {α : Type} [Fintype α] (w : α → (ZMod (q ^ e)))
    {x : E → (ZMod (q ^ e))} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]
private def combo [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] (w : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) → (ZMod (q ^ e))) : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }
private theorem combo_surjective [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] : Function.Surjective (combo : _ → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))) := by
  classical
  intro a
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  exact Shares.ext (Shares.ext (Shares.ext (by simp [combo]) (by funext _; simp [combo]))
    (by funext _; simp [combo])) (by funext _; simp [combo])
private def copies (s : ι → Finset Plane) (f : E → ι → (ZMod (q ^ e))) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)
private theorem LinearView.copies_combo {α : Type} [Fintype α] (s : ι → Finset Plane)
    (c : α → ι → (ZMod (q ^ e))) :
    LinearView (copies s (fun w : α → (ZMod (q ^ e)) => fun i => ∑ a, c a i * w a)) := by
  classical
  let := Fintype.ofFinite ι
  let f (w : α → (ZMod (q ^ e))) (i) := ∑ a, c a i * w a
  refine ⟨(i : ι) × ↥(insert 0 (s i)), inferInstance, fun j => j.2.val, fun j w => f w j.1, ?_, ?_⟩
  · intro j
    choose z hz using fun a => ZMod.intCast_surjective (c a j.1)
    exact ⟨z, fun _ => Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul, hz]⟩
  · change copies s f = _
    apply View.ext; intro t x y
    constructor
    · rintro ⟨h0, hs⟩ ⟨i, u, hu⟩ rfl
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact congrFun (h0 hu) i
      exact hs i hu
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        funext i
        exact h ⟨i, 0, Finset.mem_insert_self ..⟩ rfl
      · exact fun i ht => h ⟨i, t, Finset.mem_insert_of_mem ht⟩ rfl
private theorem LinearView.sup {S B α : Type} [AddCommGroup B] [Fintype α]
    {U V : View S (α → B)} (hU : LinearView U) (hV : LinearView V) :
    LinearView (U ⊔ V) := by
  obtain ⟨I, _, s, L, hL, rfl⟩ := hU
  obtain ⟨J, _, t, M, hM, rfl⟩ := hV
  refine ⟨I ⊕ J, inferInstance, Sum.elim s t, Sum.elim L M, ?_, ?_⟩
  · exact Sum.forall.mpr ⟨hL, hM⟩
  · apply View.ext; intro _ _ _
    simp [observe, Sum.forall]
variable {K : Type} [Field K]
variable [Fact q.Prime] [CharP K q]
variable [Finite E] [Nonempty E] [Nonempty ι] [Nonempty κ] [Nonempty ν]
theorem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.maskCost_marginal (p : PlanePrice (trivAV K))
    (V : View Plane E) (x : E → (ZMod (q ^ e)))
    (s : ι → Finset Plane) (t : κ → Finset Plane) (r : ν → Finset Plane) :
    p.maskCost ((V.read x s).read (fun z => x z.base) t) (fun z => x z.base.base) r ≤
      p.maskCost (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t)
        (fun z => z.base.base) r := by
  let := Fintype.ofFinite (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))
  let V₀ : View Plane (Triple ι κ ν x) :=
    ((V.read x s).read (fun z => x z.base) t).comap Shares.base
  let U : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
    (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t).comap Shares.base
  let U' : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) := copies r Shares.part
  have hu : LinearView (U.comap combo) := by
    simp only [U, View.read, View.comap_sup, View.comap_bot]
    rw [bot_sup_eq]
    exact (LinearView.copies_combo s (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.base.part)).sup
      (LinearView.copies_combo t (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.part))
  have hu' : LinearView (U'.comap combo) :=
    LinearView.copies_combo r (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.part)
  choose vars hv using fun z : Triple ι κ ν x => combo_surjective (fresh x z)
  have hv' : combo ∘ vars = fresh x := funext hv
  have hav : (U.comap combo).comap vars ≤ V₀.center := by
    rw [View.comap_comap, hv']
    intro i a b h
    exact ⟨⟨trivial, h.1.1.2⟩, h.1.2⟩
  have h := (bound p q e).center V₀ vars _ _ hu hu' hav
  rw [View.comap_comap, hv', ← View.comap_sup U U',
    p.center_comap _ _ combo_surjective, p.center_comap _ _ combo_surjective] at h
  dsimp only [V₀, U] at h
  rw [p.center_comap _ _ Shares.base_surjective,
    p.center_comap _ _ Shares.base_surjective] at h
  unfold Price.maskCost
  exact sub_le_sub_right h _
end Marginal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Profile
variable {K E ι κ G H J : Type} [Field K] [Finite ι] [Finite κ]
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
local instance _inst_finiteRead : FiniteRead := finiteRead
def interMask (s : ι → Finset Plane) (t : κ → Finset Plane) (ij : ι × κ) :
    Finset Plane :=
  (Cell.hull (s ij.1) ⊓ Cell.hull (t ij.2)).vertices
lemma interMask_attained [Nonempty ι] [Nonempty κ]
    (s : ι → Finset Plane) (t : κ → Finset Plane) (P : Plane) :
    ∃ Q R, P = Q + R ∧ mask s Q + mask t R ≤ mask (interMask s t) P := by
  obtain ⟨⟨i, j⟩, eq⟩ := exists_mask_eq (interMask s t) P
  rw [eq, interMask, span_vertices, Cell.profile_apply, Cell.support_inf]
  obtain ⟨Q, R, eq, h⟩ :=
    (Cell.finiteConv_support (Cell.hull (s i)) (Cell.hull (t j))).attain P
  exact ⟨Q, R, eq.symm, (add_le_add (mask_le s i Q) (mask_le t j R)).trans h.ge⟩
namespace View.Shared
variable {V : View Plane E} {x : E → G}
variable {s : ι → Finset Plane} {t : κ → Finset Plane}
lemma map (hx : V.Shared x s) (m : G →+ H) : V.Shared (m ∘ x) s := by
  obtain ⟨u, hu, hold⟩ := hx
  refine ⟨fun i e => m (u i e), fun e => ?_, fun i => (hold i).map m⟩
  cases nonempty_fintype ι
  simp [← hu, finsum_eq_sum_of_fintype, map_sum]
lemma add {y : E → G} (hx : V.Shared x s) (hy : V.Shared y s) :
    V.Shared (x + y) s := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun i e => u i e + v i e, fun e => ?_, fun i => (hu' i).map₂ (hv' i) (· + ·)⟩
  cases nonempty_fintype ι
  simp [← hu, ← hv, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
lemma biadd {y : E → H} (hx : V.Shared x s) (hy : V.Shared y t) (m : G →+ H →+ J) :
    V.Shared (fun e => m (x e) (y e)) (interMask s t) := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun ij e => m (u ij.1 e) (v ij.2 e), fun e => ?_, ?_⟩
  · cases nonempty_fintype ι
    cases nonempty_fintype κ
    dsimp only
    rw [← hu, ← hv, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, map_sum m,
      AddMonoidHom.finsetSum_apply]
    simp only [map_sum]
  · rintro ⟨i, j⟩ a ha
    have ha' := (Cell.hull (s i) ⊓ Cell.hull (t j)).vertices_subset ha
    obtain ⟨hi, hj⟩ := (Cell.mem_inf _ _).mp ha'
    exact (View.holdsOn_hull_iff.mpr (hu' i) a hi).map₂
      (View.holdsOn_hull_iff.mpr (hv' j) a hj)
      (fun x' y' => m x' y')
end View.Shared
namespace ColdPrice
variable [Finite G] [Finite H] [Finite J] [Nonempty ι] [Nonempty κ]
lemma valid_of_shared (p : ColdPrice K) {V : View Plane E} {x : E → G}
    {s : ι → Finset Plane} (hx : V.Shared x s) :
    p.Valid V x (mask s) := by
  intro _ _ _ W j hj
  rw [readCost_mask]
  exact p.maskCost_eq_zero (hx.pull hj)
lemma valid_transfer {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {y : E → H} {z : E → J}
    {s : ι → Finset Plane} {t : κ → Finset Plane} {f : Profile}
    (hx : p.Valid V x (mask s)) (hy : p.Valid V y (mask t))
    (h : ∀ {D : Type} (W : View Plane D) (j : D → E),
      W.Shared (x ∘ j) s → W.Shared (y ∘ j) t → p.Valid W (z ∘ j) f) :
    p.Valid V z f := by
  intro _ _ _ W j hj
  rw [← (hx.pull hj).readCost_after, ← ((hy.pull hj).read _ _).readCost_after]
  refine (h _ (j ∘ Shares.base ∘ Shares.base) ?_ ?_).eq_zero
  · exact (W.shared_read (x ∘ j) s).pull ((View.comap_le_read ..).trans le_sup_left)
  · exact View.shared_read ..
lemma valid_map {p : ColdPrice K} {V : View Plane E} {x : E → G} {f : Profile}
    (hx : p.Valid V x f) (m : G →+ H) :
    p.Valid V (m ∘ x) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hx fun _ _ sx _ => p.valid_of_shared (sx.map m)
lemma valid_add {p : ColdPrice K} {V : View Plane E} {x y : E → G} {f : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y f) :
    p.Valid V (x + y) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.add sy)
lemma valid_biadd {p : ColdPrice K} {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ J) :
    ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
      ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  refine ⟨_, ?_, interMask_attained s t⟩
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.biadd sy m)
open Read
lemma readCost_fresh (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (g : Profile) :
    p.readCost (View.read ⊥ (id : G → G) s) Shares.base g =
      value G (mask s ⊔ g) - value G (mask s) := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_mask, maskCost_fresh, freshCost_eq_value, freshCost_eq_value, mask_sumElim]
  linarith only [value_modular G (mask s) (mask t)]
lemma fresh_third (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.readCost ((View.read ⊥ (id : G → G) s).read Shares.base t)
      (Shares.base ∘ Shares.base) (mask s ⊔ mask t) = 0 := by
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  let W := View.read ⊥ (id : G → G) s
  have ht : p.Valid (W.read Shares.base u) (Shares.base ∘ Shares.base) (mask t) :=
    (p.valid_of_shared (W.shared_read Shares.base u)).mono (hu.symm ▸ le_sup_right)
  have eq := p.readCost_swap W Shares.base t Shares.base u
  rw [ht.eq_zero, hu, p.readCost_fresh, p.readCost_fresh, sup_left_idem] at eq
  exact add_left_cancel eq
lemma valid_sup {p : ColdPrice K} {q n : ℕ} [Fact q.Prime] [CharP K q]
    {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
    (hf : p.Valid V x f) (hg : p.Valid V x g) :
    p.Valid V x (f ⊔ g) := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  intro _ _ _ W j hj
  rw [← (hf.pull hj).readCost_after, ← ((hg.pull hj).read _ _).readCost_after]
  refine le_antisymm ?_ (p.readCost_nonneg ..)
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  rw [← p.fresh_third (ZMod (q ^ n)) s t, ← hu, p.readCost_mask, p.readCost_mask]
  exact p.maskCost_marginal W (x ∘ j) s t u
end ColdPrice
open ColdPrice
theorem readKnowledge : ReadKnowledge where
  toFiniteRead := finiteRead
  holds p := fun C h => by
    rw [← span_vertices, ← mask_const (ι := Unit)]
    exact p.valid_of_shared (.single () (fun _ ha => h _ (C.vertices_subset ha)))
  const p := fun V c f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    exact p.valid_of_shared (.single (Classical.arbitrary _) (fun _ _ => View.holds_const ..))
  of_read p := fun V x => fun s => p.valid_of_shared (V.shared_read x s)
  map hx m := valid_map hx m
  add hx hy := valid_add hx hy
  biadd hx hy m := valid_biadd hx hy m
  sup hf hg := valid_sup hf hg
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end


theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H1_R1.H1 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.readKnowledge
