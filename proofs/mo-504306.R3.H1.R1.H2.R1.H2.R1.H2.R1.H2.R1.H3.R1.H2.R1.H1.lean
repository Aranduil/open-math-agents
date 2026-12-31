import OMAReductions.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
section
section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Module
variable {K : Type} [Field K]
public def Upper {n : ℕ} {E : Type} [AddCommGroup E] [Module K E] (e : Basis (Fin n) K E)
    (b : Fin n → E) : Prop :=
  ∀ j k, j < k → e.repr (b j) k = 0
public structure Certificate {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (n : ι → ℕ) (t : MultilinearMap K E K) where
  basis (i : ι) : Basis (Fin (n i)) K (E i)
  w (i : ι) : Fin (n i) → ℕ
  m : ℕ
  m_pos : 0 < m
  w_mono (i : ι) : Monotone (w i)
  w_sum (i : ι) : ∑ j, w i j = m
  q : K
  q_ne : q ≠ 0
  mem (O : ValuationSubring K)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (c : K)
    (_ : ∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) :
    c^m * q * ∏ i, ∏ j, ((basis i).repr (b i j) j)^w i j ∈ O
  le (v : AbsoluteValue K ℝ) (_ : IsNonarchimedean v)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (d : ∀ i, Fin (n i) → ℝ)
    (c : ℝ)
    (_ : ∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) :
    v q * ∏ i, ∏ j, v ((basis i).repr (b i j) j)^w i j ≤
      c^m * ∏ i, ∏ j, (d i j)^w i j
public structure TensorPrinciple : Prop where
  exists_cert {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (n : ι → ℕ) (hdim : ∀ i, finrank K (E i) = n i)
    {t : MultilinearMap K E K} (ht : t ≠ 0) :
    Nonempty (Certificate n t)
  triangulate {K : Type} [Field K]
    {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O)
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.LinearAlgebra.GeneralLinear.Basic
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear
public abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
public abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R
namespace Gn
variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]
public abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f
public abbrev det : Gn n R →* Rˣ := GeneralLinearGroup.det
public abbrev scalar (n : ℕ) : Rˣ →* Gn n R := GeneralLinearGroup.scalar _
public def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits
lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl
lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]
public def w0 (n : ℕ) (R : Type) [CommRing R] : Gn n R :=
  perm R Fin.revPerm
@[simp] lemma inv_w0 : (w0 n R)⁻¹ = w0 n R := by
  rw [w0, ← map_inv]
  rfl
public def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl
@[simp] lemma det_diag (a : Fin n → Rˣ) : det (diag a) = ∏ i, a i := by
  apply Units.ext
  simp [det]
public def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }
@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
@[simp] lemma tinv_symm : tinv.symm = (tinv : Gn n R ≃* Gn n R) := rfl
@[simp] lemma tinv_tinv (g : Gn n R) : tinv (tinv g) = g := rfl
@[simp] theorem det_tinv (g : Gn n R) : det (tinv g) = (det g)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  exact Matrix.det_transpose _
@[simp] theorem det_scalar (x : Rˣ) : det (scalar n x) = x ^ n := by
  simp [scalar, det, GeneralLinearGroup.det_scalar]
@[simp] theorem tinv_scalar (x : Rˣ) : tinv (scalar n x) = scalar n x⁻¹ := by
  rw [map_inv]
  apply Units.ext
  rw [val_tinv, ← map_inv]
  exact diagonal_transpose _
variable (f : R →+* S)
theorem val_map (g : Gn n R) : (map f g).val = g.val.map f := rfl
theorem det_map (g : Gn n R) :
    det (map f g) = Units.map f.toMonoidHom (det g) := GeneralLinearGroup.map_det f g
theorem map_tinv (g : Gn n R) : map f (tinv g) = tinv (map f g) := rfl
theorem map_scalar (x : Rˣ) :
    map f (scalar n x) = scalar n (Units.map f.toMonoidHom x) := by
  ext i j
  simp [scalar, diagonal_apply, apply_ite f]
theorem map_diag (a : Fin n → Rˣ) :
    map f (diag a) = diag (fun i => Units.map f.toMonoidHom (a i)) := by
  ext i j
  simp [diagonal_apply, apply_ite f]
theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]
theorem map_w0 : map f (w0 n R) = w0 n S := map_perm _ _
end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

-- OAI.LinearAlgebra.GeneralLinear.Unitriangular
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear
public structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k
namespace Pattern
variable {m n : ℕ} (r : Pattern n)
lemma ext_lt {r s : Pattern n} (h : ∀ i j, r.lt i j ↔ s.lt i j) : r = s :=
  by
    have e : r.lt = s.lt := funext fun i => funext fun j => propext (h i j)
    cases r; cases s; cases e; rfl
lemma ne {i j} (h : r.lt i j) : i ≠ j := by rintro rfl; exact r.irrefl _ h
lemma asymm {i j} (h : r.lt i j) (h' : r.lt j i) : False :=
  r.irrefl _ (r.trans h h')
public def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans
@[simp] lemma ofLT_lt {ι : Type*} [Preorder ι] (f : Fin n → ι) (i j) :
    (ofLT f).lt i j ↔ f i < f j := .rfl
public def full (n : ℕ) : Pattern n := ofLT id
@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl
public def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h
@[simp] lemma op_lt (i j) : r.op.lt i j ↔ r.lt j i := .rfl
@[simp] lemma op_op : r.op.op = r := rfl
public def rank (i) := ({j | r.lt j i} : Set (Fin n)).ncard
lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩
lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf
open Classical in
public def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j
@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by simp [between]
lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ := by
  ext k; simp; exact fun x y => h (r.trans x y)
variable {R : Type} [CommRing R]
public def Fits (A : Mat n n R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Mat n n R) i j
lemma fits_one : r.Fits (1 : Mat n n R) := fun _ _ _ => rfl
namespace Fits
variable {r} {A B : Mat n n R}
lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]
lemma transpose (ha : r.Fits A) : r.op.Fits Aᵀ := by
  intro i j e; rw [transpose_apply, ha e]; simp [one_apply, eq_comm]
lemma ext_mat (ha : r.Fits A) (hb : r.Fits B) (h : ∀ i j, r.lt i j → A i j = B i j) :
    A = B := by
  ext i j
  by_cases l : r.lt i j
  · exact h i j l
  · rw [ha l, hb l]
private lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Mat n n R) k j) :
    (A * B) i j =
    A i j + B i j - (1 : Mat n n R) i j + ∑ k ∈ r.between i j, A i k * B k j := by
  have : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [this, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]
lemma mul_apply_of_lt (ha : r.Fits A) (hb : r.Fits B) {i j} (h : r.lt i j) :
    (A * B) i j = A i j + B i j + ∑ k ∈ r.between i j, A i k * B k j := by
  rw [ha.prod_aux i j (fun _ _ l => hb l), one_apply_ne (r.ne h), sub_zero]
lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]; simp
lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm
lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [this, det_one]
end Fits
public def grp (R : Type) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)
lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl
lemma fits (g : r.grp R) : r.Fits g.val.val := g.prop
end Pattern
section Conjugation
variable {m n : ℕ} {R : Type} [CommRing R]
namespace Gn
variable (w : Equiv.Perm (Fin n))
lemma perm_mul (A : Mat n m R) (i j) :
    ((perm R w).val * A) i j = A (w.symm i) j := by
  simp [Matrix.mul_apply, perm_apply, ← Equiv.symm_apply_eq]
lemma mul_perm (A : Mat m n R) (i j) :
    (A * (perm R w).val) i j = A i (w j) := by
  simp [Matrix.mul_apply, perm_apply]
lemma perm_inv_mul_mul (g : Gn n R) (i j) :
    ((perm R w)⁻¹ * g * perm R w) i j = g (w i) (w j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl
lemma perm_mul_mul_inv (g : Gn n R) (i j) :
    (perm R w * g * (perm R w)⁻¹) i j = g (w.symm i) (w.symm j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl
lemma diag_conj (a : Fin n → Rˣ) (g : Gn n R) (i j) :
    (diag a * g * (diag a)⁻¹) i j = (a i / a j).val * g i j := by
  rw [← map_inv, Units.val_mul, Units.val_mul, val_diag, val_diag, mul_diagonal, diagonal_mul]
  rw [div_eq_mul_inv, Units.val_mul, Pi.inv_apply, mul_right_comm]
end Gn
end Conjugation
namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]
public abbrev N (n : ℕ) (R : Type) [CommRing R] := (Pattern.full n).grp R
lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]
@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) :
    tinv (perm R w) = perm R w := by
  apply Units.ext; ext
  rw [val_tinv, ← map_inv, transpose_apply, perm_apply, perm_apply]
  simp [Equiv.eq_symm_apply, eq_comm]
@[simp] lemma tinv_w0 : tinv (w0 n R) = w0 n R := tinv_perm _
end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

-- OAI.LinearAlgebra.GeneralLinear.Bruhat
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear.Elimination
variable {F : Type} [Field F] {m n : ℕ}
public def op (i : Fin m) (z : Fin m → F) : Mat m m F :=
  of fun r c => if c = i ∧ r ≠ i then z r else 0
lemma op_apply (i : Fin m) (z : Fin m → F) (r c : Fin m) :
    op i z r c = if c = i ∧ r ≠ i then z r else 0 := rfl
lemma op_mul (i : Fin m) (z : Fin m → F) (A : Mat m n F) (r c) :
    (op i z * A) r c = if r = i then 0 else z r * A i c := by
  by_cases h : r = i <;> simp [Matrix.mul_apply, op_apply, h]
lemma op_sq (i : Fin m) (z : Fin m → F) : op i z * op i z = 0 := by
  ext; simp [op_mul, op_apply]
public def left (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn m F :=
  let x := op i (fun r => A r j / A i j)
  ⟨1 - x, 1 + x, by simp [mul_add, sub_mul, x, op_sq], by simp [mul_sub, add_mul, x, op_sq]⟩
public def right (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn n F :=
  Gn.tinv ((left Aᵀ j i)⁻¹)
lemma val_left (A : Mat m n F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl
lemma val_left_inv (A : Mat m n F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl
lemma val_right (A : Mat m n F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]
public def clearPivot (A : Mat m n F) (i : Fin m) (j : Fin n) : Mat m n F :=
  (left A i j).val * A * (right A i j).val
lemma mul_transpose_op (A : Mat m n F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul, transpose_apply]
lemma clearPivot_apply {A : Mat m n F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h]
  field_simp
public structure Isolated (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  row : ∀ ⦃c⦄, c ≠ j → A i c = 0
  col : ∀ ⦃r⦄, r ≠ i → A r j = 0
public structure Bad (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  not_iso : ¬ Isolated A i j
variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}
lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩
lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩
lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩
lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl; exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl; exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']
public def Reduced (A : Mat m n F) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → Isolated A i j
public def Pivotable (H : Subgroup (Gn m F)) (K : Subgroup (Gn n F)) : Prop :=
  ∀ A : Mat m n F, (∃ i j, Bad A i j) →
    ∃ i j, Bad A i j ∧ left A i j ∈ H ∧ right A i j ∈ K
lemma Pivotable.exists_reduced {H : Subgroup (Gn m F)} {K : Subgroup (Gn n F)}
    (h : Pivotable H K) (A : Mat m n F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Mat m n F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))
lemma exists_perm_term (g : Gn n F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]
lemma Reduced.monomial {g : Gn n F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e
lemma Pivotable.decomp {H K : Subgroup (Gn n F)} (h : Pivotable H K) (g : Gn n F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x*g*y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by rw [mul_assoc _ (Gn.diag a), ← he]; simp [mul_assoc]⟩
lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp
lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp
lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩
lemma pivotable_N {K : Subgroup (Gn n F)} {α : Type} [LinearOrder α]
    (f : Mat m n F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    rcases Prod.Lex.le_iff.mp (hL r hn) with h|⟨h, -⟩
    · exact hr.not_gt h
    · exact hr.ne' h
  · intro c hc
    simpa [Prod.Lex.le_iff] using hR c hc
lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)
end OAI.LinearAlgebra.GeneralLinear.Elimination
namespace OAI.LinearAlgebra.GeneralLinear.Gn
variable {F : Type} [Field F] {n : ℕ}
theorem bruhat (g : Gn n F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g
lemma perm_weight_eq {ι α : Type} [Finite ι] [PartialOrder α] (w : Equiv.Perm ι)
    (f : ι → α) (h : ∀ i, f (w i) ≤ f i) (i : ι) : f (w i) = f i := by
  apply (h i).antisymm
  have e := w.perm_symm_on_of_perm_on_finite (p := fun j => f j ≤ f (w i))
    (fun j hj => (h j).trans hj) (x := w i) le_rfl
  simpa using e
theorem bruhat_unique {x y : Gn n F} (hx : x ∈ N n F) (hy : y ∈ N n F)
    {a b : Fin n → Fˣ} {w v : Equiv.Perm (Fin n)}
    (h : x * (diag a * perm F w) = diag b * perm F v * y) :
    w = v ∧ a = b := by
  have e (i : Fin n) :
      (a i).val = (b i).val * y (v.symm i) (w.symm i) := by
    rw [← mul_assoc, mul_assoc (diag b)] at h
    have h' := congrArg (fun g : Gn n F => g i (w.symm i)) h
    simpa only [Units.val_mul, mul_perm, val_diag, Equiv.apply_symm_apply, mul_diagonal,
      mem_N x |>.mp hx le_rfl, Matrix.one_apply_eq, one_mul, diagonal_mul, perm_mul] using h'
  have hl (i) : v.symm i ≤ w.symm i := by
    by_contra! hn
    have hi := e i
    rw [(mem_N y).mp hy hn.le, Matrix.one_apply_ne hn.ne', mul_zero] at hi
    exact Units.ne_zero _ hi
  have hw : w = v := by
    apply Equiv.ext
    intro j
    exact v.symm_apply_eq.mp <| perm_weight_eq (w.trans v.symm) id
      (fun k => (hl (w k)).trans_eq (w.symm_apply_apply k)) j
  subst v
  refine ⟨rfl, funext fun i => Units.ext ?_⟩
  rw [e, (mem_N y).mp hy le_rfl, Matrix.one_apply_eq, mul_one]
theorem perm_double_unique {ι κ : Type} [PartialOrder ι] [PartialOrder κ]
    (r : Fin n → ι) (s : Fin n → κ) {x y : Gn n F}
    (hx : ∀ i j, x i j ≠ 0 → r i ≤ r j) (hy : ∀ i j, y i j ≠ 0 → s i ≤ s j)
    {w v : Equiv.Perm (Fin n)} (h : x * perm F w = perm F v * y) :
    ∃ a b : Equiv.Perm (Fin n), a * w = v * b ∧
      (∀ i, r (a i) = r i) ∧ (∀ i, s (b i) = s i) := by
  obtain ⟨a, ha⟩ := Elimination.exists_perm_term x
  refine ⟨a, v⁻¹ * (a*w), by rw [mul_inv_cancel_left],
    perm_weight_eq _ _ (fun i => hx _ _ (ha i)), perm_weight_eq _ _ ?_⟩
  intro j
  apply hy
  have e := congrArg (fun g : Gn n F => g (a (w j)) j) h
  simp only [Units.val_mul, mul_perm, perm_mul] at e
  exact e ▸ ha (w j)
end OAI.LinearAlgebra.GeneralLinear.Gn
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Matrices
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix Module OAI.LinearAlgebra.GeneralLinear
variable {n : ℕ}
variable {α : Type} [LinearOrder α]
public def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h
public def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)
section
variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}
lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl
lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩
lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)
lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h
lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩
lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')
end
lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩
variable {K : Type} [Field K]
public def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range
lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g
lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩
lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩
open Elimination
private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩
private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))
lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩
private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _
private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))
lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩
section
variable {E : Type} [AddCommGroup E] [Module K E]
public def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩
lemma changeMatrix_apply (e b : Basis (Fin n) K E) (i j) :
    changeMatrix e b i j = e.repr (b j) i := rfl
lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)
lemma changeMatrix_inv (a b : Basis (Fin n) K E) :
    (changeMatrix a b)⁻¹ = changeMatrix b a := rfl
lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl
lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩
end
lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]
section
variable {R S : Type} [CommRing R] [CommRing S]
public def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val
lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl
public def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k
lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]
lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm
lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]
lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]
lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))
lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TensorPower
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.TPower
open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)
variable {R S d β ι κ μ : Type*}
public def tmat (d : Type*) [Fintype d] [CommMonoid R] (A : Matrix ι κ R) :
    Matrix (d → ι) (d → κ) R := piKronecker fun _ => A
public def tspace (d : Type*) [Fintype d] [CommSemiring R] (V : Submodule R (ι → R)) :
    Submodule R ((d → ι) → R) := Submodule.span R
      {x | ∃ v : d → ι → R, (∀ k, v k ∈ V) ∧ piKVec v = x}
public def slot [Fintype d] [DecidableEq d] [DecidableEq ι] [CommSemiring R]
    (k : d) : Matrix ι ι R →ₗ[R] Matrix (d → ι) (d → ι) R :=
  (piKroneckerMulti (μ := fun _ => ι) (ν := fun _ => ι) (R := R)).toLinearMap (fun _ => 1) k
public def tLie (d : Type*) [Fintype d] [DecidableEq d] [DecidableEq ι] [CommSemiring R] :
    Matrix ι ι R →ₗ[R] Matrix (d → ι) (d → ι) R := ∑ k, slot k
section
variable (d) [Fintype d] [CommMonoid R]
theorem tmat_apply (A : Matrix ι κ R) (i : d → ι) (j : d → κ) :
    tmat d A i j = ∏ k, A (i k) (j k) := rfl
theorem tmat_transpose (A : Matrix ι κ R) :
    tmat d (Aᵀ) = (tmat d A)ᵀ := rfl
theorem tmat_smul (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A :=
  piKronecker_smul_const a (fun _ => A)
theorem tmat_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix ι κ R) (f : F) :
    tmat d (A.map f) = (tmat d A).map f :=
  piKronecker_map (fun _ => A) f
end
variable [Fintype d]
section
variable [CommSemiring R]
@[simp] theorem tmat_one [DecidableEq ι] : tmat d (1 : Matrix ι ι R) = 1 :=
  piKronecker_one
theorem tmat_diagonal [DecidableEq ι] (x : ι → R) :
    tmat d (diagonal x) = diagonal (piKVec (fun _ => x)) :=
  piKronecker_diagonal _
variable [DecidableEq d]
theorem tmat_mul [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    tmat d (A * B) = tmat d A * tmat d B :=
  piKronecker_mul (fun _ => A) (fun _ => B)
theorem tmat_mulVec_piKVec [Fintype κ] (A : Matrix ι κ R) (v : d → κ → R) :
    tmat d A *ᵥ piKVec v = piKVec (fun k => A *ᵥ v k) :=
  piKronecker_mulVec (fun _ => A) v
variable [Fintype ι] [DecidableEq ι]
theorem isUnit_tmat {A : Matrix ι ι R} (h : IsUnit A) : IsUnit (tmat d A) :=
  isUnit_piKronecker (fun _ => h)
end
theorem tmat_inv [CommRing R] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (h : IsUnit A) :
    tmat d (A⁻¹) = (tmat d A)⁻¹ :=
  piKronecker_inv (fun _ => h)
section
variable [CommSemiring R] [DecidableEq d] [DecidableEq ι]
theorem tLie_apply (A : Matrix ι ι R) :
    tLie d A = ∑ k : d, slot k A := LinearMap.sum_apply _ _ _
theorem slot_apply (k : d) (A : Matrix ι ι R) :
    slot k A = piKronecker (update (fun _ => 1) k A) := rfl
theorem slot_apply' (k : d) (A : Matrix ι ι R) (i j : d → ι) :
    slot k A i j = A (i k) (j k) *
      ∏ t ∈ Finset.univ.erase k, (1 : Matrix ι ι R) (i t) (j t) := by
  rw [slot_apply, piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), update_self]
  congr 1
  exact Finset.prod_congr rfl (fun t ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
theorem tLie_transpose (A : Matrix ι ι R) :
    tLie d (Aᵀ) = (tLie d A)ᵀ := by
  ext i j
  simp [tLie_apply, Matrix.sum_apply, slot_apply', Matrix.one_apply, eq_comm]
theorem tLie_map [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (A : Matrix ι ι R) (f : F) :
    tLie d (A.map f) = (tLie d A).map f := by
  ext
  simp [tLie_apply, Matrix.sum_apply, slot_apply', Matrix.one_apply, apply_ite f]
theorem slot_one (k : d) : slot k (1 : Matrix ι ι R) = 1 := by
  rw [slot_apply, update_eq_self, piKronecker_one]
variable [Fintype ι]
theorem slot_mulVec_piKVec (k : d) (A : Matrix ι ι R) (v : d → ι → R) :
    slot k A *ᵥ piKVec v = piKVec (update v k (A *ᵥ v k)) := by
  rw [slot_apply, piKronecker_mulVec]
  congr 1
  funext t
  by_cases h : t = k <;> simp [h]
theorem tLie_mulVec_piKVec (A : Matrix ι ι R) (v : d → ι → R) :
    tLie d A *ᵥ piKVec v = ∑ k, piKVec (update v k (A *ᵥ v k)) := by
  simp_rw [tLie_apply, sum_mulVec, slot_mulVec_piKVec]
theorem slot_mul (k : d) (A B : Matrix ι ι R) :
    slot k (A * B) = slot k A * slot k B := by
  simp only [slot_apply, ← piKronecker_mul]
  congr 1
  funext t
  by_cases h : t = k <;> simp [h]
theorem slot_comm {k l : d} (h : k ≠ l) (A B : Matrix ι ι R) :
    Commute (slot k A) (slot l B) := by
  simp only [Commute, SemiconjBy, slot_apply, ← piKronecker_mul]
  congr 1
  funext t
  rcases eq_or_ne t k with rfl | h'
  · simp [h]
  · simp [h']
theorem tmat_mul_tLie [Fintype κ] [DecidableEq κ]
    {g : Matrix κ ι R} {A : Matrix ι ι R} {B : Matrix κ κ R}
    (h : g * A = B * g) :
    tmat d g * tLie d A = tLie d B * tmat d g := by
  rw [tLie_apply, tLie_apply, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [slot_apply, slot_apply, tmat, ← piKronecker_mul, ← piKronecker_mul]
  congr 1
  funext t
  by_cases ht : t = k <;> simp [ht, h]
end
theorem tLie_comm [CommRing R] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) :
    tLie d (A * B - B * A) = tLie d A * tLie d B - tLie d B * tLie d A := by
  rw [tLie_apply, tLie_apply A, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [tLie_apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k, map_sub, slot_mul, slot_mul]
  · exact fun l _ h => sub_eq_zero.mpr (slot_comm h.symm A B)
  · simp
section
variable [CommSemiring R] {V : Submodule R (ι → R)}
theorem piKVec_mem {v : d → ι → R} (hv : ∀ k, v k ∈ V) :
    piKVec v ∈ tspace d V := Submodule.subset_span ⟨v, hv, rfl⟩
theorem tspace_le {W : Submodule R ((d → ι) → R)}
    (h : ∀ v : d → ι → R, (∀ k, v k ∈ V) → piKVec v ∈ W) :
    tspace d V ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)
theorem tspace_mono {V' : Submodule R (ι → R)} (h : V ≤ V') :
    tspace d V ≤ tspace d V' := tspace_le (fun _ hv => piKVec_mem (fun k => h (hv k)))
@[simp] theorem tspace_top [Finite ι] : tspace d (⊤ : Submodule R (ι → R)) = ⊤ := by
  apply top_unique
  nth_rw 1 [← span_piKVec]
  exact Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; exact piKVec_mem (fun _ => trivial))
theorem tspace_induction {motive : ∀ x, x ∈ tspace d V → Prop}
    (pure : ∀ v : d → ι → R, ∀ hv : ∀ k, v k ∈ V, motive (piKVec v) (piKVec_mem hv))
    (zero : motive 0 (tspace d V).zero_mem)
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) ((tspace d V).add_mem hx hy))
    (smul : ∀ (a : R) x hx, motive x hx → motive (a • x) ((tspace d V).smul_mem a hx))
    {x} (hx : x ∈ tspace d V) : motive x hx :=
  Submodule.span_induction (p := motive) (by rintro _ ⟨v,hv,rfl⟩; exact pure v hv)
    zero add smul hx
theorem tspace_map_coeff [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    {f : F} {W : Submodule S (ι → S)} (h : ∀ v ∈ V, f ∘ v ∈ W)
    {x} (hx : x ∈ tspace d V) :
    f ∘ x ∈ tspace d W := by
  induction hx using tspace_induction with
  | pure v hv => rw [← piKVec_map]; exact piKVec_mem (fun k => h _ (hv k))
  | zero => convert (tspace d W).zero_mem; ext; exact map_zero f
  | add _ _ _ _ i j => convert (tspace d W).add_mem i j; ext; exact map_add f _ _
  | smul a _ _ i => convert (tspace d W).smul_mem (f a) i; ext; exact map_mul f _ _
theorem tspace_span_le {s : Set (ι → R)} {W : Submodule R ((d → ι) → R)}
    (h : ∀ v : d → ι → R, (∀ k, v k ∈ s) → piKVec v ∈ W) :
    tspace d (Submodule.span R s) ≤ W := by
  classical
  refine tspace_le (fun v hv => ?_)
  suffices ∀ t : Finset d, ∀ v : d → ι → R,
      (∀ k, v k ∈ Submodule.span R s) → (∀ k ∉ t, v k ∈ s) → piKVec v ∈ W from
    this .univ v hv (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun v _ h' => h v (fun k => h' k (by simp))
  | @insert k t _ ih =>
    intro v hv h'
    suffices Submodule.span R s ≤ W.comap (piKVecMulti.toLinearMap v k) by
      have := (Submodule.mem_comap.mp (this (hv k)))
      change piKVec (update v k (v k)) ∈ W at this
      simpa using this
    refine Submodule.span_le.mpr (fun y hy => ih (update v k y) ?_ ?_)
    · intro j; rcases eq_or_ne j k with rfl | h
      · simpa using (Submodule.subset_span (R := R) hy)
      · simpa [h] using hv j
    · intro j hj; rcases eq_or_ne j k with rfl | h
      · simpa using hy
      · simpa [h] using h' j (by simp [h,hj])
variable [DecidableEq d]
public def slice (k : d) (i : d → ι) :
    ((d → ι) → R) →ₗ[R] (ι → R) :=
  LinearMap.funLeft R R (update i k)
omit [Fintype d] in
theorem slice_apply (k : d) (i : d → ι) (x : (d → ι) → R) (j : ι) :
    slice k i x j = x (update i k j) := rfl
theorem slice_mem (k : d) (i : d → ι) {x} (hx : x ∈ tspace d V) :
    slice k i x ∈ V := by
  suffices tspace d V ≤ V.comap (slice k i) from this hx
  refine tspace_le (fun v hv => Submodule.mem_comap.mpr ?_)
  convert V.smul_mem (∏ t ∈ Finset.univ.erase k, v t (i t)) (hv k) using 1
  ext j
  simp only [slice_apply, piKVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self]
  congr 1
  exact Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
variable [Fintype ι]
theorem tmat_mem {W : Submodule R (κ → R)} {A : Matrix κ ι R}
    (h : ∀ v ∈ V, A *ᵥ v ∈ W) {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x ∈ tspace d W := by
  suffices tspace d V ≤ (tspace d W).comap (tmat d A).mulVecLin from this hx
  apply tspace_le
  intro v hv
  rw [Submodule.mem_comap, mulVecLin_apply, tmat_mulVec_piKVec]
  exact piKVec_mem (fun k => h _ (hv k))
theorem tspace_map (A : Matrix κ ι R) :
    tspace d (V.map A.mulVecLin) = (tspace d V).map (tmat d A).mulVecLin := by
  apply le_antisymm
  · refine tspace_le (fun v hv => ?_)
    choose w hw ew using hv
    exact ⟨piKVec w, piKVec_mem hw, by
      rw [mulVecLin_apply, tmat_mulVec_piKVec, show (fun k => A *ᵥ w k) = v from funext ew]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact tmat_mem (A := A) (W := V.map A.mulVecLin) (fun v hv => ⟨v,hv,rfl⟩) hx
theorem tmat_congr {A B : Matrix κ ι R} (h : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x = tmat d B *ᵥ x := by
  induction hx using tspace_induction with
  | pure v hv =>
    rw [tmat_mulVec_piKVec, tmat_mulVec_piKVec]
    exact congrArg _ (funext fun k => h _ (hv k))
  | zero => simp
  | add _ _ _ _ i j => simp [mulVec_add, i,j]
  | smul _ _ _ i => simp [mulVec_smul, i]
theorem tmat_fixed {A : Matrix ι ι R} (h : ∀ v ∈ V, A *ᵥ v = v)
    {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x = x := by
  classical
  rw [tmat_congr (B := 1) (fun v hv => by rw [h v hv, one_mulVec]) hx,
    tmat_one, one_mulVec]
variable [DecidableEq ι]
theorem tLie_mem {A : Matrix ι ι R}
    (h : ∀ v ∈ V, A *ᵥ v ∈ V) {x} (hx : x ∈ tspace d V) :
    tLie d A *ᵥ x ∈ tspace d V := by
  suffices tspace d V ≤ (tspace d V).comap (tLie d A).mulVecLin from this hx
  apply tspace_le
  intro v hv
  rw [Submodule.mem_comap, mulVecLin_apply, tLie_mulVec_piKVec]
  refine Submodule.sum_mem _ (fun k _ => piKVec_mem (fun t => ?_))
  rcases eq_or_ne t k with rfl | ht
  · simpa using h _ (hv t)
  · simpa [ht] using hv t
theorem tLie_congr {A B : Matrix ι ι R} (h : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    {x} (hx : x ∈ tspace d V) :
    tLie d A *ᵥ x = tLie d B *ᵥ x := by
  induction hx using tspace_induction with
  | pure v hv =>
    rw [tLie_mulVec_piKVec, tLie_mulVec_piKVec]
    exact Finset.sum_congr rfl (fun k _ => by rw [h _ (hv k)])
  | zero => simp
  | add _ _ _ _ i j => simp [mulVec_add, i,j]
  | smul _ _ _ i => simp [mulVec_smul, i]
end
section
variable [CommSemiring R]
public def flatten :
    ((β → d → ι) → R) ≃ₗ[R] ((β × d → ι) → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.curry ..)
omit [Fintype d] in
theorem flatten_apply (x : (β → d → ι) → R) (i : β × d → ι) :
    flatten x i = x (curry i) := rfl
variable [Fintype β]
theorem flatten_piKVec (v : β → d → ι → R) :
    flatten (piKVec (fun b => piKVec (v b))) = piKVec (uncurry v) := by
  ext i
  simp only [flatten_apply, piKVec_apply, Fintype.prod_prod_type, curry_apply, uncurry_apply_pair]
theorem flatten_mem {V : Submodule R (ι → R)} {x}
    (hx : x ∈ tspace β (tspace d V)) :
    flatten x ∈ tspace (β × d) V := by
  suffices tspace β (tspace d V) ≤ (tspace (β × d) V).comap flatten.toLinearMap from this hx
  apply tspace_span_le
  intro v hv
  choose w hw ew using hv
  obtain rfl := funext ew
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, flatten_piKVec]
  exact piKVec_mem fun ⟨b,k⟩ => hw b k
variable [DecidableEq d] [DecidableEq β]
private theorem mulVec_flatten [Fintype ι] {A : Matrix (β × d → κ) (β × d → ι) R}
    {B : Matrix (β → d → κ) (β → d → ι) R}
    (h : ∀ i j, A i j = B (curry i) (curry j)) (x : (β → d → ι) → R) :
    A *ᵥ flatten x = flatten (B *ᵥ x) := by
  ext i
  simp only [flatten_apply, mulVec, dotProduct, h]
  exact Fintype.sum_equiv (Equiv.curry ..) _ _ (fun _ => rfl)
theorem tmat_mulVec_flatten [Fintype ι] (A : Matrix κ ι R) (x : (β → d → ι) → R) :
    tmat (β × d) A *ᵥ flatten x = flatten (tmat β (tmat d A) *ᵥ x) :=
  mulVec_flatten (fun _ _ => Fintype.prod_prod_type _) x
variable [DecidableEq ι]
theorem slot_prod_apply (A : Matrix ι ι R) (b : β) (k : d) (i j : β × d → ι) :
    slot (b,k) A i j = slot b (slot k A) (curry i) (curry j) := by
  rw [slot_apply, piKronecker_apply, Fintype.prod_prod_type, slot_apply (k := b), piKronecker_apply]
  apply Finset.prod_congr rfl
  intro a _
  rcases eq_or_ne a b with rfl | h
  · rw [update_self, slot_apply, piKronecker_apply]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rcases eq_or_ne t k with rfl | ht
    · simp
    · simp [ht]
  · rw [update_of_ne h, ← tmat_one, tmat_apply]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [update_of_ne (show (a,t) ≠ (b,k) by simp [h])]
    rfl
theorem tLie_mulVec_flatten [Fintype ι] (A : Matrix ι ι R) (x : (β → d → ι) → R) :
    tLie (β × d) A *ᵥ flatten x = flatten (tLie β (tLie d A) *ᵥ x) := by
  refine mulVec_flatten (fun i j => ?_) x
  rw [tLie_apply (d := β)]
  simp only [tLie_apply, Fintype.sum_prod_type, map_sum, Matrix.sum_apply, slot_prod_apply]
end
end OAI.NumberTheory.Transcendence.TPower
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCoordinates
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox
variable {ι : Type}
public abbrev Tup (n : ι → ℕ) := ∀ i, Fin (n i)
public abbrev Cell (n : ι → ℕ) := Σ i, Fin (n i)
public abbrev Matrices (n : ι → ℕ) (R : Type) := ∀ i, Mat (n i) (n i) R
public abbrev GLs (n : ι → ℕ) (R : Type) [CommRing R] := ∀ i, Gn (n i) R
public abbrev Perms (n : ι → ℕ) := ∀ i, Equiv.Perm (Fin (n i))
public abbrev Weight (n : ι → ℕ) := Cell n → ℚ
variable {n : ι → ℕ}
public def permCell (p : Perms n) : Equiv.Perm (Cell n) := Equiv.sigmaCongrRight p
public def permTup (p : Perms n) : Equiv.Perm (Tup n) := Equiv.piCongrRight p
public def slot {A : Type} (w : Cell n → A) (i : ι) (j : Fin (n i)) : A := w ⟨i, j⟩
public def Increasing {α : Type} [Preorder α] (w : Cell n → α) : Prop :=
  ∀ i, Monotone (slot w i)
variable {R S : Type} [CommRing R] [CommRing S]
public def mats : GLs n R →* Matrices n R :=
  MonoidHom.piMap fun _ => Units.coeHom _
lemma mats_apply (g : GLs n R) (i : ι) : mats g i = (g i).val := rfl
public def permG (R : Type) [CommRing R] : Perms n →* GLs n R :=
  MonoidHom.piMap fun _ => Gn.perm R
lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl
public def mapG (f : R →+* S) : GLs n R →* GLs n S :=
  MonoidHom.piMap fun _ => Gn.map f
lemma mapG_apply (f : R →+* S) (g : GLs n R) (i : ι) :
    mapG f g i = Gn.map f (g i) := rfl
public def diagG (u : Cell n → Rˣ) : GLs n R :=
  fun i => Gn.diag (slot u i)
public def trG (g : GLs n R) : GLs n R :=
  fun i => Gn.tinv ((g i)⁻¹)
lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl
public def subgroups (H : ∀ i, Subgroup (Gn (n i) R)) : Subgroup (GLs n R) :=
  (Subgroup.pi Set.univ H).copy {g | ∀ i, g i ∈ H i} (by ext; simp [Subgroup.mem_pi])
section
variable {α : Type} [LinearOrder α]
public def Par (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => par R (slot w i)
public def Levi (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => levi R (slot w i)
variable {w : Cell n → α} {g : GLs n R}
lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1
lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _
lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm
lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f
lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f
lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)
end
variable [Fintype ι]
public def wt {A : Type} [AddCommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∑ i, w ⟨i, j i⟩
lemma wt_perm {A : Type} [AddCommMonoid A] (w : Cell n → A) (p : Perms n) (j : Tup n) :
    wt (w ∘ permCell p) j = wt w (permTup p j) := rfl
public def wtProd {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∏ i, w ⟨i, j i⟩
omit [Fintype ι] in
public def count (j : Tup n) (a : Cell n) : ℕ := if a.snd = j a.fst then 1 else 0
omit [Fintype ι] in
public def mark (j : Tup n) : Weight n := fun a => (count j a : ℚ)
lemma wtProd_count {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) :
    wtProd w j = ∏ a, w a ^ count j a := by
  simp [wtProd, Fintype.prod_sigma, count, pow_ite]
lemma dotProduct_mark (w : Weight n) (j : Tup n) :
    w ⬝ᵥ mark j = wt w j := by
  simp [dotProduct, wt, Fintype.sum_sigma, mark, count]
public def character (w : Cell n → ℕ) (g : GLs n R) : R :=
  ∏ i, charOne (slot w i) (g i).val
section
variable {w : Cell n → ℕ} {g : GLs n R}
lemma character_mul (hg : g ∈ Levi R w) (h : GLs n R) :
    character w (g * h) = character w g * character w h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => charOne_mul (hg i) _
lemma character_one (w : Cell n → ℕ) : character w (1 : GLs n R) = 1 := by
  simp [character, charOne_one]
lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩
lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl
lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]
lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl
end
public def kron (g : GLs n R) : Matrix (Tup n) (Tup n) R := piKronecker (mats g)
lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl
lemma kron_trG (g : GLs n R) : kron (trG g) = (kron g)ᵀ := rfl
lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f
lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))
lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i
lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))
lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one
section
variable [DecidableEq ι]
lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)
public def act (x : Tup n → R) (g : GLs n R) : Tup n → R :=
  x ᵥ* kron g
lemma act_apply (x : Tup n → R) (g : GLs n R) (k : Tup n) :
    act x g k = ∑ j, x j * kron g j k := rfl
lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]
lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]
lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]
lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]
lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]
lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..
lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]
lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))
end
section
variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
variable (e : ∀ i, Basis (Fin (n i)) K (E i))
public def coords (t : MultilinearMap K E K) (j : Tup n) : K :=
  t fun i => e i (j i)
lemma coords_ne {t : MultilinearMap K E K} (ht : t ≠ 0) : coords e t ≠ 0 :=
  fun h => ht (Basis.ext_multilinear e (fun j => congrFun h j))
lemma act_coords [DecidableEq ι] (t : MultilinearMap K E K)
    (b : ∀ i, Basis (Fin (n i)) K (E i)) :
    act (coords e t) (fun i => changeMatrix (e i) (b i)) = coords b t := by
  funext k
  symm
  have h := t.map_sum (fun i j => (e i).repr (b i (k i)) j • e i j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
  rw [coords, h, act_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end
open OAI.NumberTheory.Transcendence.TPower hiding slot
section
variable {J A : Type} [CommMonoid A]
public def monos (m : ℕ) (x : J → A) : (Fin m → J) → A :=
  piKVec (fun _ => x)
lemma monos_apply (m : ℕ) (x : J → A) (w : Fin m → J) :
    monos m x w = ∏ l, x (w l) := rfl
lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm
lemma monos_smul (m : ℕ) (c : R) (x : J → R) :
    monos m (c • x) = c ^ m • monos m x := by
  simpa only [monos, Fintype.card_fin] using piKVec_smul_const c (fun _ : Fin m => x)
end
public abbrev Word (n : ι → ℕ) (m : ℕ) := Fin m → Tup n
variable {m : ℕ}
public def counts (w : Word n m) (a : Cell n) : ℕ :=
  ∑ l, count (w l) a
omit [Fintype ι] in
lemma counts_sum (w : Word n m) (i : ι) : ∑ j, counts w ⟨i, j⟩ = m := by
  unfold counts
  rw [Finset.sum_comm]
  simp [count]
omit [Fintype ι] in
lemma counts_cast (w : Word n m) :
    (fun a => (counts w a : ℚ)) = ∑ l, mark (w l) := by
  funext a
  rw [counts, Nat.cast_sum, Finset.sum_apply]
  rfl
lemma monos_wtProd {A : Type} [CommMonoid A] (d : Cell n → A) (w : Word n m) :
    monos m (wtProd d) w = ∏ a, d a ^ counts w a := by
  simp only [monos_apply, wtProd_count, counts]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))
lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..
section
variable {v : Weight n} {g g' : GLs n R}
lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']
variable [DecidableEq ι] {x : Tup n → R}
lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]
lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.StatePolytope
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Module Filter Topology
open scoped RealInnerProductSpace
public theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩
section
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]
public theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  let u (i : I) (j : J) : ℝ := v i j
  obtain ⟨x, hx, w, nn, total, e⟩ := nearest_real u
  obtain ⟨f, f1, pos⟩ := positive_retraction
    (Sum.elim w (fun i => x ⬝ᵥ u i - x ⬝ᵥ x))
    (fun i => by cases i with | inl i => exact nn i | inr i => exact sub_nonneg.mpr (hx i))
  have mul (a : ℝ) (q : ℚ) : f (a * q) = f a * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  let y := f ∘ x
  have ftotal : ∑ i, f (w i) = 1 := by rw [← map_sum, total, f1]
  have fy : ∑ i, f (w i) • v i = y := by
    funext j
    simp [y, ← e, u, mul, Finset.sum_apply]
  refine ⟨y, ?_, f ∘ w, fun i => pos (.inl i), ftotal, fy⟩
  have dot (i : I) : y ⬝ᵥ v i = f (x ⬝ᵥ u i) := by simp [y, u, dotProduct, mul]
  have hxs : ∑ i, w i * (x ⬝ᵥ x) = ∑ i, w i * (x ⬝ᵥ u i) := by
    rw [← Finset.sum_mul, total, one_mul]
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (x ⬝ᵥ ·) e.symm
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (hx i) (nn i))).mp hxs
  have yy : y ⬝ᵥ y = f (x ⬝ᵥ x) := calc
    _ = ∑ i, f (w i) * (y ⬝ᵥ v i) := by
      simpa [dotProduct_sum, dotProduct_smul] using congrArg (y ⬝ᵥ ·) fy.symm
    _ = ∑ i, f (w i) * f (x ⬝ᵥ x) := Finset.sum_congr rfl fun i hi => by
      by_cases wi : w i = 0
      · simp [wi]
      rw [dot, mul_left_cancel₀ wi (each i hi)]
    _ = _ := by rw [← Finset.sum_mul, ftotal, one_mul]
  intro i
  rw [yy, dot, ← sub_nonneg, ← map_sub]
  exact pos (.inr i)
end
section
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]
lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)
lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp
variable {ι : Type} {n : ι → ℕ}
public structure Scale (w : Weight n) (m : ℕ) (c : Cell n → ℕ) : Prop where
  pos : 0 < m
  cast : ∀ a, (c a : ℚ) = m * w a
namespace Scale
variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h
lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]
lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]
lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')
lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]
lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)
end Scale
public def Centered (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∃ m, ∃ a : Word n m, (∀ l, a l ∈ s) ∧ Scale w m (counts a)
variable [Fintype ι]
public def score (w : Weight n) : ℚ := w ⬝ᵥ w
lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a
public def Feasible (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∀ j ∈ s, score w ≤ wt w j
variable {s : Set (Tup n)} {v w : Weight n}
lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩
lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this
lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith
lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))
lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc
lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩
variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}
open Function (support)
lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))
lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))
variable [DecidableEq ι]
lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h
lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.OptimalWeight
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]
public def Bound (x : Tup n → K) (r : ℚ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (g : GLs n L) (w : Weight n),
    Feasible (support (act (f ∘ x) g)) w → score w ≤ r
public structure Optimal (x : Tup n → K) (w : Weight n) : Prop where
  ne : x ≠ 0
  feasible : Feasible (support x) w
  bound : Bound x (score w)
variable {x : Tup n → K} {w : Weight n}
lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)
lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw
omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))
namespace Optimal
public lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩
public lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩
public lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv
lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩
end Optimal
omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩
lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this
public lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, if_neg]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)
lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl
lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]
omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩
lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _
lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩
variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩
lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible
public theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Separation
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix OAI.NumberTheory.Transcendence.TPower
variable {K R I : Type} [Field K] [CommRing R]
lemma valuation_center {A : Type} [CommRing A] (f : A →+* R)
    (hf : Function.Injective f) (p : Ideal A) [p.IsPrime] :
    ∃ (L : Type) (_ : Field L) (φ : R →+* L) (O : ValuationSubring L),
      (∀ x, φ (f x) ∈ O) ∧ ∀ x ∈ p, O.valuation (φ (f x)) < 1 := by
  obtain ⟨q, -, _, hle⟩ := p.exists_ideal_comap_le_prime (f := f) ⊥ (by
    intro x (h : f x = 0)
    rw [(map_eq_zero_iff f hf).mp h]; exact p.zero_mem)
  let φ := algebraMap R q.ResidueField
  have hu (x : p.primeCompl) : IsUnit ((φ.comp f) x.val) :=
    isUnit_iff_ne_zero.mpr fun h =>
      x.prop (hle (show f x.val ∈ q from Ideal.algebraMap_residueField_eq_zero.mp h))
  let B := Localization.AtPrime p
  let g : B →+* q.ResidueField := IsLocalization.lift hu
  obtain ⟨O, h, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  have eq (x : A) : g (algebraMap A B x) = φ (f x) := IsLocalization.lift_eq hu x
  refine ⟨_, _, φ, O, fun x => by rw [← eq]; exact h _, ?_⟩
  intro x hx
  rw [← eq]
  have hx' := (IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx
  apply (O.valuation_lt_one_iff ⟨_, h _⟩).mp
  exact fun u => hx' (hlocal.1 _ u)
section
variable (K) [Algebra K R]
public def NoZeroLimit (y : I → R) : Prop :=
  ∀ (L : Type) [Field L] (φ : R →+* L) (O : ValuationSubring L),
    (∀ x, φ (algebraMap K R x) ∈ O) → ¬ ∀ i, O.valuation (φ (y i)) < 1
public def positiveSpan (y : I → R) : Submodule K R :=
  Submodule.span K {r | ∃ m : ℕ, 0 < m ∧ ∃ w, monos m y w = r}
variable {K}
lemma positiveSpan_mul {y : I → R} {a : R} (ha : a ∈ Algebra.adjoin K (Set.range y)) :
    ∀ b ∈ positiveSpan K y, a * b ∈ positiveSpan K y := by
  let W := positiveSpan K y
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, -, w, rfl⟩ := h
      exact Submodule.subset_span ⟨m + 1, Nat.succ_pos _, Fin.cons i w,
        by simp [monos_apply, Fin.prod_univ_succ]⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h h' => rw [mul_add]; exact W.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  | algebraMap => intro b hb; rw [← Algebra.smul_def]; exact W.smul_mem _ hb
  | add x z _ _ h k => intro b hb; rw [add_mul]; exact W.add_mem (h b hb) (k b hb)
  | mul x z _ _ h k => intro b hb; rw [mul_assoc]; exact h _ (k b hb)
lemma one_mem_positiveSpan {y : I → R} (h : NoZeroLimit K y) :
    1 ∈ positiveSpan K y := by
  by_contra hn
  let A := Algebra.adjoin K (Set.range y)
  let W := positiveSpan K y
  let q : Ideal A :=
    { carrier := {r | r.val ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a _ hb => positiveSpan_mul a.prop _ hb }
  have : 1 ∉ q := hn
  obtain ⟨p, hp, hle⟩ := q.exists_le_maximal (fun eq => this (eq.symm ▸ Submodule.mem_top))
  obtain ⟨L, _, φ, O, mem, lt⟩ := valuation_center A.val.toRingHom Subtype.val_injective p
  refine h L φ O (fun x => mem (algebraMap K A x)) fun i =>
    lt ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (hle ?_)
  exact (show y i ∈ W from Submodule.subset_span
    ⟨1, one_pos, fun _ => i, by simp [monos_apply]⟩)
end
lemma orthogonal_choice [Fintype I] (V : Submodule ℚ (I → ℚ)) (a : I → ℚ) :
    ∃ b : I → ℚ, a - b ∈ V ∧ ∀ x ∈ V, x ⬝ᵥ b = 0 := by
  let B : LinearMap.BilinForm ℚ (I → ℚ) := dotProductBilin ℚ ℚ
  have h : IsCompl V (B.orthogonal V) := by
    have reflB : B.IsRefl := by
      intro x y h
      exact (dotProduct_comm y x).trans h
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint reflB).mpr
    exact Submodule.disjoint_def.mpr fun x hx h' =>
      dotProduct_self_eq_zero.mp (LinearMap.BilinForm.mem_orthogonal_iff.mp h' x hx)
  have : a ∈ V ⊔ B.orthogonal V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, b, hb, rfl⟩ := Submodule.mem_sup.mp this
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hb
  exact ⟨b, by simpa, hb⟩
variable [CharZero K] {G : Type} [Monoid G]
public def shift (g : G) : (G → K) →ₗ[ℚ] (G → K) :=
  LinearMap.funLeft ℚ K (· * g)
public structure Good (W : Submodule ℚ (G → K)) : Prop where
  avoids : 1 ∉ W
  stable : ∀ g, ∀ f ∈ W, shift g f ∈ W
lemma enlarge [Fintype I] (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (L : (I → ℚ) →ₗ[ℚ] (G → K))
    (equiv : ∀ g x, shift g (L x) = L (A g *ᵥ x))
    (vanish : ∀ x, (∀ g, A g *ᵥ x = x) → L x = 0)
    {W : Submodule ℚ (G → K)} (h : Good W) :
    Good (W ⊔ LinearMap.range L) where
  stable := by
    intro g f hf
    obtain ⟨u, hu, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, equiv]
    exact Submodule.mem_sup.mpr ⟨_, h.stable g u hu, _, ⟨_, rfl⟩, rfl⟩
  avoids := by
    intro hn
    obtain ⟨f, hf, _, ⟨a, rfl⟩, he⟩ := Submodule.mem_sup.mp hn
    let V := W.comap L
    obtain ⟨b, hb, orth⟩ := orthogonal_choice V a
    have hb' : 1 - L b ∈ W := by
      rw [← he, add_sub_assoc, ← map_sub]
      exact W.add_mem hf hb
    have fixed (g : G) : A g *ᵥ b = b := by
      have hb'' : 1 - L (A g *ᵥ b) ∈ W := by
        have z := h.stable g _ hb'
        rw [map_sub, equiv] at z
        exact z
      let d := A g *ᵥ b - b
      have hd : d ∈ V := by
        change L (_ - _) ∈ W
        rw [map_sub]
        simpa using W.sub_mem hb' hb''
      obtain ⟨g', hg'⟩ := trans g
      have hd' : d ᵥ* A g ∈ V := by
        rw [← mulVec_transpose, ← hg']
        change L _ ∈ W
        rw [← equiv]
        exact h.stable _ _ hd
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      change d ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, dotProduct_mulVec, orth d hd, orth _ hd', sub_zero]
    rw [vanish b fixed, sub_zero] at hb'
    exact h.avoids hb'
variable [Fintype I]
public def expr (y : G → I → K) (m : ℕ) (c : K) :
    ((Fin m → I) → ℚ) →ₗ[ℚ] (G → K) where
  toFun a g := c * (monos m (y g) ⬝ᵥ (Rat.castHom K ∘ a))
  map_add' a b := by
    have : Rat.castHom K ∘ (a + b) = Rat.castHom K ∘ a + Rat.castHom K ∘ b :=
      funext fun _ => map_add _ _ _
    funext
    simp only [this, Pi.add_apply, dotProduct_add, mul_add]
  map_smul' r a := by
    have : Rat.castHom K ∘ (r • a) = r • (Rat.castHom K ∘ a) :=
      funext fun _ => map_rat_smul _ _ _
    funext
    simp only [this, Pi.smul_apply, RingHom.id_apply, dotProduct_smul, mul_smul_comm]
omit [Monoid G] in
lemma expr_single (y : G → I → K) (m : ℕ) (c : K) [DecidableEq I] (w : Fin m → I) :
    expr y m c (Pi.single w 1) = c • monos m (Function.swap y) w := by
  have : Rat.castHom K ∘ Pi.single w 1 = Pi.single w 1 := by
    funext x
    by_cases h : x = w <;> simp [h]
  funext g
  change c * (_ ⬝ᵥ _) = c * _
  rw [this, dotProduct_single, mul_one, monos_apply, monos_apply, Finset.prod_apply]
lemma expr_shift (y : G → I → K) (A : G → Matrix I I ℚ)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (m : ℕ) (c : K) (h : G) (a : (Fin m → I) → ℚ) :
    shift h (expr y m c a) = expr y m c (tmat (Fin m) (A h) *ᵥ a) := by
  let f := Rat.castHom K
  let B := tmat (Fin m) (A h)
  have : f ∘ (B *ᵥ a) = B.map f *ᵥ (f ∘ a) := funext (f.map_mulVec B a)
  funext g
  change c * (monos m (y (g * h)) ⬝ᵥ _) = c * (_ ⬝ᵥ (f ∘ (B *ᵥ a)))
  rw [hy, monos_vecMul, tmat_map, this, dotProduct_mulVec]
public def absorbable (K : Type) [Field K] [CharZero K] (G : Type) [Monoid G] : Submodule K (G → K) where
  carrier := {x | ∀ (c : K) W, Good W → ∃ V ≥ W, Good V ∧ c • x ∈ V}
  zero_mem' := fun _ W h => ⟨W, le_rfl, h, by simp⟩
  add_mem' hx hy c W h := by
    obtain ⟨V, i, hv, u⟩ := hx c W h
    obtain ⟨U, j, hu, v⟩ := hy c V hv
    exact ⟨U, i.trans j, hu, by rw [smul_add]; exact U.add_mem (j u) v⟩
  smul_mem' r _ hx c W h := by rw [smul_smul]; exact hx _ W h
lemma one_not_absorbable : 1 ∉ absorbable K G := by
  have h : Good (⊥ : Submodule ℚ (G → K)) := ⟨by simp, by simp⟩
  intro hn
  obtain ⟨V, -, hv, u⟩ := hn 1 ⊥ h
  rw [one_smul] at u
  exact hv.avoids u
public theorem exists_invariant (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (y : G → I → K)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (hlim : NoZeroLimit K (Function.swap y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : (Fin m → I) → ℚ,
      (∀ g, tmat (Fin m) (A g) *ᵥ a = a) ∧
      monos m (y 1) ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  classical
  by_contra! hn
  suffices positiveSpan K (Function.swap y) ≤ absorbable K G from
    one_not_absorbable (this (one_mem_positiveSpan hlim))
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, w, rfl⟩ c W hW
  refine ⟨W ⊔ (expr y m c).range, le_sup_left, ?_,
    Submodule.mem_sup_right ⟨_, expr_single y m c w⟩⟩
  refine enlarge _ ?_ _ (expr_shift y A hy m c) ?_ hW
  · intro g
    obtain ⟨h, e⟩ := trans g
    exact ⟨h, (congrArg _ e).trans (tmat_transpose ..)⟩
  · intro x hx
    funext g
    rw [← one_mul g]
    change shift g (expr y m c x) 1 = 0
    rw [expr_shift y A hy, hx]
    exact mul_eq_zero_of_right c (hn m hm x hx)
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.LeviInvariant
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower hiding slot
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}
section Valuation
variable {L : Type} [Field L] (O : ValuationSubring L)
omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩
omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩
lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)
variable {w : Weight n}
lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]
variable [DecidableEq ι]
lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)
lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one' (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt
lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht
end Valuation
variable {K : Type} [Field K] {w : Weight n}
lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this
lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar
public def twists (d : ℕ) (p : Cell n → ℕ) : Submonoid (ℚ × GLs n ℚ) where
  carrier := {z | z.2 ∈ Levi ℚ p ∧ z.1 ^ d * character p z.2 = 1}
  one_mem' := ⟨(Levi ℚ p).one_mem, by simp [character_one]⟩
  mul_mem' := by
    rintro ⟨c, g⟩ ⟨b, h⟩ ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨(Levi ℚ p).mul_mem hg hh, ?_⟩
    change (c * b) ^ d * character p (g * h) = 1
    change g ∈ Levi ℚ p at hg
    rw [mul_pow, character_mul hg, mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) eg eh).trans (one_mul _)
variable [DecidableEq ι]
public def Fixed (d : ℕ) (p : Cell n → ℕ) {m : ℕ} (a : Word n m → ℚ) : Prop :=
  ∀ (c : ℚ) (g : GLs n ℚ), g ∈ Levi ℚ p → c ^ d * character p g = 1 →
    tmat (Fin m) (c • kron g) *ᵥ a = a
lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩
public def ivec (R : Type) [CommRing R] {J : Type} (a : J → ℤ) (j : J) : R :=
  a j
public theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne
public lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower hiding slot
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
section
variable [DecidableEq ι] {a : Word n m → ℤ}
public def transport (a : Word n m → ℤ) (g : GLs n R) : Word n m → R :=
  tmat (Fin m) (kron g) *ᵥ ivec R a
lemma map_transport (f : R →+* S) (a : Word n m → ℤ) (g : GLs n R) (z : Word n m) :
    f (transport a g z) = transport a (mapG f g) z := by
  unfold transport
  have h : f ∘ ivec R a = ivec S a := funext fun z => map_intCast f (a z)
  rw [RingHom.map_mulVec, h, kron_mapG, tmat_map]
lemma Fixed.interpolate (ha : Fixed d p (ivec ℚ a))
    {J : Type} (f : MvPolynomial J ℚ →+* S) (g : GLs n (MvPolynomial J ℚ))
    (hg : g ∈ Levi _ p) (hc : character p g = 1) :
    transport a (mapG f g) = ivec S a := by
  funext z
  have : transport a g z = (a z : MvPolynomial J ℚ) := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.eval x
    have h := ha 1 _ (mapG_mem_Levi hg e) (by rw [← map_character, hc]; simp)
    rw [one_smul] at h
    rw [map_transport, map_intCast]
    exact congrFun h z
  rw [← map_transport, this, map_intCast]
  rfl
end
public def diagVals (g : GLs n R) (a : Cell n) : R := g a.1 a.2 a.2
public def Tri (g : GLs n R) : Prop := ∀ i, g i ∈ par R id
omit [Fintype ι] in
lemma Tri.par {g : GLs n R} (hg : Tri g) (hw : Increasing w) :
    g ∈ Par R w :=
  fun i => mem_par.mpr fun _ _ h => mem_par.mp (hg i) ((hw i).reflect_lt h)
omit [Fintype ι] in
lemma Tri.unit {g : GLs n K} (hg : Tri g) (a : Cell n) :
    IsUnit (diagVals g a) := by
  have h := (g a.1).isUnit
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (hg a.1), IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ a.2)
public abbrev Entries (n : ι → ℕ) := Σ i, Fin (n i) × Fin (n i)
lemma generic_unipotent (p : Cell n → ℕ) :
    ∃ g ∈ Levi (MvPolynomial (Entries n) ℚ) p, character p g = 1 ∧
      ∀ i j k, slot p i j = slot p i k →
        g i j k = if j < k then MvPolynomial.X ⟨i, j, k⟩ else (1 : Mat (n i) (n i) _) j k := by
  let A : Matrices n (MvPolynomial (Entries n) ℚ) := fun i => of fun j k =>
    if j < k ∧ slot p i j = slot p i k then MvPolynomial.X ⟨i, j, k⟩
    else (1 : Mat (n i) (n i) _) j k
  have fits (i) : (Pattern.full _).Fits (A i) :=
    fun _ _ h => if_neg fun h' => h h'.1
  let g := fun i => Matrix.GeneralLinearGroup.mk'' (A i) (by rw [(fits i).det]; exact isUnit_one)
  refine ⟨g, ?_, Finset.prod_eq_one ?_, ?_⟩
  · refine fun i => mem_levi.mpr fun j k h => ?_
    change A i j k = 0
    simp [A, h, ne_of_apply_ne _ h]
  · intro i _
    have upper : (A i).BlockTriangular id :=
      N_le_par monotone_id (show g i ∈ Gn.N _ _ from fits i)
    change charOne (slot p i) (A i) = 1
    simp [charOne_of_upper _ upper, (fits i).diag]
  · intro i j k h
    change A i j k = _
    simp [A, h]
variable [DecidableEq ι] {a : Word n m → ℤ}
lemma Fixed.replace [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    {g : GLs n K} (hg : Tri g) :
    ∃ h ∈ Levi K w, transport a h = ivec K a ∧
      ∃ u : Cell n → Kˣ, (∀ i, (u i).val = diagVals g i) ∧
        ∀ i j k, slot w i j = slot w i k → g i j k = (h * diagG u) i j k := by
  let u := fun i => (hg.unit i).unit
  obtain ⟨b, hb, hc, he⟩ := generic_unipotent p
  let f := MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun z : Entries n => g z.1 z.2.1 z.2.2 / (u ⟨z.1, z.2.2⟩).val)
  refine ⟨mapG f b, mapG_mem_Levi (hp.levi_to_weight hb) f, ha.interpolate f b hb hc,
    u, fun _ => rfl, fun i j k hjk => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, diagG, Gn.val_diag, mul_diagonal]
  change g i j k = f (b i j k) * (u ⟨i, k⟩).val
  rw [he i j k (hp.eq_iff.mpr hjk)]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h, f]
  · rw [if_neg (lt_irrefl _), one_apply_eq, map_one, one_mul]
    rfl
  · rw [if_neg h.not_gt, one_apply_ne h.ne', map_zero, zero_mul]
    exact mem_par.mp (hg i) h
public def contract (a : Word n m → ℤ) (x : Tup n → R) : R :=
  monos m x ⬝ᵥ ivec R a
public def WithCounts (a : Word n m → ℤ) (c : Cell n → ℕ) : Prop :=
  ∀ z, a z ≠ 0 → counts z = c
variable {c : Cell n → ℕ}
lemma contract_act (x : Tup n → R) (g : GLs n R) :
    contract a (act x g) = monos m x ⬝ᵥ transport a g := by
  rw [contract, transport, monos_act, dotProduct_mulVec]
lemma contract_diagG (hc : WithCounts a c) (x : Tup n → R) (u : Cell n → Rˣ) :
    contract a (act x (diagG u)) = contract a x * ∏ i, (u i).val ^ c i := by
  rw [contract_act, transport, tmat_kron_diagG, contract, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  by_cases hz : a z = 0
  · simp [ivec, hz]
  rw [hc z hz, mul_comm _ (ivec R a z), mul_assoc]
lemma Fixed.equivariant [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    (hm : 0 < m) (hc : WithCounts a c)
    (hw : Increasing w) {x : Tup n → K} (hx : Feasible (Function.support x) w)
    {g : GLs n K} (hg : Tri g) :
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i := by
  obtain ⟨h, hh, htr, u, hu, he⟩ := ha.replace hp hg
  have hpar := Levi_le_Par ((Levi K w).mul_mem hh (diagG_mem_Levi u))
  trans contract a (act x (h * diagG u))
  · unfold contract dotProduct
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [ivec, hz]
    have hscale := ha.scale_counts hp hm (show ivec ℚ a z ≠ 0 by simpa [ivec])
    rw [monos_act_congr_blocks (hg.par hw) hpar he hx hscale.cast]
  rw [act_mul, contract_diagG hc, contract_act, htr]
  simp [hu, contract]
public structure GoodContract (x : Tup n → K) where
  m : ℕ
  positive : 0 < m
  a : Word n m → ℤ
  c : Cell n → ℕ
  counts_eq : WithCounts a c
  increasing : Increasing c
  total : ∀ i, ∑ j, slot c i j = m
  ne : contract a x ≠ 0
  equivariant : ∀ g : GLs n K, Tri g →
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i
lemma goodContract_exists [CharZero K] (hw : Increasing w)
    {x : Tup n → K} (hx : Optimal x w) : Nonempty (GoodContract x) := by
  obtain ⟨d, _, _, hp⟩ := hx.centered
  obtain ⟨m, hm, a, ha, hne⟩ := exists_fixed_int hp hx
  have scale (z : Word n m) (hz : a z ≠ 0) : Scale w m (counts z) :=
    ha.scale_counts hp hm (by simpa [ivec])
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
    by_contra! hn
    exact hne (by simp [dotProduct, ivec, hn])
  have hc : WithCounts a (counts z) := fun b hb =>
    funext fun i =>
      Nat.cast_injective (R := ℚ) (((scale b hb).cast i).trans ((scale z hz).cast i).symm)
  exact ⟨⟨m, hm, a, counts z, hc, (scale z hz).increasing hw, counts_sum z, hne,
    fun _ => ha.equivariant hp hm hc hw hx.feasible⟩⟩
lemma contract_mem (a : Word n m → ℤ) (O : ValuationSubring K)
    (x : Tup n → K) (r : K) (h : ∀ j, r * x j ∈ O) :
    r ^ m * contract a x ∈ O := by
  rw [contract, ← smul_eq_mul, ← smul_dotProduct, ← monos_smul, dotProduct]
  simp only [monos_apply, Pi.smul_apply, smul_eq_mul, ivec]
  exact sum_mem fun z _ => mul_mem (prod_mem fun _ _ => h _) (intCast_mem O _)
lemma GoodContract.bound {x : Tup n → K} (b : GoodContract x)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (y : Tup n → K) (d : Cell n → ℝ) (r : ℝ)
    (h : ∀ j, v (y j) ≤ r * wtProd d j) :
    v (contract b.a y) ≤ r ^ b.m * ∏ i, d i ^ b.c i := by
  let s := Finset.univ.filter fun z => b.a z ≠ 0
  have eq (y : Tup n → K) : ∑ z ∈ s, monos b.m y z * ivec K b.a z = contract b.a y :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro z _ hn; simp [s] at hn; simp [ivec, hn])
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    b.ne (by rw [← eq, he, Finset.sum_empty])
  obtain ⟨z, hz, hle⟩ := hv.finset_image_add_of_nonempty
    (fun z => monos b.m y z * ivec K b.a z) hs
  rw [← eq]
  refine hle.trans ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _)
    (hv.apply_intCast_le_one)).trans ?_
  rw [monos_apply, map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, b.counts_eq z (Finset.mem_filter.mp hz).2]
variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))
lemma GoodContract.change (b : GoodContract (coords e t))
    (f : ∀ i, Basis (Fin (n i)) K (E i)) (hf : ∀ i, Upper (e i) (f i)) :
    contract b.a (coords e t) *
      (∏ i, ∏ j, ((e i).repr (f i j) j) ^ slot b.c i j) =
      contract b.a (coords f t) := by
  rw [← act_coords e t f, b.equivariant _ (fun i => mem_par.mpr fun _ _ h => hf i _ _ h),
    Fintype.prod_sigma]
  rfl
public def GoodContract.cert (b : GoodContract (coords e t)) : Certificate n t where
  basis := e
  w := slot b.c
  m := b.m
  m_pos := b.positive
  w_mono := b.increasing
  w_sum := b.total
  q := contract b.a (coords e t)
  q_ne := b.ne
  mem O f hf r h := by
    rw [mul_assoc, b.change e f hf]
    exact contract_mem _ _ _ _ h
  le v hv f hf d r h := by
    have eq := congrArg v (b.change e f hf)
    rw [map_mul] at eq
    simp only [map_prod, map_pow] at eq
    rw [eq]
    have := b.bound v hv (coords f t) (fun a => d a.1 a.2) r h
    rw [Fintype.prod_sigma] at this
    exact this
public theorem tensorPrinciple : TensorPrinciple where
  exists_cert := by
    intro K ι _ _ _ E _ _ _ n hdim t ht
    classical
    let e := fun i => Module.finBasisOfFinrankEq K (E i) (hdim i)
    obtain ⟨w, hw, g, h⟩ := exists_optimal (coords_ne e ht)
    choose f hf using fun i => changeMatrix_surj (e i) (g i)
    rw [← funext hf, act_coords] at h
    obtain ⟨b⟩ := goodContract_exists hw h
    exact ⟨b.cert f⟩
  triangulate := triangulate
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.Elimination
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Dlog
open Polynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]
public structure IsLog (O : ValuationSubring K) [Module O M] (l : K → M) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y
  add (x y : O) : (x + y) • l (x + y : O) = x • l x + y • l y
variable {O : ValuationSubring K} [Module O M] {l : K → M}
namespace IsLog
variable (hl : IsLog O l)
include hl
private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero
private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]
private def scaled (hl : IsLog O l) (t : K) : O →+ M where
  toFun x := x • l x + x • l t
  map_zero' := by simp
  map_add' x y := by rw [hl.add, add_smul, add_add_add_comm]
private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl
private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)
private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy
private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy
omit hl in

private lemma split_induction [IsAlgClosed K] {motive : K[X] → Prop}
    (constant : ∀ c, motive (C c)) (step : ∀ p z, motive p → motive (p * (X - C z)))
    (p) : motive p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using constant p.leadingCoeff
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - _), ← mul_assoc]
    exact step _ _ ih
omit hl in
private lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constant c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [eval_mul, hy, zero_mul]))
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [eval_eq_sum, sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))
open IntermediateField
variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
omit hl [IsAlgClosed K] in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val
include hv
private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [aeval_def, ← eval_map, e, eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, aeval_def, ← eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (X + C y)
  have hdu (z : K) : (derivative u).eval z = aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map, ← aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (X + C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, map_X, map_C]
      rfl
    rw [← he, coeff_map]
    exact h _ (w.coeff i).property
variable [CharZero K]
private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'
omit hv [CharZero K] in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (aeval x p) ∈ U := by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, eval_map, ← aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)
private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩
variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]
private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩
end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
section
section
noncomputable section
open Topology TopologicalSpace Set Filter
namespace OAI.NumberTheory.Transcendence.Spectral
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
public def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)
theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)
theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx
theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))
theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq
theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)
theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)
public def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u
theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)
theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)
theorem irreducible_ultrafilter {S : Set X} (h : IsIrreducible S) :
    ∃ u : Ultrafilter X, S ∈ u ∧ ∀ x ∈ S, (u : Filter X) ≤ 𝓝 x := by
  have hn : (S ∩ univ).Nonempty := by simpa using h.1
  let F : Filter X :=
    { sets := {s | ∃ V, IsOpen V ∧ (S ∩ V).Nonempty ∧ S ∩ V ⊆ s}
      univ_sets := ⟨_, isOpen_univ, hn, subset_univ _⟩
      sets_of_superset := fun ⟨_, ho, hV, hsub⟩ hh => ⟨_, ho, hV, hsub.trans hh⟩
      inter_sets := fun ⟨_, ho, hV, hs⟩ ⟨_, ho', hV', hs'⟩ =>
        ⟨_, ho.inter ho', h.2 _ _ ho ho' hV hV', fun _ ⟨hx, hx₁, hx₂⟩ =>
          ⟨hs ⟨hx, hx₁⟩, hs' ⟨hx, hx₂⟩⟩⟩ }
  have : F.NeBot := ⟨fun h => by
    obtain ⟨_, _, ⟨_, hx⟩, hsub⟩ := empty_mem_iff_bot.mpr h
    exact hsub hx⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨_, isOpen_univ, hn, inter_subset_left⟩,
    fun x hx _ hs => ?_⟩
  obtain ⟨t, ht, ho, hxt⟩ := mem_nhds_iff.mp hs
  exact Ultrafilter.of_le F ⟨_, ho, ⟨_, hx, hxt⟩, inter_subset_right.trans ht⟩
theorem spectralSpace_of_prespectral [T0Space X] [PrespectralSpace X]
    (h : ∀ u : Ultrafilter X, ∃ x, IsLimit u x) : SpectralSpace X where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun u _ =>
    let ⟨x, hx⟩ := h u
    ⟨x, trivial, hx.le_nhds⟩
  inter_isCompact _ _ hU hc hV hc' :=
    isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
      let ⟨x, hx⟩ := h u
      let ⟨h₁, h₂⟩ := inter_mem_iff.mp (le_principal_iff.mp hu)
      ⟨x, ⟨(hx hU hc).mpr h₁, (hx hV hc').mpr h₂⟩, hx.le_nhds⟩
  sober hw hc := by
    obtain ⟨u, hu, hwu⟩ := irreducible_ultrafilter hw
    obtain ⟨x, hx⟩ := h u
    have hmem := isClosed_iff_ultrafilter.mp hc x u hx.le_nhds hu
    exact ⟨x, isGenericPoint_iff_specializes.mpr fun y =>
      ⟨fun hs => hs.mem_closed hc hmem, fun hy => hx.specializes (hwu _ hy)⟩⟩
theorem isLimit_of_generic {u : Ultrafilter X} {x : X}
    (h : (u : Filter X) ≤ 𝓝 x) (h' : ∀ y, (u : Filter X) ≤ 𝓝 y → x ⤳ y) :
    IsLimit u x := by
  intro s ho hc
  refine ⟨fun hx => h (ho.mem_nhds hx), fun hs => ?_⟩
  obtain ⟨y, hy, hh⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc u (le_principal_iff.mpr hs)
  exact (h' y hh).mem_open ho hy
section subbasis
variable {B : Set (Set X)}
theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩
theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩
theorem isLimit_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {u : Ultrafilter X} {x : X} (h : ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    IsLimit u x :=
  isLimit_of_generic ((le_nhds_iff_subbasis hB).mpr fun s hs => (h s hs).mp)
    fun _ hy => (specializes_iff_subbasis hB).mpr fun s hs hym =>
      (h s hs).mpr ((le_nhds_iff_subbasis hB).mp hy s hs hym)
theorem isCompact_sInter_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {f : Set (Set X)} (hf : f ⊆ B) : IsCompact (⋂₀ f) :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    let ⟨x, hx⟩ := h u
    ⟨x, mem_sInter.mpr fun s hs => (hx s (hf hs)).mpr
      (mem_of_superset (le_principal_iff.mp hu) (sInter_subset_of_mem hs)),
      (le_nhds_iff_subbasis hB).mpr fun s hs => (hx s hs).mp⟩
theorem isCompact_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {s : Set X} (hs : s ∈ B) : IsCompact s := by
  simpa using isCompact_sInter_of_subbasis hB h (singleton_subset_iff.mpr hs)
theorem spectralSpace_of_subbasis [T0Space X]
    (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis (isTopologicalBasis_of_subbasis hB) (by
      rintro _ ⟨_, ⟨-, hf⟩, rfl⟩
      exact isCompact_sInter_of_subbasis hB h hf)
  exact spectralSpace_of_prespectral fun u =>
    let ⟨x, hx⟩ := h u
    ⟨x, isLimit_of_subbasis hB hx⟩
end subbasis
theorem isSpectralMap_of_basis {f : X → Y} {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f :=
  ⟨hB.continuous_iff.mpr fun s hs => (h s hs).1, fun t ho hc => by
    obtain ⟨F, hF, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (Subtype.val : B → Set Y) (by simpa) t hc ho
    rw [preimage_iUnion₂]
    exact hF.isCompact_biUnion fun s _ => (h _ s.2).2⟩
theorem isSpectralMap_of_subbasis [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X → Y} {B : Set (Set Y)} (hB : ‹TopologicalSpace Y› = generateFrom B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f := by
  refine isSpectralMap_of_basis (isTopologicalBasis_of_subbasis hB) ?_
  rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩
  change IsOpen (f ⁻¹' ⋂₀ F) ∧ _
  rw [preimage_sInter]
  refine ⟨hf.isOpen_biInter fun s hs => (h _ (hF hs)).1, ?_⟩
  rw [← sInter_image]
  apply QuasiSeparatedSpace.isCompact_sInter (hf.image _)
  · rintro _ ⟨_, hs, rfl⟩; exact .inl (h _ (hF hs)).1
  · rintro _ ⟨_, hs, rfl⟩; exact (h _ (hF hs)).2
theorem isSpectralMap_of_comp [PrespectralSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsInducing g) (h : IsSpectralMap (g ∘ f)) : IsSpectralMap f := by
  refine isSpectralMap_of_basis (TopologicalSpace.IsTopologicalBasis.isInducing hg PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  exact ⟨ho.preimage h.continuous, h.isCompact_preimage_of_isOpen ho hc⟩
public def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s
theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)
theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩
theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds
theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr
theorem isPatchClosed_univ : IsPatchClosed (univ : Set X) :=
  @isClosed_univ _ (constructibleTopology X)
theorem isPatchClosed_empty : IsPatchClosed (∅ : Set X) :=
  @isClosed_empty _ (constructibleTopology X)
theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h
theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu
theorem IsPatchClosed.isCompact [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsCompact s :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    ⟨lim u, isPatchClosed_iff_lim.mp hs u (le_principal_iff.mp hu), (isLimit_lim u).le_nhds⟩
theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim
theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf
theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs
theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)
theorem isPatchClosed_range [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {f : X → Y} (hf : IsSpectralMap f) : IsPatchClosed (range f) :=
  image_univ ▸ isPatchClosed_univ.image hf
theorem isPatchClosed_eq [PrespectralSpace Y] [T0Space Y] {f g : X → Y}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsPatchClosed {x | f x = g x} :=
  @isClosed_eq _ _ (constructibleTopology Y) (constructibleTopology X)
    t2Space_constructibleTopology _ _ (continuous_patch hf) (continuous_patch hg)
theorem isSpectralMap_of_isInducing [SpectralSpace Y] {f : X → Y}
    (hf : IsInducing f) (hr : IsPatchClosed (range f)) : IsSpectralMap f :=
  ⟨hf.continuous, fun _ ho hc => by
    rw [hf.isCompact_iff, image_preimage_eq_inter_range]
    exact ((isPatchClosed_of_isOpen ho hc).inter hr).isCompact⟩
theorem spectralSpace_of_isEmbedding [SpectralSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hr : IsPatchClosed (range f)) : SpectralSpace X := by
  have := hf.t0Space
  refine spectralSpace_of_subbasis
    (TopologicalSpace.IsTopologicalBasis.isInducing hf.isInducing PrespectralSpace.isTopologicalBasis).eq_generateFrom fun u => ?_
  obtain ⟨x, hx⟩ := isPatchClosed_iff_lim.mp hr (u.map f) range_mem_map
  refine ⟨x, ?_⟩
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  change f x ∈ s ↔ s ∈ u.map f
  rw [hx]
  exact isLimit_lim _ ho hc
theorem IsPatchClosed.isSpectralMap [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsSpectralMap (Subtype.val : s → X) :=
  isSpectralMap_of_isInducing .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.spectralSpace [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    SpectralSpace s :=
  spectralSpace_of_isEmbedding .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)
theorem IsPatchClosed.isClosed [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    (hh : StableUnderSpecialization s) : IsClosed s := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨_, hy, h⟩ := hs.mem_closure_iff.mp hx
  exact hh h hy
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy
theorem isPatchClosed_generalizations [PrespectralSpace X] (x : X) :
    IsPatchClosed {y | y ⤳ x} :=
  isPatchClosed_iff.mpr fun _ _ hy h => hy.specializes fun _ hs =>
    mem_of_superset h fun _ hz => mem_of_mem_nhds (hz hs)
theorem isEmbedding_of_specializes [SpectralSpace X] [PrespectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (h : ∀ x y, f x ⤳ f y → x ⤳ y) :
    IsEmbedding f := by
  refine (isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (hf.continuous.tendsto x))
    (le_iff_ultrafilter.mpr fun u hu => ?_)).isEmbedding
  exact (isLimit_lim u).le_nhds.trans (h _ _ (((isLimit_lim u).map hf).specializes
    (map_le_iff_le_comap.mpr hu)))
theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))
end OAI.NumberTheory.Transcendence.Spectral
end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Filter Topology TopologicalSpace Spectral

public structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K
namespace RZ
variable {K L M : Type*} [Field K] [Field L] [Field M]
public def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩
public def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}
public instance : TopologicalSpace (RZ K) := generateFrom (range basic)
@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl
theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)
public def overSet (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}
theorem mem_over {S : Set K} {v : RZ K} : v ∈ overSet S ↔ S ⊆ v.1 := Iff.rfl
theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]
theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.1 ≤ v.1 := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩
public instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))
theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x
private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem
      add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl
public instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp
theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)
theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)
theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩
theorem over_eq (S : Set K) : overSet S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl
theorem isPatchClosed_over (S : Set K) : IsPatchClosed (overSet S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x
public instance (S : Set K) : SpectralSpace (overSet S) := (isPatchClosed_over S).spectralSpace
theorem isCompact_over (S : Set K) : IsCompact (overSet S) :=
  (isPatchClosed_over S).isCompact
theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (overSet S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x
@[simp] theorem over_empty : overSet (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial
@[simp] theorem over_singleton (x : K) : overSet {x} = basic x :=
  ext fun _ => singleton_subset_iff
theorem over_union (S T : Set K) : overSet (S ∪ T) = overSet S ∩ overSet T :=
  ext fun _ => union_subset_iff
theorem over_insert (x : K) (S : Set K) : overSet (insert x S) = basic x ∩ overSet S :=
  ext fun _ => insert_subset_iff
theorem over_anti : Antitone (overSet (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv
theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (overSet S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)
theorem basis : IsTopologicalBasis (overSet '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩
theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ overSet S) overSet := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩
theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ overSet S) (fun S => Subtype.val ⁻¹' overSet S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _
public def generic : RZ K := ⟨⊤⟩
theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)
public instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible
public def genericOver (S : Set K) : overSet S := ⟨generic, fun _ _ => trivial⟩
theorem genericOver_spec {S : Set K} (v : overSet S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)
public instance (S : Set K) : IrreducibleSpace (overSet S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible
public def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.1.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))
@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).1 = v.1.comap f := rfl
@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl
@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl
@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl
@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' overSet S = overSet (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl
theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩
public def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(overSet T, overSet S) where
  toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _
@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : overSet T) : (map f h v).1 = restrict f v.1 := rfl
theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)
section
open ValuationSubring
variable {A : ValuationSubring K} {B : ValuationSubring L}
theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 0 3
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx
public def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)
@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl
public instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl
theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩
end
theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩
theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ overSet (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩
public def regular (U : Set (RZ K)) : Subring K where
  carrier := {x | ∀ v ∈ U, x ∈ v.1}
  zero_mem' v _ := v.1.zero_mem
  one_mem' v _ := v.1.one_mem
  add_mem' ha hb v hv := v.1.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.1.mul_mem _ _ (ha v hv) (hb v hv)
theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl
theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)
theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ overSet S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩
theorem subset_regular_over (S : Set K) : S ⊆ regular (overSet S) :=
  over_regular.mp subset_rfl
theorem over_regular_over (S : Set K) : overSet (regular (overSet S) : Set K) = overSet S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)
@[simp] theorem over_closure (S : Set K) :
    overSet (Subring.closure S : Set K) = overSet S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)
theorem regular_over_eq (S : Set K) :
    regular (overSet S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩
theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (overSet S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _
theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (overSet (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]
@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (overSet (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))
theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl
theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (overSet S) = (regular (overSet (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]
end RZ
end OAI.NumberTheory.Transcendence
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
section
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K : Type} [Field K]
lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)
open OAI.NumberTheory.Transcendence
variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K) :
    (KaehlerDifferential.map k k K L) (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) _)]
  rfl
lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]
variable [CharZero k]
lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h
omit [CharZero k] in
lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x
lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : (KaehlerDifferential.map k k K L) ω ∈ Submodule.span P (Set.range ((KaehlerDifferential.map k k K L) ∘ x))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g ((KaehlerDifferential.map k k K L) z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)
lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k ((ValuationSubring.comap P (algebraMap K L))))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : (KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range ((KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap (KaehlerDifferential.map k k K L)
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
open IsLocalRing
lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)
lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this
variable {κ : Type} [Field κ]
open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))
lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (red : ((ValuationSubring.comap P (algebraMap K L))) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord)
    {ι : Type} (s : Finset ι) (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField ((ValuationSubring.comap P (algebraMap K L)))) hn
  let g := ResidueField.map ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl))
  have hfg b z : g (f (red b * z)) = residue P ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) b) * g (f z) := by
    have e : red b * z = residue ((ValuationSubring.comap P (algebraMap K L))) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr
end Dlog
public theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
section
section
open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
public def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap K E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
section
section
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K]
public def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x
public def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →
    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeCriterion
section
section
open MeasureTheory Module
namespace OAI.NumberTheory.Vojta.Geometry
public def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian
section
noncomputable section
open Module Function
namespace OAI.NumberTheory.Vojta.Geometry.Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {P : Submodule K (Derivation k K K)} {ι : Type}
public def constants (P : Submodule K (Derivation k K K)) :
    IntermediateField k K where
  carrier := {x | ∀ d : P, d.1 x = 0}
  add_mem' hx hy d := by rw [map_add, hx d, hy d, add_zero]
  mul_mem' hx hy d := by rw [Derivation.leibniz, hx d, hy d]; simp
  algebraMap_mem' x d := by simp
  inv_mem' x hx d := by rw [Derivation.leibniz_inv, hx d]; simp
public def Involutive (P : Submodule K (Derivation k K K)) : Prop :=
  ∀ d e : P, ⁅d.1, e.1⁆ ∈ P
section Multi
variable [Finite ι] {E : Type} [AddCommGroup E] [Module K E]
public lemma exists_on_generators (m : MultilinearMap K (fun _ : ι ↦ E) K)
    (s : ι → Set E) (x : ι → E) (hx : ∀ i, x i ∈ Submodule.span K (s i))
    (h : m x ≠ 0) : ∃ y : ι → E, (∀ i, y i ∈ s i) ∧ m y ≠ 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι, ∃ y : ι → E, (∀ i ∈ S, y i ∈ s i) ∧
      (∀ i ∉ S, y i = x i) ∧ m y ≠ 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, h⟩
  | @insert i S hi ih =>
    obtain ⟨y, hy, hy', h⟩ := ih
    obtain ⟨z, hz, h⟩ : ∃ z ∈ s i, m (update y i z) ≠ 0 := by
      by_contra! bad
      have mem := Submodule.span_le (p := LinearMap.ker (m.toLinearMap y i)) |>.mpr
        (show s i ⊆ _ from fun z hz ↦ bad z hz)
      exact h (by simpa [← hy' i hi] using show m (update y i (x i)) = 0 from mem (hx i))
    refine ⟨_, ?_, ?_, h⟩ <;> intro j hj <;> by_cases hj' : j = i <;> simp_all [update_of_ne]
end Multi
variable (P)
public def row (f : ι → K) : List P → ι → K
| [] => f
| d :: l => fun i ↦ d.val (row f l i)
variable (f : ι → K)
private def lower (n : ℕ) :=
  Submodule.span K {x | ∃ l, x = row P f l ∧ l.length < n}
private lemma row_lower (l : List P) {n} (h : l.length < n) :
    row P f l ∈ lower P f n := Submodule.subset_span ⟨l, rfl, h⟩
private lemma lower_mono : Monotone (lower P f) := by
  intro n m h
  refine Submodule.span_mono ?_
  rintro _ ⟨l, rfl, hl⟩
  exact ⟨l, rfl, hl.trans_le h⟩
private lemma diff_lower (d : P) {n : ℕ} {x : ι → K} (hx : x ∈ lower P f n) :
    (fun i ↦ d.val (x i)) ∈ lower P f (n+1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl, hl⟩ := h
    exact row_lower P f (d :: l) (by simpa using hl)
  | zero => simp only [Pi.zero_apply, map_zero]; exact (lower P f _).zero_mem
  | add _ _ _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem hx hy
  | smul a x h hx =>
    have hy := Submodule.smul_mem (lower P f _) (d.val a) (lower_mono P f n.le_succ h)
    convert! add_mem (Submodule.smul_mem _ a hx) hy using 1
    ext; simp [Derivation.leibniz, mul_comm]
private lemma push (d : P) {n : ℕ} (a : K) {x y : ι → K}
    (hy : y ∈ lower P f (n+1)) (h : x - a • y ∈ lower P f n) :
    (fun i ↦ d.val (x i)) - a • (fun i ↦ d.val (y i)) ∈ lower P f (n+1) := by
  convert! add_mem (diff_lower P f d h) (Submodule.smul_mem _ (d.val a) hy) using 1
  ext; simp [Derivation.leibniz]; ring
private lemma row_smul_fun (a : K) (l : List P) :
    row P (a • f) l - a • row P f l ∈ lower P f l.length := by
  induction l with
  | nil => simp [row]
  | cons d l ih => exact push P f d a (row_lower P f l (Nat.lt_succ_self _)) ih
private lemma row_add (l r : List P) (x y : P) :
    row P f (l ++ (x+y) :: r) = row P f (l ++ x :: r) + row P f (l ++ y :: r) := by
  induction l with
  | nil => ext; simp [row]
  | cons d l ih => ext; simp [row, ih]
private lemma row_smul_dir (l r : List P) (a : K) (x : P) :
    row P f (l ++ (a • x) :: r) - a • row P f (l ++ x :: r) ∈
      lower P f (l ++ x :: r).length := by
  induction l with
  | nil =>
    simp only [List.nil_append, row]
    convert! (lower P f _).zero_mem using 1
    ext; simp
  | cons d l ih => exact push P f d a (row_lower P f _ (Nat.lt_succ_self _)) ih
private lemma row_perm (hP : Involutive P) {l r : List P} (h : l.Perm r) :
    row P f l - row P f r ∈ lower P f l.length := by
  induction h with
  | nil => simp
  | cons d h ih =>
    convert! diff_lower P f d ih using 1
    ext; simp [row]
  | swap x y l =>
    let b : P := ⟨_, hP y x⟩
    convert! row_lower P f (b :: l) (show (b :: l).length < (y :: x :: l).length by simp) using 1
  | trans h _ ih ij =>
    rw [← h.length_eq] at ij
    simpa only [sub_add_sub_cancel] using add_mem ih ij
variable [Fintype ι] [DecidableEq ι]
private abbrev det : MultilinearMap K (fun _ : ι ↦ ι → K) K :=
  Matrix.detRowAlternating.toMultilinearMap
public def wr (w : ι → List P) : K :=
  (Matrix.of fun i ↦ row P f (w i)).det
private def Vanish (n : ℕ) : Prop :=
  ∀ w : ι → List P, (∑ i, (w i).length) < n → wr P f w = 0
private lemma det_zero (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (j : ι) (hj : x j ∈ lower P f (n j)) :
    det x = 0 := by
  by_contra hn
  let m i := if i = j then n i else n i + 1
  have hx' (i) : x i ∈ lower P f (m i) := by
    by_cases he : i = j
    · simpa [m, he] using hj
    · simpa [m, he] using hx i
  obtain ⟨y, hy, hn⟩ := exists_on_generators det _ x hx' hn
  choose w hw hl using hy
  apply hn
  rw [funext hw]
  apply h
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, by simpa [m] using hl j⟩
  intro i _
  have := hl i
  unfold m at this
  split at this <;> omega
private lemma det_congr (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x y : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (hy : ∀ i, y i - x i ∈ lower P f (n i)) :
    det y = det x := by
  rw [← sub_add_cancel y x, MultilinearMap.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    refine det_zero P f n h ?_ j (by simpa [hj] using hy j)
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using lower_mono P f (Nat.le_succ _) (hy i)
    · simpa [hi] using hx i
  · simp
private lemma split_word {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    ∃ l r, ∀ x, List.ofFn (update v i x) = l ++ x :: r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun i ↦ v i.succ), fun x ↦ by simp [List.ofFn_succ]⟩
    | succ i =>
      obtain ⟨l, r, hr⟩ := ih (fun i ↦ v i.succ) i
      refine ⟨v 0 :: l, r, fun x ↦ ?_⟩
      rw [List.ofFn_succ, List.cons_append, ← hr]
      have : (fun j ↦ update v i.succ x j.succ) = update (fun i ↦ v i.succ) i x := by
        ext j
        by_cases e : j = i
        · simp [e]
        · simp [update_of_ne, e]
      rw [this]
      simp [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
section
variable (n : ι → ℕ)
private def rows (v : (Σ i, Fin (n i)) → P) (i : ι) : ι → K :=
  row P f (List.ofFn (fun j ↦ v ⟨i, j⟩))
omit [Fintype ι] in
private lemma rows_update (v : (Σ i, Fin (n i)) → P) (j : Σ i, Fin (n i)) (x : P) :
    rows P f n (update v j x) = update (rows P f n v) j.1
      (row P f (List.ofFn (update (fun t ↦ v ⟨j.1, t⟩) j.2 x))) := by
  unfold rows
  funext i
  by_cases h : i = j.1
  · subst i
    rw [update_self]
    congr 2
    funext k
    cases j
    simp [update_apply]
  · rw [update_of_ne h]
    congr 2
    funext k
    exact update_of_ne (fun e ↦ h (congrArg Sigma.fst e)) _ _
private def tensor (h : Vanish P f (∑ i, n i)) :
    MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K := .mk'
  (fun v ↦ det (rows P f n v))
  (by
    intro v j x y
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    simp only [rows_update, hl, row_add, MultilinearMap.map_update_add])
  (by
    intro v j a x
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    have hlen : (l ++ x :: r).length = n j.1 := by rw [← hl, List.length_ofFn]
    rw [rows_update, rows_update, hl, hl, ← det.map_update_smul]
    apply det_congr P f n h
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self]
        exact Submodule.smul_mem _ _ (row_lower _ _ _ (by rw [hlen]; omega))
      · rw [update_of_ne hi]
        exact row_lower _ _ _ (by simp)
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self, update_self]
        rw [← hlen]
        exact row_smul_dir P f l r a x
      · rw [update_of_ne hi, update_of_ne hi, sub_self]
        exact Submodule.zero_mem _)
end
private lemma independent (hf : LinearIndependent (constants P) f)
    (s : Finset ι) (c : ι → K) (hc : ∀ i ∉ s, c i = 0)
    (h : ∀ l, ∑ i, c i * row P f l i = 0) : ∀ i, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with | _ s ih =>
  intro i
  by_contra hi
  have hi' : i ∈ s := by_contra fun he ↦ hi (hc i he)
  let b j := (c i)⁻¹ * c j
  have bi : b i = 1 := inv_mul_cancel₀ hi
  have hb l : ∑ j, b j * row P f l j = 0 := by
    simp [b, mul_assoc, ← Finset.mul_sum, h]
  have db (d : P) : ∀ j, d.val (b j) = 0 := by
    apply ih _ (Finset.erase_ssubset hi')
    · intro j hj
      by_cases he : j = i
      · simp [he, bi]
      · have : j ∉ s := by simpa [he] using hj
        simp [b, hc j this]
    · intro l
      have := congrArg (d.val ·) (hb l)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero,
        Finset.sum_add_distrib] at this
      change (∑ x, b x * row P f (d :: l) x) + _ = 0 at this
      rw [hb (d :: l), zero_add] at this
      simpa [mul_comm] using this
  let v (j) : constants P := ⟨b j, fun d ↦ db d j⟩
  have he : b i = 0 :=
    congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hf) v (hb []) i)
  exact one_ne_zero (bi.symm.trans he)
public lemma exists_wr (hf : LinearIndependent (constants P) f) : ∃ w, wr P f w ≠ 0 := by
  have hs : Submodule.span K (Set.range (row P f)) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine le_bot_iff.mp ?_
    intro v hv
    let c i := v (Pi.basisFun K ι i)
    have eq (x : ι → K) : ∑ i, c i * x i = v x := by
      have := congrArg (v ·) ((Pi.basisFun K ι).sum_repr x)
      simpa [map_sum, c, mul_comm] using this
    have hc : ∀ i, c i = 0 := by
      apply independent P f hf Finset.univ c (by simp)
      intro l
      rw [eq]
      exact Submodule.mem_dualAnnihilator _ |>.mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [Submodule.mem_bot]
    ext x
    simp [← eq, hc]
  let x := (1 : Matrix ι ι K)
  have hx : det x ≠ 0 := show x.det ≠ 0 by simp [x]
  obtain ⟨y, hy, hn⟩ := exists_on_generators det (fun _ ↦ Set.range (row P f)) x (by simp [hs]) hx
  choose w hw using hy
  exact ⟨w, by rwa [← funext hw] at hn⟩
private lemma no_perm (hP : Involutive P) (w : ι → List P)
    (h : Vanish P f (∑ i, (w i).length)) (hn : wr P f w ≠ 0)
    (i j : ι) (hp : (w i).Perm (w j)) : i = j := by
  by_contra hij
  apply hn
  let x := row P f ∘ w
  change det x = 0
  calc
    _ = det (update x i (x j)) := by
      symm
      refine det_congr P f _ h (fun m ↦ row_lower _ _ _ (by exact Nat.lt_succ_self _)) ?_
      intro m
      by_cases hm : m = i
      · rw [hm, update_self, hp.length_eq]
        exact row_perm P f hP hp.symm
      · rw [update_of_ne hm, sub_self]
        exact Submodule.zero_mem _
    _ = 0 := Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [Ne.symm hij]) hij
private lemma count_low [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card {i // n i < m} ≤ m ^ finrank K P := by
  let b := Module.finBasis K P
  obtain ⟨y, hy, hny⟩ := exists_on_generators (tensor P f n h) (fun _ ↦ Set.range b) v
    (fun i ↦ by rw [b.span_eq]; trivial) hn
  choose c hc using hy
  rw [← funext hc] at hny
  let words i := List.ofFn fun t ↦ c ⟨i, t⟩
  let w i := List.ofFn fun t ↦ b (c ⟨i, t⟩)
  let labels (i : {i // n i < m}) (r : Fin (finrank K P)) : Fin m :=
    ⟨(words i.val).count r, lt_of_le_of_lt List.count_le_length (by simpa [words] using i.property)⟩
  have : Injective labels := by
    intro i j he
    refine Subtype.ext (no_perm P f hP w (by simpa [w] using h) hny _ _ ?_)
    have hp : (words i.val).Perm (words j.val) :=
      List.perm_iff_count.mpr fun r ↦ congrArg Fin.val (congrFun he r)
    simpa [words, w, Function.comp_def] using hp.map b
  simpa using Fintype.card_le_of_injective labels this
private lemma wr_smul (w : ι → List P) (h : Vanish P f (∑ i, (w i).length)) (a : K) :
    wr P (a • f) w = a ^ Fintype.card ι * wr P f w := by
  calc
    _ = det (fun i ↦ a • row P f (w i)) := by
      refine det_congr P f _ h ?_ (fun i ↦ row_smul_fun P f a (w i))
      intro i
      exact Submodule.smul_mem _ _ (row_lower _ _ _ (Nat.lt_succ_self _))
    _ = _ := Matrix.det_smul _ _
private lemma count_total [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m := by
  have hlo := count_low P f hP n h v hn m
  calc
    _ = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, (n i + if n i < m then m else 0) :=
      Finset.sum_le_sum fun i _ ↦ by split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        ← Fintype.card_subtype]
      exact Nat.add_le_add (by simp [Fintype.card_sigma]) (Nat.mul_le_mul_right m hlo)
public theorem exists_tensor [FiniteDimensional K P] (hP : Involutive P)
    (hf : LinearIndependent (constants P) f) :
    ∃ (n : ι → ℕ) (t : MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K),
      (∃ v, t v ≠ 0) ∧
      (∀ m, Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m) ∧
      ∀ a : K, ∀ v, a ^ Fintype.card ι * t v =
        wr P (a • f) (fun i ↦ List.ofFn fun j ↦ v ⟨i, j⟩) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_wr P f hf
  have hex : ∃ d, ∃ w, wr P f w ≠ 0 ∧ (∑ i, (w i).length) = d := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hw'⟩ := Nat.find_spec hex
  let n i := (w i).length
  have hv : Vanish P f (∑ i, n i) := by
    unfold n
    rw [hw']
    intro w hlo
    by_contra hn
    exact Nat.find_min hex hlo ⟨w, hn, rfl⟩
  let v (s : Σ i, Fin (n i)) := (w s.1).get s.2
  have hn : tensor P f n hv v ≠ 0 := by
    change wr P f (fun i ↦ List.ofFn (w i).get) ≠ 0
    simpa only [List.ofFn_get]
  refine ⟨_, _, ⟨_, hn⟩, count_total P f hP n hv v hn, fun a v ↦ ?_⟩
  exact (wr_smul P f _ (by simpa using hv) a).symm
end OAI.NumberTheory.Vojta.Geometry.Foliation
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.UnitBall
section
open Filter Topology
namespace OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, Module K (E i)] {p : ∀ i, UltrametricSeminorm v (E i)}
public lemma multilinear_bound (hs : ∀ i, (p i).Strict)
    {F : Type} [AddCommGroup F] [Module K F] (q : F → ℝ)
    (hz : q 0 = 0) (hsq : ∀ a : K, ∀ y, q (a • y) = v a * q y)
    (t : MultilinearMap K E F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → q (t x) ≤ C)
    (x) : q (t x) ≤ C * ∏ i, p i (x i) := by
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    rw [t.map_coord_zero i hi, hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ (p i).nonneg _)
  push Not at he
  have ht : Tendsto (fun c ↦ C * ∏ i, c * p i (x i))
      (𝓝[>] (1 : ℝ)) (𝓝 (C * ∏ i, p i (x i))) := by
    have : Continuous (fun c ↦ C * ∏ i, c * p i (x i)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      fun_prop
    simpa only [one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1) (this.tendsto 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  choose a ha hb using fun i ↦ hs i _ (he i) c hc
  have pa i : 0 < v (a i) := by nlinarith [ha i, hb i]
  have hb' : q (t x) ≤ (∏ i, v (a i)) * C := by
    rw [← inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ pa i),
      ← map_prod, ← map_inv₀, ← Finset.prod_inv_distrib, ← hsq, ← t.map_smul_univ]
    refine h _ (fun i ↦ ?_)
    rw [UltrametricSeminorm.smul, map_inv₀, inv_mul_le_iff₀ (pa i), mul_one]
    exact ha i
  refine hb'.trans ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ ↦ (pa i).le)
    (fun i _ ↦ (hb i).le)) hC
public lemma multilinear_bound_scalar (hs : ∀ i, (p i).Strict)
    (t : MultilinearMap K E K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → v (t x) ≤ C)
    (x) : v (t x) ≤ C * ∏ i, p i (x i) :=
  multilinear_bound hs v (map_zero _) (map_mul _) t C hC h x
end OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
end

-- OAI.NumberTheory.Transcendence.Fields.Disjoint
section
section
noncomputable section
universe u
namespace IntermediateField
open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}
public def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x
theorem AlgebraicDisjoint.ai (h : A.AlgebraicDisjoint B) (ha : AlgebraicIndependent F a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent B a :=
  (h ha.coe_range (by rintro ⟨_, i, rfl⟩; exact hm i)).comp (Set.rangeFactorization a)
    (fun _ _ e => ha.injective (congrArg Subtype.val e))
theorem AlgebraicDisjoint.mono (h : A.AlgebraicDisjoint B) (hK : K ≤ A) (hL : L ≤ B) :
    K.AlgebraicDisjoint L :=
  fun _ _ ha hm => (h ha (fun i => hK (hm i))).mono_base hL
theorem LinearDisjoint.li (h : A.LinearDisjoint B) (ha : LinearIndependent F a)
    (hm : ∀ i, a i ∈ A) : LinearIndependent B a :=
  h.linearIndependent_left (a := fun i => ⟨_, hm i⟩)
    (LinearIndependent.of_comp A.val.toLinearMap ha)
open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)
theorem LinearDisjoint.algebraicDisjoint (h : A.LinearDisjoint B) : A.AlgebraicDisjoint B := by
  intro I x hx hm
  rw [ai_iff_li_monomials] at hx ⊢
  refine h.li hx fun m => ?_
  exact prod_mem fun i _ => pow_mem (hm i) _
section
variable [CharZero E]
theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩
namespace AlgebraicDisjoint
theorem symm (h : A.AlgebraicDisjoint B) : B.AlgebraicDisjoint A :=
  algebraicDisjoint_iff.mpr (algebraicDisjoint_iff.mp h).symm
theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h
theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))
theorem of_ai_adjoin (ha : AlgebraicIndependent B a) :
    (IntermediateField.adjoin F (range a)).AlgebraicDisjoint B :=
  of_ai ha (le_acl _)
theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]
theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))
theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j
theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2
theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _
end AlgebraicDisjoint
theorem linearDisjoint_iff_algPart :
    A.LinearDisjoint B ↔ A.AlgebraicDisjoint B ∧
      (A ⊓ algebraicClosure F E).LinearDisjoint ↥(B ⊓ algebraicClosure F E) :=
  ⟨fun h => ⟨h.algebraicDisjoint, h.of_le inf_le_left inf_le_left⟩, fun ⟨h, h'⟩ =>
    h.ld_of_ld_alg ((h.symm.mono inf_le_left le_rfl).ld_of_ld_alg h'.symm).symm⟩
theorem ad_iff_ld [IsAlgClosed F] : A.AlgebraicDisjoint B ↔ A.LinearDisjoint B :=
  ⟨AlgebraicDisjoint.linearDisjoint, LinearDisjoint.algebraicDisjoint⟩
theorem LinearDisjoint.acl [IsAlgClosed F] (h : A.LinearDisjoint B) :
    A.acl.LinearDisjoint B.acl :=
  h.algebraicDisjoint.acl.linearDisjoint
end
public def supOver (K A : IntermediateField F E) : IntermediateField K E :=
  extendScalars (show K ≤ K ⊔ A from le_sup_left)
theorem supOver_eq (K A : IntermediateField F E) :
    supOver K A = adjoin K (A : Set E) := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ K.adjoinSet _
  rw [adjoinSet_coe]
theorem supOver_of_le (h : K ≤ A) : supOver K A = extendScalars h := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ A
  rw [sup_of_le_right h]
public def RelAD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).AlgebraicDisjoint (supOver K B)
public def RelLD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).LinearDisjoint (supOver K B)
theorem RelLD.symm (h : RelLD K A B) : RelLD K B A :=
  LinearDisjoint.symm h
theorem RelLD.li (h : RelLD K A B) (ha : LinearIndependent K a)
    (hm : ∀ i, a i ∈ K ⊔ A) : LinearIndependent ↥(K ⊔ B) a :=
  LinearDisjoint.li (B := supOver K B) h ha hm
theorem RelLD.ad (h : RelLD K A B) : RelAD K A B :=
  LinearDisjoint.algebraicDisjoint h
variable [CharZero E]
theorem RelAD.ld [IsAlgClosed K] (h : RelAD K A B) : RelLD K A B :=
  AlgebraicDisjoint.linearDisjoint h
theorem relAD_iff_dSpan :
    RelAD K A B ↔ Disjoint (dSpan K (A : Set E)) (dSpan K (B : Set E)) := by
  rw [RelAD, algebraicDisjoint_iff, supOver_eq, supOver_eq, dSpan_adjoin, dSpan_adjoin]
namespace RelAD
theorem symm (h : RelAD K A B) : RelAD K B A :=
  AlgebraicDisjoint.symm h
theorem ai' (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ (K ⊔ A).acl) : AlgebraicIndependent ↥(K ⊔ B) a := by
  change AlgebraicIndependent (supOver K B) _
  have h' := AlgebraicDisjoint.acl h
  apply ai_acl_iff.mp
  exact h'.ai ha hm
theorem ai (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent ↥(K ⊔ B) a :=
  h.ai' ha fun i => (le_sup_right.trans (le_acl _)) (hm i)
theorem of_ai (ha : AlgebraicIndependent ↥(K ⊔ B) a)
    (hm : A ≤ (K.adjoinSet (range a)).acl) : RelAD K A B := by
  change AlgebraicIndependent (supOver K B) _ at ha
  apply AlgebraicDisjoint.of_ai ha
  rw [supOver_eq]
  exact adjoin_le_iff.mpr hm
theorem mk (h : ∀ {I : Type u} {x : I → E}, AlgebraicIndependent K x →
    (∀ i, x i ∈ A) → AlgebraicIndependent ↥(K ⊔ B) x) : RelAD K A B := by
  obtain ⟨_, _, hi, hm, hs, _⟩ := exists_rel_basis K A
  exact of_ai (h hi hm) hs
theorem contract (h : RelAD K A B) (hK : K ≤ L.acl)
    (hB : L ⊔ C ≤ (K ⊔ B).acl) : RelAD L A C :=
  mk fun ha hm => (ai_acl_iff.mpr (h.ai ((ai_acl_iff.mpr ha).mono_base hK) hm)).mono_base hB
theorem mono_right (h : RelAD K A B) (hC : C ≤ (K ⊔ B).acl) : RelAD K A C :=
  h.contract K.le_acl (sup_le (le_sup_left.trans (le_acl _)) hC)
theorem mono' (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ (K ⊔ A).acl) (hB : B' ≤ (K ⊔ B).acl) : RelAD K A' B' :=
  ((h.mono_right hB).symm.mono_right hA).symm
theorem mono (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ A) (hB : B' ≤ B) : RelAD K A' B' :=
  h.mono' (hA.trans (le_sup_right.trans (le_acl _)))
    (hB.trans (le_sup_right.trans (le_acl _)))
theorem sup_iff : RelAD K A (B ⊔ C) ↔ RelAD K A B ∧ RelAD (K ⊔ B) A C := by
  refine ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.contract ?_ ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · exact le_sup_left.trans (le_acl _)
  · rw [sup_assoc]; exact le_acl _
  · refine mk fun ha hm => ?_
    rw [← sup_assoc]
    exact h'.ai (h.ai ha hm) hm
theorem of_le (h : B ≤ K.acl) : RelAD K A B :=
  mk fun ha _ => (ai_acl_iff.mpr ha).mono_base (sup_le K.le_acl h)
theorem inf_le (h : RelAD K A B) : (K ⊔ A).acl ⊓ (K ⊔ B).acl ≤ K.acl := by
  rintro x ⟨hx, hx'⟩
  rw [mem_acl]
  by_contra hn
  have hx0 : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hn
  exact algebraicIndependent_unique_type_iff.mp (h.ai' hx0 (fun _ => hx)) (mem_acl.mp hx')
theorem degree (h : RelAD K A B) : (K ⊔ B).relDegree A = K.relDegree A := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he]
  exact relDegree_of_basis (h.ai hi hm)
    (fun i => (le_sup_right.trans (le_acl _)) (hm i))
    (hs.trans (acl_mono (adjoinSet_mono le_sup_left subset_rfl)))
theorem of_degree (h : K.relDegree A ≤ (K ⊔ B).relDegree A) (fin : K.relDegree A < ℵ₀) :
    RelAD K A B := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he] at fin h
  have := mk_lt_aleph0_iff.mp fin
  exact of_ai (ai_of_le_relDegree (h.trans (relDegree_le
    (hs.trans (acl_mono ((adjoinSet_mono le_sup_left subset_rfl).trans le_sup_right)))))) hs
end RelAD
theorem relAD_bot : RelAD ⊥ A B ↔ A.AlgebraicDisjoint B := by
  constructor
  · intro h I a ha hm
    rw [← bot_sup_eq B]
    exact h.ai (ai_bot.mpr ha) hm
  · intro h
    refine RelAD.mk fun ha hm => ?_
    rw [bot_sup_eq]
    exact h (ai_bot.mp ha) hm
theorem relAD_iSup {I : Type*} [Nonempty I] {B : I → IntermediateField F E}
    (hB : Directed (· ≤ ·) B) :
    RelAD K A (iSup B) ↔ ∀ i, RelAD K A (B i) := by
  refine ⟨fun h i => h.mono le_rfl (le_iSup ..), fun h => RelAD.mk fun ha hm => ?_⟩
  rw [sup_iSup, ai_iSup]
  · exact fun i => (h i).ai ha hm
  intro i j
  obtain ⟨k, hi, hj⟩ := hB i j
  exact ⟨k, sup_le_sup le_rfl hi, sup_le_sup le_rfl hj⟩
theorem relAD_map {E' : Type*} [Field E'] [Algebra F E'] (f : E →ₐ[F] E') :
    RelAD (K.map f) (A.map f) (B.map f) ↔ RelAD K A B := by
  have : CharZero E' := ⟨fun _ _ h =>
    (Nat.cast_injective (R := E)) (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  constructor
  · intro h
    refine RelAD.mk fun ha hm => (ai_map_iff f).mp ?_
    rw [map_sup]
    exact h.ai ((ai_map_iff f).mpr ha) fun i => ⟨_, hm i, rfl⟩
  · intro h
    apply RelAD.mk
    intro I a ha hm
    choose x hx he using hm
    have he' : f ∘ x = a := funext he
    subst a
    rw [← map_sup]
    exact (ai_map_iff f).mpr (h.ai ((ai_map_iff f).mp ha) hx)
end IntermediateField
namespace MvPolynomial
theorem exists_basisExpansion {R S ι J : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis J R S) (p : MvPolynomial ι S) :
    ∃ (t : Finset J) (q : J → MvPolynomial ι R),
      p = ∑ j ∈ t, map (algebraMap R S) (q j) * C (b j) := by
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι S) :=
    (map (algebraMap R S)).toAlgebra
  let U := Submodule.span (MvPolynomial ι R)
    (Set.range (fun j => C (b j) : J → MvPolynomial ι S))
  have hp : p ∈ U := by
    induction p using induction_on with
    | C x =>
      have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← map_C]
        exact U.smul_mem (C r) hx
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      rw [mul_comm, ← map_X (algebraMap R S)]
      exact U.smul_mem (X i) hp
  obtain ⟨q, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨q.support, q, h.symm⟩
end MvPolynomial
namespace IntermediateField
open MvPolynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : IntermediateField F E} {ι : Type*} {a : ι → E}
theorem LinearDisjoint.ker_aeval {L : Type*} [Field L] [Algebra F L] [Algebra L E]
    [IsScalarTower F L E] (h : A.LinearDisjoint L) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := L) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (algebraMap F L)) := by
  let b := Module.Free.chooseBasis F L
  have he (p : MvPolynomial ι F) : aeval a p ∈ A := by
    let x : ι → A := fun i => ⟨_, hm i⟩
    change aeval (algebraMap A E ∘ x) p ∈ A
    rw [aeval_algebraMap_apply]
    exact (aeval x p).2
  apply le_antisymm
  · intro p hp
    obtain ⟨t, q, rfl⟩ := exists_basisExpansion b p
    simp only [RingHom.mem_ker, map_sum, map_mul, aeval_map_algebraMap, aeval_C] at hp
    have hq := linearIndependent_iff'.mp (h.linearIndependent_right' b.linearIndependent) t
      (fun j => ⟨_, he (q j)⟩) hp
    refine sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact congrArg Subtype.val (hq j hj)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hp
theorem RelLD.ld {K B : IntermediateField F E} (h : RelLD K A B)
    {A' B' : IntermediateField K E} (hA : A' ≤ supOver K A) (hB : B' ≤ supOver K B) :
    A'.LinearDisjoint B' :=
  LinearDisjoint.of_le h hA hB
theorem RelLD.ker_aeval {K B : IntermediateField F E}
    (h : RelLD K A B) (hK : K ≤ B) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := B) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (inclusion hK).toRingHom) := by
  have hp := h.ld le_rfl (supOver_of_le hK).ge
  exact hp.ker_aeval (a := a) (fun i => (show A ≤ K ⊔ A from le_sup_right) (hm i))
end IntermediateField
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.AlgebraicityCriterion
section
open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))
public def HasFirst : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → K), AlgebraicIndependent k x ∧
    ∀ D : Derivation k K K, D ∈ P ↔ ∀ i, D (x i) = 0
private lemma select {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {X : Type} (l : X → Dual K E) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X),
      (∀ u : I → K, ∃ e, ∀ i, l (x i) e = u i) ∧
      (∀ e : E, (∀ i, l (x i) e = 0) → ∀ z, l z e = 0) := by
  obtain ⟨s, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range l)
  let := hind.finite
  choose x hx using fun i : s ↦ hsub i.2
  refine ⟨s, Fintype.ofFinite _, x, ?_, ?_⟩
  · intro u
    obtain ⟨f, hf⟩ := Fields.exists_linearMap hind u
    obtain ⟨e, rfl⟩ := (evalEquiv K E).surjective f
    exact ⟨e, fun i ↦ by rw [hx]; exact hf i⟩
  · intro e he z
    have le : Submodule.span K (Set.range l) ≤ LinearMap.ker (evalEquiv K E e) := by
      rw [← hspan, Submodule.span_le]
      intro f hf
      change f e = 0
      simpa only [hx] using he ⟨f, hf⟩
    exact le (Submodule.subset_span ⟨z, rfl⟩)
private lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩
  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))
private lemma independent_pow {I : Type} [Fintype I] {x : I → K}
    (hx : AlgebraicIndependent k x) (d : ℕ) :
    LinearIndependent k (fun e : I → Fin d ↦ ∏ i, x i ^ (e i).val) := by
  let f (e : I → Fin d) := Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val)
  have hf : Injective f :=
    fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have := (IntermediateField.ai_iff_li_monomials.mp hx).comp f hf
  convert! this using 1
  ext e
  simp [f, Finsupp.prod_fintype]
private lemma det_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) (hA : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    (hv.apply_intCast_le_one)).trans
    (Finset.prod_le_one (fun _ _ ↦ v.nonneg _) (fun _ _ ↦ hA _ _))
private lemma wr_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1)
    (w : ι → List P)
    (hw : ∀ i, ∀ d ∈ w i, ∀ z, v z ≤ 1 → v (d.val z) ≤ 1) :
    v (wr P f w) ≤ 1 := by
  refine det_le hv _ (fun i j ↦ ?_)
  change v (row P f (w i) j) ≤ 1
  specialize hw i
  generalize w i = l at *
  induction l with
  | nil => exact hf j
  | cons d l ih =>
    exact hw d (List.mem_cons_self ..) _ (ih (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)))
private lemma clear {I : Type} [Fintype I] (x : I → K) (d : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ b : K, 0 < v b ∧ v b ≤ Real.exp (d * ∑ i, |Real.log (v (x i))|) ∧
      ∀ e : I → Fin d, v (∏ i, x i ^ (e i).val) ≤ v b := by
  let y (i) := if 1 ≤ v (x i) then x i else 1
  have hy (i) : v (y i) = max (v (x i)) 1 := by
    by_cases h : 1 ≤ v (x i)
    · simp [y, h]
    · simp [y, h, le_of_not_ge h]
  refine ⟨∏ i, y i ^ d, ?_, ?_, ?_⟩
  · simp only [map_prod, map_pow, hy]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  · simp only [map_prod, map_pow, hy, Finset.mul_sum, Real.exp_sum, Real.exp_nat_mul]
    apply Finset.prod_le_prod
    · exact fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    intro i _
    apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
    refine max_le ?_ (Real.one_le_exp (abs_nonneg _))
    rcases (v.nonneg (x i)).eq_or_lt with h|h
    · exact h ▸ Real.exp_nonneg _
    exact (Real.exp_log h).symm.trans_le (Real.exp_le_exp.mpr (le_abs_self _))
  · intro e
    simp only [map_prod, map_pow, hy]
    exact Finset.prod_le_prod (fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      fun i _ ↦ (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (e i).isLt.le)
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]
public lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap K (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ
  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w
    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this
end OAI.NumberTheory.Vojta.Geometry.Foliation
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.Determinant
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
namespace UltrametricSeminorm
lemma nonarch (p : UltrametricSeminorm v E) : IsNonarchimedean p := p.add_le
lemma neg (p : UltrametricSeminorm v E) (x : E) : p (-x) = p x := by
  rw [← neg_one_smul K x, p.smul, AbsoluteValue.map_neg, map_one, one_mul]
lemma sub_le (p : UltrametricSeminorm v E) (x y : E) : p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, p.neg] using p.add_le x (-y)
lemma sum_le (p : UltrametricSeminorm v E) {s : Finset ι} {x : ι → E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, p (x i) ≤ r) : p (∑ i ∈ s, x i) ≤ r := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simpa [hs] using hr
  · exact (p.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma comp_apply (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) (y) : p.comp f y = p (f y) := rfl
variable [Fintype ι]
lemma det_def [d : DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x = ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i) := by
  have h : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst_vars
  rfl
lemma det_nonneg (p : UltrametricSeminorm v E) (x : ι → E) : 0 ≤ p.det x := by
  classical
  exact Real.iInf_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)
lemma det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x ≤ v (b.det x) * ∏ i, p (b i) := by
  rw [det_def]
  refine ciInf_le ?_ b
  refine ⟨0, ?_⟩
  rintro r ⟨b, rfl⟩
  exact mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)
lemma det_basis_le (p : UltrametricSeminorm v E) (b : Basis ι K E) :
    p.det b ≤ ∏ i, p (b i) := by
  classical
  simpa only [Basis.det_self, map_one, one_mul] using p.det_le b b
lemma det_eq [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x = v (b.det x) * p.det b := by
  rw [det_def, det_def, Real.mul_iInf_of_nonneg (v.nonneg _)]
  refine iInf_congr fun c => ?_
  have h : c.det x = c.det b * b.det x :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b c.det) x
  rw [h, map_mul, mul_comm (v (c.det b)), mul_assoc]
lemma det_le_prod (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x ≤ ∏ i, p (x i) := by
  classical
  have h : 0 ≤ ∏ i, p (x i) := Finset.prod_nonneg fun _ _ => p.nonneg _
  cases isEmpty_or_nonempty (Basis ι K E)
  · simpa [det_def] using h
  let b : Basis ι K E := Classical.ofNonempty
  by_cases hx : b.det x = 0
  · rw [p.det_eq x b, hx, map_zero, zero_mul]; exact h
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hx)
  simpa using p.det_basis_le (Basis.mk li sp.ge)
lemma det_reindex [Fintype κ] (p : UltrametricSeminorm v E) (x : κ → E) (e : ι ≃ κ) :
    p.det (x ∘ e) = p.det x := by
  classical
  let r : Basis ι K E ≃ Basis κ K E := {
    toFun := (·.reindex e)
    invFun := (·.reindex e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp only [r, Equiv.coe_fn_mk, Basis.det_reindex, Basis.reindex_apply]
  rw [e.symm.prod_comp (fun i => p (b i))]
lemma det_comp_equiv (p : UltrametricSeminorm v F) (e : E ≃ₗ[K] F) (x : ι → E) :
    (p.comp e.toLinearMap).det x = p.det (e ∘ x) := by
  classical
  let r : Basis ι K E ≃ Basis ι K F := {
    toFun := (·.map e)
    invFun := (·.map e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp [r, Basis.det_map, Function.comp_def, comp_apply]
lemma det_mono {p q : UltrametricSeminorm v E} (h : ∀ x, p x ≤ q x) (x : ι → E) :
    p.det x ≤ q.det x := by
  classical
  cases isEmpty_or_nonempty (Basis ι K E)
  · simp [det_def]
  conv_rhs => rw [det_def]
  exact le_ciInf fun b => (p.det_le x b).trans
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => p.nonneg _) (fun _ _ => h _)) (v.nonneg _))
lemma det_bound_matrix [DecidableEq ι] (hv : IsNonarchimedean v)
    (a : Matrix ι ι K) (r c : ι → ℝ) (h : ∀ i j, v (a i j) ≤ r i * c j) :
    v a.det ≤ (∏ i, r i) * ∏ j, c j := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : v (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [map_mul, h1, one_mul, map_prod, ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h ..)
lemma det_bound [DecidableEq ι] (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (f : ι → Module.Dual K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (f i x) ≤ r i * p x)
    (b : Basis ι K E) :
    v (Matrix.det (.of fun i j => f i (b j))) ≤ (∏ i, r i) * p.det b := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  rw [det_def, Real.mul_iInf_of_nonneg (Finset.prod_nonneg fun i _ => hr i)]
  refine le_ciInf fun c => ?_
  let A := Matrix.of (fun i j => f i (c j))
  have he : Matrix.of (fun i j => f i (b j)) = A * c.toMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Basis.toMatrix_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (f i) (c.sum_repr (b j)).symm
  rw [he, Matrix.det_mul, map_mul, ← Basis.det_apply, mul_comm (v A.det), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (det_bound_matrix hv A r _ (fun i j => h i (c j))) (v.nonneg _)
lemma det_lower (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (b.repr x i) ≤ r i * p x) :
    1 ≤ (∏ i, r i) * p.det b := by
  classical
  have hm : Matrix.of (fun i j => b.coord i (b j)) = (1 : Matrix ι ι K) := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hm, Matrix.det_one, map_one] using p.det_bound hv b.coord r hr h b
lemma Nondegenerate.exists_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : Module.Dual K E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, v (f x) ≤ C * p x := by
  obtain ⟨C, h⟩ := hp f
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.nonneg x))⟩
lemma Nondegenerate.det_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v)
    (b : Basis ι K E) : 0 < p.det b := by
  choose r hr h using fun i => hp.exists_pos (b.coord i)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (p.det_lower hv b r (fun i => (hr i).le) h)) (Finset.prod_nonneg fun _ _ => (hr _).le)
lemma Nondegenerate.pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) {x : E} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨C, hC, hf'⟩ := hp.exists_pos f
  exact pos_of_mul_pos_right ((v.pos hf).trans_le (hf' x)) hC.le
lemma Nondegenerate.comp {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (p.comp f).Nondegenerate := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro l
  obtain ⟨C, h⟩ := hp (l.comp g)
  refine ⟨C, fun x => ?_⟩
  have hl : g (f x) = x := DFunLike.congr_fun hg x
  simpa [hl, comp_apply] using h (f x)
lemma nd_of_lower (p : UltrametricSeminorm v E) (b : Basis ι K E)
    (h : ∀ i, ∃ C : ℝ, ∀ x, v (b.repr x i) ≤ C * p x) : p.Nondegenerate := by
  choose C hC using h
  intro f
  refine ⟨∑ i, v (f (b i)) * C i, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [Finset.sum_mul]
  apply (v.sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i x) (v.nonneg _)
lemma coord_det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (b : Basis ι K E) (x : E) (i : ι) :
    v (b.repr x i) * p.det b ≤ p x * ∏ j ∈ Finset.univ \ {i}, p (b j) := by
  rw [← OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, ← p.det_eq]
  refine (p.det_le_prod _).trans_eq ?_
  rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => p (b j)) (p x)]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
lemma nd_of_det_pos (p : UltrametricSeminorm v E) (b : Basis ι K E) (h : 0 < p.det b) : p.Nondegenerate := by
  classical
  refine p.nd_of_lower b fun i => ⟨(∏ j ∈ Finset.univ \ {i}, p (b j)) / p.det b,
    fun x => ?_⟩
  rw [mul_comm, ← mul_div_assoc]
  exact (le_div_iff₀ h).mpr (p.coord_det_le b x i)
lemma det_eq_prod (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (h : ∀ x i, v (b.repr x i) * p (b i) ≤ p x) :
    p.det b = ∏ i, p (b i) := by
  refine le_antisymm (p.det_basis_le b) ?_
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun i _ => p.nonneg (b i))).eq_or_lt with he|he
  · rw [← he]; exact p.det_nonneg _
  have hp i : 0 < p (b i) := lt_of_le_of_ne (p.nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp he.ne' i (Finset.mem_univ _)))
  have h' := p.det_lower hv b (fun i => (p (b i))⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) (fun i x =>
    (le_inv_mul_iff₀' (hp i)).mpr (h x i))
  rw [Finset.prod_inv_distrib] at h'
  simpa using (le_inv_mul_iff₀ he).mp h'
end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.QuotientSeminorm
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
open OAI.NumberTheory.Transcendence.Arith
namespace UltrametricSeminorm
public structure Spot (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  hv : IsNonarchimedean v
public instance : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True
lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch
lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩
public def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id
section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)
lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x
lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h
lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h
lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩
end
namespace Nondegenerate
variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp
lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound
lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε
variable [Fintype ι] [DecidableEq ι]
lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]
variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]
lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h
end Nondegenerate
end UltrametricSeminorm
public def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
namespace GloballyValuedField
lemma aemeasurable (G : GloballyValuedField K V) (x : K) : AEMeasurable (fun v => G.abs v x) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [Real.exp_log (AbsoluteValue.pos _ hx)] using (G.integrable x).aemeasurable.exp
lemma ae_int (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ n : ℤ, (n : K) ≠ 0 → G.abs v n = 1 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
  have h : 0 ≤ -(fun v => Real.log (G.abs v n)) := fun v =>
    neg_nonneg.mpr <| Real.log_nonpos ((G.abs v).nonneg _)
      ((G.nonarch v).apply_intCast_le_one)
  have h0 := (integral_eq_zero_iff_of_nonneg h (G.integrable n).neg).mp
    (by simp [integral_neg, G.prod_eq])
  filter_upwards [h0] with v hv
  apply Real.log_injOn_pos ((G.abs v).pos hn) (by simp)
  simpa using hv
lemma ae_rat [CharZero K] (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ r : ℚ, r ≠ 0 → G.abs v (r : K) = 1 := by
  filter_upwards [G.ae_int] with v hv r hr
  rw [Rat.cast_def, map_div₀]
  rw [hv _ (by exact_mod_cast Rat.num_ne_zero.mpr hr)]
  simpa using hv r.den (by exact_mod_cast Rat.den_ne_zero r)
lemma aemeasurable_of_countable (G : GloballyValuedField K V) {f : V → ℝ}
    (h : Countable K → AEMeasurable f G.μ) : AEMeasurable f G.μ := by
  rcases G.small with h'|h'
  · exact h h'
  · exact Measurable.aemeasurable (fun _ _ => h' _)
end GloballyValuedField
namespace AdelicMetric.Good
variable {m : AdelicMetric G E}
lemma comp (hm : m.Good) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (m.comp f).Good where
  measurable x := hm.measurable (f x)
  bounded x := hm.bounded (f x)
  lower l := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp g)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv x
    have hl : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [AdelicMetric.comp, UltrametricSeminorm.comp_apply, LinearMap.comp_apply, hl] using hv (f x)
lemma sub (hm : m.Good) (S : Submodule K E) : (m.sub S).Good :=
  hm.comp _ S.injective_subtype
lemma ae_nd [FiniteDimensional K E] (hm : m.Good) :
    ∀ᵐ v ∂G.μ, (m v).Nondegenerate := by
  let b := Module.finBasis K E
  choose r _ h using fun i => hm.lower (b.coord i)
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact (m v).nd_of_lower b fun i => ⟨_, hv i⟩
lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x
lemma integrable [FiniteDimensional K E] (hm : m.Good) (x : E) :
    Integrable (fun v => Real.log (m v x)) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨r, hr, h⟩ := hm.bounded x
  obtain ⟨s, hs, h'⟩ := hm.lower l
  refine integrable_of_le_of_le (hm.measurable x).log.aestronglyMeasurable ?_ ?_ hs.neg hr
  · filter_upwards [h', hm.ae_nd] with v hv hd
    apply (Real.le_log_iff_exp_le (hd.pos hx)).mpr
    simpa [hl, mul_comm, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] using hv x
  · filter_upwards [h, hm.ae_nd] with v hv hd
    exact (Real.log_le_iff_le_exp (hd.pos hx)).mpr hv
lemma aemeasurable_det [FiniteDimensional K E] [Fintype ι] (hm : m.Good)
    (x : ι → E) : AEMeasurable (fun v => (m v).det x) G.μ := by
  classical
  apply G.aemeasurable_of_countable
  intro h
  have : Countable E := (finBasis K E).equivFun.injective.countable
  have : Countable (Basis ι K E) :=
    Function.Injective.countable (f := fun b : Basis ι K E => (⇑b)) DFunLike.coe_injective
  simp only [UltrametricSeminorm.det_def]
  exact AEMeasurable.iInf fun b => (G.aemeasurable _).mul
    (Finset.aemeasurable_fun_prod _ fun i _ => hm.measurable _)
variable [FiniteDimensional K E] [Fintype ι]
lemma ae_det_pos (hm : m.Good) (b : Basis ι K E) :
    ∀ᵐ v ∂G.μ, 0 < (m v).det b := by
  filter_upwards [hm.ae_nd] with v hv
  exact hv.det_pos (G.nonarch v) b
lemma integrable_det (hm : m.Good) (b : Basis ι K E) :
    Integrable (fun v => Real.log ((m v).det b)) G.μ := by
  choose r hr h using fun i => hm.lower (b.coord i)
  have hi : Integrable (fun v => ∑ i, r i v) G.μ := integrable_finsetSum _ fun i _ => hr i
  have hj : Integrable (fun v => ∑ i, Real.log (m v (b i))) G.μ :=
    integrable_finsetSum _ fun _ _ => hm.integrable _
  refine integrable_of_le_of_le (hm.aemeasurable_det b).log.aestronglyMeasurable ?_ ?_ hi.neg hj
  · filter_upwards [ae_all_iff.mpr h, hm.ae_det_pos b] with v hv hd
    apply (Real.le_log_iff_exp_le hd).mpr
    rw [Pi.neg_apply, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
      Real.exp_sum]
    exact (m v).det_lower (G.nonarch v) b _ (fun _ => (Real.exp_pos _).le) hv
  · filter_upwards [hm.ae_nd, hm.ae_det_pos b] with v hv hd
    apply (Real.log_le_iff_le_exp hd).mpr
    exact ((m v).det_basis_le b).trans_eq (by simp [Real.exp_sum,
      Real.exp_log (hv.pos (b.ne_zero _))])
lemma deg_eq (hm : m.Good) (b : Basis ι K E) :
    m.deg = - ∫ v, Real.log ((m v).det b) ∂G.μ := by
  classical
  let c := finBasis K E
  let e := c.indexEquiv b
  let a := c.reindex e
  have hc (v) : (m v).det c = (m v).det a :=
    by simpa [a] using ((m v).det_reindex c e.symm).symm
  have h : (fun v => Real.log ((m v).det c)) =ᵐ[G.μ]
      fun v => Real.log (G.abs v (b.det a)) + Real.log ((m v).det b) := by
    filter_upwards [hm.ae_det_pos b] with v hv
    rw [hc, (m v).det_eq a b, Real.log_mul
      ((G.abs v).pos (b.isUnit_det a).ne_zero).ne' hv.ne']
  change - (∫ v, Real.log ((m v).det c) ∂G.μ) = _
  rw [integral_congr_ae h, integral_add (G.integrable _) (hm.integrable_det b), G.prod_eq,
    zero_add]
lemma deg_comp [FiniteDimensional K F] (hm : m.Good) (e : F ≃ₗ[K] E) :
    (m.comp e.toLinearMap).deg = m.deg := by
  let b := finBasis K F
  rw [hm.deg_eq (b.map e), AdelicMetric.deg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg Real.log
    ((m v).det_comp_equiv e b))
lemma deg_le {n : AdelicMetric G E} (hm : m.Good) (hn : n.Good)
    (h : ∀ᵐ v ∂G.μ, ∀ x, m v x ≤ n v x) : n.deg ≤ m.deg := by
  unfold AdelicMetric.deg
  apply neg_le_neg
  apply integral_mono_ae (hm.integrable_det _) (hn.integrable_det _)
  filter_upwards [h, hm.ae_det_pos (finBasis K E)] with v hv hd
  exact Real.log_le_log hd (UltrametricSeminorm.det_mono hv _)
lemma deg_eq_of_equiv [FiniteDimensional K F] {n : AdelicMetric G F}
    (hm : m.Good) (hn : n.Good) (e : E ≃ₗ[K] F)
    (h : ∀ᵐ v ∂G.μ, ∀ x, n v (e x) = m v x) :
    m.deg = n.deg := by
  rw [← hn.deg_comp e]
  refine le_antisymm ((hn.comp e.toLinearMap e.injective).deg_le hm ?_)
    (hm.deg_le (hn.comp e.toLinearMap e.injective) ?_)
  · filter_upwards [h] with v hv x
    exact (hv x).le
  · filter_upwards [h] with v hv x
    exact (hv x).ge
lemma deg_sub_top (hm : m.Good) : (m.sub ⊤).deg = m.deg :=
  hm.deg_comp (Submodule.topEquiv ..)
lemma deg_zero [Subsingleton E] (hm : m.Good) : m.deg = 0 := by
  have : IsEmpty (Fin (finrank K E)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let b := finBasis K E
  rw [hm.deg_eq b]
  have h (v) : (m v).det b = 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b (fun _ i => isEmptyElim i)]
    simp
  simp [h]
omit [FiniteDimensional K E] in
lemma deg_sub_bot (hm : m.Good) : (m.sub ⊥).deg = 0 := (hm.sub _).deg_zero
open OAI.NumberTheory.Transcendence.Arith
lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb
lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)
lemma deg_sub_quotient (hm : m.Good) (S : Submodule K E) :
    m.deg = (m.sub S).deg + (m.quotient S.mkQ S.mkQ_surjective).deg := by
  exact hm.deg_exact _ _ S.injective_subtype _ (fun x => by simp)
end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.MultilinearTarget
section
namespace OAI.NumberTheory.Vojta.Geometry
open MeasureTheory Module
variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
  {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
  {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]
  {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
public lemma SlopeInequality.spanning
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    (t : MultilinearMap K E F) (ht : Submodule.span K (Set.range t) = ⊤)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    finrank K F * ((∑ i, r i) - ∫ v, c v ∂G.μ) ≤ n.deg := by
  let b := finBasis K F
  let d := finrank K F
  let t' := b.det.toMultilinearMap.compMultilinearMap (N := fun _ ↦ E) (fun _ ↦ t)
  have t'ne : t' ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := Foliation.exists_on_generators b.det.toMultilinearMap
      (fun _ ↦ Set.range t) b (by simp [ht])
      (by change b.det b ≠ 0; rw [b.det_self]; exact one_ne_zero)
    choose x hx using hy
    rw [← funext hx] at hy'
    intro e
    exact hy' (show t' (fun i ↦ x i.1 i.2) = 0 from by rw [e]; rfl)
  have bound : ∀ᵐ v ∂G.μ, ∀ x, G.abs v (t' x) ≤
      Real.exp (d * c v - Real.log ((n v).det b)) * ∏ i, m i.2 v (x i) := by
    filter_upwards [hc', hn.ae_det_pos b] with v hv pos
    intro x
    rw [Real.exp_sub, Real.exp_log pos, div_mul_eq_mul_div, le_div_iff₀ pos]
    let y j i := x ⟨j, i⟩
    change G.abs v (b.det (t ∘ y)) * _ ≤ _
    rw [← UltrametricSeminorm.det_eq]
    calc
      _ ≤ ∏ j, n v (t (y j)) := UltrametricSeminorm.det_le_prod _ _
      _ ≤ ∏ j, Real.exp (c v) * ∏ i, m i v (y j i) :=
        Finset.prod_le_prod (fun j _ ↦ (n v).nonneg _) (fun j _ ↦ hv _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
        simp [d, y, Real.exp_nat_mul]
  have h := hs (E := fun i : (Σ _ : Fin d, ι) ↦ E i.2)
    (fun i ↦ m i.2) (fun i ↦ hm _) _ (fun i ↦ hr _) t' t'ne _
    ((hc.const_mul _).sub (hn.integrable_det b)) bound
  simp only [Pi.sub_apply] at h
  rw [Fintype.sum_sigma, MeasureTheory.integral_sub (hc.const_mul _) (hn.integrable_det b), MeasureTheory.integral_const_mul]
    at h
  simp [d] at h
  rw [hn.deg_eq b]
  linarith
public lemma SlopeInequality.target
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    {s : ℝ} (hs' : n.MaxLE s)
    (t : MultilinearMap K E F) (ht : t ≠ 0)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    (∑ i, r i) - (∫ v, c v ∂G.μ) ≤ s := by
  let S := Submodule.span K (Set.range t)
  let t' := t.codRestrict S (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
  have span : Submodule.span K (Set.range t') = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h := hs.spanning hm hr (hn.sub S) t' span c hc hc'
  have hS : 0 < finrank K S := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro bad
    apply ht
    ext x
    exact Submodule.mem_bot K |>.mp (bad ▸ (t' x).property)
  exact le_of_mul_le_mul_left (a := (finrank K S : ℝ)) (h.trans ((hs' S).trans_eq (mul_comm ..)))
    (by exact_mod_cast hS)
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.PositivePart
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
namespace AdelicMetric.Good
variable {m : AdelicMetric G E} [FiniteDimensional K E]
lemma deg_sub_sub (hm : m.Good) (S : Submodule K E) (T : Submodule K S) :
    ((m.sub S).sub T).deg = (m.sub (T.map S.subtype)).deg :=
  ((hm.sub S).sub T).deg_eq_of_equiv (hm.sub _)
    (T.equivMapOfInjective S.subtype S.injective_subtype)
    (Filter.Eventually.of_forall fun _ _ => rfl)
lemma deg_quotient_sub [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (T : Submodule K F) :
    (m.sub (T.comap f)).deg =
      (m.sub (LinearMap.ker f)).deg + ((m.quotient f hf).sub T).deg := by
  let S := T.comap f
  have hi : LinearMap.ker f ≤ S := fun x hx => show f x ∈ T by simp [LinearMap.mem_ker.mp hx]
  let g : S →ₗ[K] T := f.restrict (fun _ hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex : Function.Exact (Submodule.inclusion hi) g := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x.1, show f x.1 = 0 from congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have hq : (m.sub S).quotient g hg = (m.quotient f hf).sub T := by
    funext v
    apply UltrametricSeminorm.ext
    intro y
    apply le_antisymm
    · rcases y with ⟨y, hy⟩
      apply (m v).le_quotient (G.nonarch v) f hf (y := y)
      rintro x rfl
      exact (m.sub S v).quotient_le (G.nonarch v) g hg ⟨x, hy⟩
    · apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) f hf x
  change (m.sub S).deg = _
  rw [(hm.sub S).deg_exact (Submodule.inclusion hi) g (Submodule.inclusion_injective _) hg hex,
    hq]
  rfl
lemma supermodular (hm : m.Good) (S T : Submodule K E) :
    (m.sub S).deg + (m.sub T).deg ≤ (m.sub (S ⊔ T)).deg + (m.sub (S ⊓ T)).deg := by
  let U := S.map T.mkQ
  let g : S →ₗ[K] U := T.mkQ.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let i : ↥(S ⊓ T) →ₗ[K] S := Submodule.inclusion inf_le_left
  have hex : Function.Exact i g := by
    intro x
    constructor
    · intro h
      have hx : T.mkQ x.1 = 0 := congrArg Subtype.val h
      have hT : x.1 ∈ T := by simpa using hx
      exact ⟨⟨x.1, x.2, hT⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (show T.mkQ y.1 = 0 by simpa using y.2.2)
  have hd := hm.deg_quotient_sub T.mkQ T.mkQ_surjective U
  have hU : U.comap T.mkQ = S ⊔ T := by
    rw [show U = S.map T.mkQ from rfl, Submodule.comap_map_eq, T.ker_mkQ]
  let d (V : Submodule K E) := (m.sub V).deg
  change d _ = d _ + _ at hd
  rw [hU, T.ker_mkQ] at hd
  have hi := (hm.sub S).deg_exact i g (Submodule.inclusion_injective _) hg hex
  change d S = d (S ⊓ T) + _ at hi
  have hle := ((hm.quotient T.mkQ T.mkQ_surjective).sub U).deg_le
    ((hm.sub S).quotient g hg) (Filter.Eventually.of_forall fun v y => by
      apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) T.mkQ T.mkQ_surjective x)
  change d S + d T ≤ d (S ⊔ T) + d (S ⊓ T)
  linarith
private lemma lattice {L : Type} [Lattice L] [OrderBot L]
    (hw : WellFounded (fun a b : L => a < b)) (hw' : WellFounded (fun a b : L => b < a))
    (d : L → ℝ) (h : ∀ a b, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) :
    ∃ a, (∀ b, d b ≤ d a) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b < a, d b + δ ≤ d a := by
  obtain ⟨a, ha, hmax⟩ := hw'.has_min
    {x | ∃ δ : ℝ, 0 < δ ∧ ∀ y < x, d y + δ ≤ d x}
    ⟨⊥, 1, zero_lt_one, fun _ hy => False.elim (not_lt_of_ge bot_le hy)⟩
  refine ⟨a, fun b => ?_, ha⟩
  obtain ⟨δ, hδ, ha⟩ := ha
  have ha' (y) (hy : y ≤ a) : d y ≤ d a := by
    rcases hy.eq_or_lt with rfl|hy
    · exact le_rfl
    · linarith [ha y hy]
  by_contra! hb
  have hne : d a < d (a ⊔ b) := by
    linarith [ha' (a ⊓ b) inf_le_left, h a b]
  obtain ⟨c, hc, hmin⟩ := hw.has_min
    {x | a ≤ x ∧ d a < d x} ⟨a ⊔ b, le_sup_left, hne⟩
  obtain ⟨hac, hdc⟩ := hc
  have hac' : a < c := hac.lt_of_ne (fun he => hdc.ne (congrArg d he))
  apply hmax c _ hac'
  refine ⟨min δ (d c - d a), lt_min hδ (sub_pos.mpr hdc), fun y hy => ?_⟩
  rcases (show a ⊔ y ≤ c from sup_le hac hy.le).eq_or_lt with he|he
  · have hm : a ⊓ y < a := inf_le_left.lt_of_ne fun hm => by
      rw [← he, sup_eq_right.mpr (hm ▸ inf_le_right)] at hy
      exact (lt_irrefl y) hy
    have hs := h a y
    rw [he] at hs
    linarith [min_le_left δ (d c - d a), ha _ hm]
  · have : d (a ⊔ y) ≤ d a := le_of_not_gt fun h' => hmin _ ⟨le_sup_left, h'⟩ he
    linarith [min_le_right δ (d c - d a), ha' (a ⊓ y) inf_le_left, h a y]
lemma posPart_exists (hm : m.Good) :
    ∃ S : Submodule K E, (∀ U : Submodule K E, (m.sub U).deg ≤ (m.sub S).deg) ∧
      (∃ r : ℝ, 0 < r ∧ (m.sub S).MinGE r) ∧
      (m.quotient S.mkQ S.mkQ_surjective).MaxLE 0 := by
  have hw : WellFounded (fun a b : Submodule K E => a < b) :=
    Subrelation.wf (r := fun a b : Submodule K E => finrank K a < finrank K b)
      (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
      (measure (fun a : Submodule K E => finrank K a)).wf
  obtain ⟨S, hmax, δ, hδ, hlt⟩ :=
    lattice hw wellFounded_gt (fun S => (m.sub S).deg) hm.supermodular
  refine ⟨S, hmax, ⟨δ / ((finrank K S : ℝ) + 1), by positivity, fun T => ?_⟩, fun U => ?_⟩
  · rw [hm.deg_sub_sub S T]
    rcases (S.map_subtype_le T).eq_or_lt with he|he
    · have hn := LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype S.injective_subtype)
      rw [he] at hn
      have hd : (m.sub (T.map S.subtype)).deg = (m.sub S).deg :=
        congrArg (fun z => (m.sub z).deg) he
      rw [hd, hn, sub_self, mul_zero, sub_self]
    · refine le_trans ?_ (show δ ≤ _ by linarith [hlt _ he])
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [show (0 : ℝ) ≤ finrank K T by positivity]
  · have h := hm.deg_quotient_sub S.mkQ S.mkQ_surjective U
    have hd : (m.sub (LinearMap.ker S.mkQ)).deg = (m.sub S).deg :=
      congrArg (fun z => (m.sub z).deg) S.ker_mkQ
    rw [hd] at h
    rw [zero_mul]
    linarith [hmax (U.comap S.mkQ)]
end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.SlopeTransfer
section
noncomputable section
open MeasureTheory Module Function
namespace OAI.NumberTheory.Vojta.Geometry
section
variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
public lemma SlopeInequality.unit (h : SlopeInequality) (m : AdelicMetric G E)
    (hm : m.Good) (hst : ∀ᵐ v ∂G.μ, (m v).Strict) (r : ℝ) (hr : m.MinGE r)
    (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ E) K) (hne : ∃ x, t x ≠ 0)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hb : ∀ᵐ v ∂G.μ, ∀ x, (∀ i, m v (x i) ≤ 1) →
      G.abs v (t x) ≤ Real.exp (c v)) :
    (Fintype.card ι : ℝ)*r ≤ ∫ v, c v ∂G.μ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply h (fun _ ↦ m) (fun _ ↦ hm) _ (fun _ ↦ hr) t (by rintro rfl; simp at hne) c hc
  filter_upwards [hst, hb] with v hv hb
  exact UltrametricSeminorm.multilinear_bound_scalar (fun _ ↦ hv) t _ (Real.exp_nonneg _) hb
end
namespace Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))
private lemma br_right (d e : P) (a : K) :
    P.mkQ ⁅d.val, (a • e).val⁆ = a • P.mkQ ⁅d.val, e.val⁆ := by
  have h : ⁅d.val, (a • e).val⁆ = a • ⁅d.val, e.val⁆ + d.val a • e.val := by
    ext
    simp [Derivation.commutator_apply, Derivation.leibniz]
  have he : P.mkQ e.val = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact e.2
  rw [h, map_add, map_smul, map_smul, he, smul_zero, add_zero]
private def br : MultilinearMap K (fun _ : Bool ↦ ↥P) (Derivation k K K ⧸ P) := .mk'
  (fun d ↦ P.mkQ ⁅(d false).val, (d true).val⁆)
  (by
    intro d i x y
    cases i <;> simp [add_lie, lie_add])
  (by
    intro d i a x
    cases i <;> simp only [update_self, update_of_ne Bool.false_ne_true,
      update_of_ne Bool.false_ne_true.symm]
    · rw [← lie_skew (a • x).val, map_neg, br_right, ← lie_skew x.val, map_neg,
        smul_neg]
    · rw [br_right])
variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))
include h hm hv in
public lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst
    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val
end Foliation
open Foliation
public theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TensorReduction
section
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
lemma deg_scalar (m : AdelicMetric G K) (hm : m.Good) :
    m.deg = - ∫ v, Real.log (m v 1) ∂G.μ := by
  let b := Basis.singleton Unit K
  have h (v) : (m v).det b = m v 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b]
    · simp [b]
    · intro x i
      exact le_of_eq (by simpa [b] using ((m v).smul x 1).symm)
  simp only [hm.deg_eq b, h]
variable {n : ℕ} (b : Basis (Fin n) K E)
public def cut (j : ℕ) : Submodule K E where
  carrier := {x | ∀ i : Fin n, j ≤ i.val → b.coord i x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero]
lemma cut_n : cut b n = ⊤ :=
  top_unique (fun _ _ i hi => False.elim (not_le_of_gt i.isLt hi))
lemma cut_step (j : ℕ) : cut b j ≤ cut b (j + 1) :=
  fun _ hx i hi => hx i (le_of_lt hi)
public def proj (i : Fin n) : cut b (i.val + 1) →ₗ[K] K :=
  (b.coord i).comp (cut b (i.val + 1)).subtype
lemma proj_surj (i : Fin n) : Function.Surjective (proj b i) := by
  have hb : b i ∈ cut b (i.val + 1) := by
    intro j hj
    simp [(show i < j from hj).ne]
  intro a
  exact ⟨a • ⟨b i, hb⟩, by simp [proj]⟩
lemma proj_exact (i : Fin n) :
    Function.Exact (Submodule.inclusion (cut_step b i.val)) (proj b i) := by
  intro x
  constructor
  · intro h
    have hx : x.1 ∈ cut b i.val := by
      intro j hj
      rcases (show i ≤ j from hj).eq_or_lt with rfl|hj
      · exact h
      · exact x.2 j hj
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2 i le_rfl
lemma rank_step [FiniteDimensional K E] (i : Fin n) :
    finrank K (cut b (i.val + 1)) = 1 + finrank K (cut b i.val) := by
  rw [← (proj b i).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (proj_surj b i),
    (proj_exact b i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  simp
variable (m : AdelicMetric G E)
public def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)
public def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)
lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩
lemma weight_bound (d : ℕ → ℝ) (hd : ∀ j, d j ≤ d n)
    (w : Fin n → ℝ) (hw : Monotone w) (a : ℝ) (ha : ∀ i, a ≤ w i) :
    ∑ i, w i * (d i.val - d (i.val + 1)) ≤ a * (d 0 - d n) := by
  induction n generalizing d a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ w 0 * (d 0 - d 1) + w 0 * (d 1 - d (n + 1)) :=
        add_le_add le_rfl <| ih (fun j => d (j + 1)) (fun _ => hd _) (fun i => w i.succ)
          (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) _ (fun _ => hw (Fin.zero_le _))
      _ = w 0 * (d 0 - d (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right (ha 0) (sub_nonpos.mpr (hd 0))
variable [FiniteDimensional K E]
lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _
lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _
lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)
lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring
end Flag
open Filter Topology
lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap K E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h
public theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.JacobianEnvelope
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V : Type} [MeasurableSpace V]
lemma upper_envelope {ι : Type} [Countable ι] {μ : Measure V} {f : ι → V → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ (s : Finset ι), ∀ hs : s.Nonempty, ∫ v, s.sup' hs f v ∂μ ≤ 0) :
    ∃ g : V → ℝ, Integrable g μ ∧ (∫ v, g v ∂μ) ≤ 0 ∧ ∀ᵐ v ∂μ, ∀ i, f i v ≤ g v := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, integrable_zero _ _ _, by simp, by simp⟩
  let a := Classical.ofNonempty (α := ι)
  let B := - ∫ v, f a v ∂μ
  have hB : 0 ≤ B := neg_nonneg.mpr <| by simpa using h {a} (by simp)
  let d (s : Finset ι) : V → ℝ := (insert a s).sup' (by simp) f - f a
  let e (s : Finset ι) v := ENNReal.ofReal (d s v)
  let u v := ⨆ s, e s v
  have hi (s : Finset ι) (hs : s.Nonempty) : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs f (p := fun g => Integrable g μ)
      (fun _ h₁ _ h₂ => h₁.sup h₂) (fun i _ => hf i)
  have hd s : Integrable (d s) μ := (hi _ _).sub (hf a)
  have he s : AEMeasurable (e s) μ := (hd s).aemeasurable.ennreal_ofReal
  have hm : Monotone e := by
    intro s t hst v
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub_right
      (Finset.sup'_mono f (Finset.insert_subset_insert a hst) (by simp)) (f a) v)
  have hub : (∫⁻ v, u v ∂μ) ≤ ENNReal.ofReal B := by
    dsimp [u]
    rw [lintegral_iSup_directed he hm.directed_le]
    refine iSup_le fun s => ?_
    have nn : 0 ≤ d s := sub_nonneg.mpr (Finset.le_sup' f (Finset.mem_insert_self ..))
    rw [← ofReal_integral_eq_lintegral_ofReal (hd s) (Filter.Eventually.of_forall nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub' (hi _ _) (hf a)]
    simpa only [B, zero_sub] using sub_le_sub_right (h (insert a s) (by simp)) (∫ v, f a v ∂μ)
  have fin := (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := AEMeasurable.iSup he
  have real := integrable_toReal_of_lintegral_ne_top hu fin
  refine ⟨fun v => (u v).toReal + f a v, real.add (hf a), ?_, ?_⟩
  · rw [integral_add real (hf a), integral_toReal hu (ae_lt_top' hu fin)]
    simpa [B] using add_le_add_left (ENNReal.toReal_le_of_le_ofReal hB hub) (∫ v, f a v ∂μ)
  filter_upwards [ae_lt_top' hu fin] with v hv i
  rw [← sub_le_iff_le_add]
  refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp ?_
  refine le_trans ?_ (le_iSup _ ({i} : Finset ι))
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (Finset.le_sup' f (by simp : i ∈ insert a ({i} : Finset ι)) v) _)
variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}
lemma Steps.cost (h : G.Steps τ) :
    ∀ᵐ v ∂G.μ, ∀ x : K, x ≠ 0 → G.abs v x ≠ 1 → τ v ≤ |Real.log (G.abs v x)| := by
  filter_upwards [h.discrete] with v hv x hx h1
  rcases hv x with hx₁ | hx₁
  · have hi := hv x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rcases hi with hi | hi
    · exact (h1 (by
        rw [← Real.exp_log ((G.abs v).pos hx),
          le_antisymm hx₁ (neg_nonpos.mp hi), Real.exp_zero])).elim
    exact hi.trans (neg_le_abs _)
  exact hx₁.trans (le_abs_self _)
lemma Steps.integrable_charge (h : G.Steps τ) (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    Integrable (fun v => if ∀ i, G.abs v (y i) = 1 then 0 else τ v) G.μ := by
  let s v := ∑ i, |Real.log (G.abs v (y i))|
  have hs : Integrable s G.μ := integrable_finsetSum _ fun _ _ => (G.integrable _).abs
  have hm : Integrable (fun v => min (s v) (τ v)) G.μ := by
    refine hs.mono' ((hs.aemeasurable.min h.meas).aestronglyMeasurable) ?_
    filter_upwards [h.nonneg] with v hv
    rw [Real.norm_of_nonneg (le_min (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)]
    exact min_le_left ..
  apply hm.congr
  filter_upwards [h.nonneg, h.cost] with v hv hc
  split
  · rename_i h1; simp [s, h1, hv]
  · rename_i h1
    obtain ⟨i, hi⟩ := not_forall.mp h1
    exact min_eq_right ((hc _ (hy _) hi).trans
      (Finset.single_le_sum (f := fun j => |Real.log (G.abs v (y j))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]
lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))
  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
open KaehlerDifferential
variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]
public def localO (G : GloballyValuedField K V) (v : V) : ValuationSubring K :=
  (OAI.NumberTheory.Transcendence.Gauss.toValuation (G.abs v) (G.nonarch v)).valuationSubring
variable (k) in
public def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})
variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
lemma localO_mem {x : K} : x ∈ G.localO v ↔ G.abs v x ≤ 1 := Iff.rfl
lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩
lemma abs_sum_le_max {s : Finset ι} {f : ι → K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, G.abs v (f i) ≤ c) :
    G.abs v (∑ i ∈ s, f i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact ((G.nonarch v).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
variable [Fintype ι]
lemma bound_span_range {E : Type} (u : E → U) (f : MultilinearMap K (fun _ : ι => U) K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ι → E, G.abs v (f (u ∘ y)) ≤ c)
    (w : ι → U) (hw : ∀ i, w i ∈ Submodule.span (G.localO v) (Set.range u)) :
    G.abs v (f w) ≤ c := by
  classical
  rw [← Set.image_univ] at hw
  choose t _ a ha using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (hw i)
  change ∀ i, ∑ j, (a i j : K) • u j = w i at ha
  rw [← funext ha, f.map_sum]
  refine abs_sum_le_max hc fun r _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, map_mul, map_prod]
  refine (mul_le_of_le_one_left ((G.abs v).nonneg _) ?_).trans (h _)
  exact Finset.prod_le_one (fun _ _ => (G.abs v).nonneg _) (fun _ _ => (a _ _).property)
variable [DecidableEq ι]
lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))
variable {E : IntermediateField k K}
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl
variable [CharZero k]
omit [DecidableEq ι] in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))
lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2
variable (k) in
public def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)
open IntermediateField OAI.NumberTheory.Transcendence.Fields in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [if_pos hu', add_zero]
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentMetric
section
section
noncomputable section
open MeasureTheory Module KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
public def pair : Derivation k K K ≃ₗ[K] Dual K Ω[K⁄k] :=
  (linearMapEquivDerivation k K).symm
lemma pair_D (d : Derivation k K K) (x : K) :
    pair d (D k K x) = d x :=
  d.liftKaehlerDifferential_comp_D x
lemma pair_dlog (d : Derivation k K K) (x : K) :
    pair d (dlog k x) = d x / x := by
  rw [dlog, map_smul, smul_eq_mul, pair_D, div_eq_inv_mul]
variable (k K) in
lemma finite_differentials [FiniteDimensional K (Derivation k K K)] :
    FiniteDimensional K Ω[K⁄k] :=
  (finite_dual_iff K).mp (pair (k := k) (K := K)).finiteDimensional
variable (k K) in
lemma differential_basis [CharZero K] [FiniteDimensional K (Derivation k K K)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → K), AlgebraicIndependent k t ∧
      ∃ b : Basis I K Ω[K⁄k], ∀ i, b i = D k K (t i) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let b := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis hs
  have := finite_differentials k K
  have := b.linearIndependent.finite
  exact ⟨s, Fintype.ofFinite _, _, hs.1, b, OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply hs⟩
lemma lat_smul_mem {a : K} (ha : G.abs v a ≤ 1) {ω} (hω : ω ∈ G.lat k τ v) :
    a • ω ∈ G.lat k τ v :=
  (G.lat k τ v).smul_mem (⟨a, ha⟩ : G.localO v) hω
lemma lat_mem_D {x : K} (hx : G.abs v x ≤ 1) :
    D k K x ∈ G.lat k τ v := by
  have unit (y : K) (hy : G.abs v y = 1) : D k K y ∈ G.lat k τ v := by
    rw [← self_smul_dlog]
    exact lat_smul_mem hy.le (lat_mem (.inr hy))
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  · have h1 : G.abs v (1 + x) = 1 := by
      rw [(G.nonarch v).add_eq_left_of_lt (by rwa [map_one]), map_one]
    simpa using unit (1+x) h1
lemma log_majorant (G : GloballyValuedField K V) [Fintype ι] (x : ι → K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v, 0 ≤ g v ∧ ∀ i, G.abs v (x i) ≤ Real.exp (g v) := by
  refine ⟨fun v => ∑ i, |Real.log (G.abs v (x i))|,
    integrable_finsetSum _ (fun _ _ => (G.integrable _).abs), fun v =>
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i => ?_⟩⟩
  exact Real.le_exp_of_log_le ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (Real.log (G.abs v (x j)))) (Finset.mem_univ i)))
lemma scale_basis (G : GloballyValuedField K V) (τ : V → ℝ) [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) {t : ι → K}
    (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v i, ∃ a : K, Real.exp (-g v) ≤ G.abs v a ∧
        G.abs v a ≤ 1 ∧ a • b i ∈ G.lat k τ v := by
  obtain ⟨r, hr, hm⟩ := G.log_majorant t
  refine ⟨fun v => r v + r v, hr.add hr, fun v i => ?_⟩
  dsimp only
  rcases le_or_gt (G.abs v (t i)) 1 with h | h
  · refine ⟨1, ?_, (map_one _).le, ?_⟩
    · rw [map_one, Real.exp_le_one_iff, neg_nonpos]
      exact add_nonneg (hm v).1 (hm v).1
    rw [one_smul, hb]
    exact lat_mem_D h
  · have hi := inv_le_one_of_one_le₀ h.le
    refine ⟨-((t i)⁻¹ ^ 2), ?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_add, AbsoluteValue.map_neg, map_pow, map_inv₀, inv_pow, sq]
      have hp := zero_lt_one.trans h
      exact inv_anti₀ (mul_pos hp hp) (mul_self_le_mul_self hp.le ((hm v).2 i))
    · rw [AbsoluteValue.map_neg, map_pow, map_inv₀]
      exact pow_le_one₀ (by positivity) hi
    · rw [hb, ← Derivation.leibniz_inv]
      exact lat_mem_D (by rwa [map_inv₀])
lemma DetBound.lat_coord [Fintype ι] (h : G.DetBound k τ)
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, ∀ i, G.abs v (b.repr ω i) ≤ Real.exp (g v) := by
  classical
  obtain ⟨f, hf, -, hdet⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
  refine ⟨fun v => f v - Fintype.card ι * (-r v), hf.sub (hr.neg.const_mul _), ?_⟩
  filter_upwards [hdet] with v hv ω hω i
  choose a hlo hup ha using hs v
  have hh := hv (fun j => a j • Function.update (⇑b) i ω j) (fun j => by
    rw [Function.update_apply]
    split
    · exact lat_smul_mem (hup j) hω
    · exact ha j)
  rw [b.det.map_smul_univ, OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul,
    map_prod] at hh
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((G.abs v).nonneg _)) hh
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) (fun j _ => hlo j)
lemma pair_bound [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) (d : Derivation k K K) (ω : Ω[K⁄k])
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ i, G.abs v (pair d (b i)) ≤ Y)
    (hw : ∀ i, G.abs v (b.repr ω i) ≤ X) :
    G.abs v (pair d ω) ≤ X * Y := by
  rw [← b.sum_repr ω, map_sum]
  refine abs_sum_le_max (mul_nonneg hX hY) fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hw i) (hd i) ((G.abs v).nonneg _) hX
lemma DetBound.lat_eval [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (d : Derivation k K K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ Real.exp (g v) := by
  obtain ⟨_, _, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨f, hf, hw⟩ := h.lat_coord ht b hb
  obtain ⟨r, hr, hd⟩ := G.log_majorant (fun i => pair d (b i))
  refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
  filter_upwards [hw] with v hv ω hω
  rw [Real.exp_add]
  exact pair_bound b d ω (Real.exp_nonneg _) (Real.exp_nonneg _) (hd v).2 (hv _ hω)
public def IsPolar (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) (p : UltrametricSeminorm (G.abs v) (Derivation k K K)) : Prop :=
  ∀ d c, p d ≤ c ↔ ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c
lemma exists_polar
    (h : ∀ d : Derivation k K K, ∃ c, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c) :
    ∃ p : UltrametricSeminorm (G.abs v) (Derivation k K K), G.IsPolar τ v p := by
  let q (d : Derivation k K K) (ω : G.lat k τ v) := G.abs v (pair d ω)
  have hb d : BddAbove (Set.range (q d)) := by
    obtain ⟨c, hc⟩ := h d
    exact ⟨c, Set.forall_mem_range.mpr fun ω => hc _ ω.property⟩
  refine ⟨⟨fun d => iSup (q d), ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => Real.iSup_nonneg fun _ => (G.abs v).nonneg _
  · intro d e
    refine ciSup_le fun ω => ?_
    unfold q
    rw [map_add, LinearMap.add_apply]
    exact (G.nonarch v _ _).trans (max_le_max (le_ciSup (hb d) ω) (le_ciSup (hb e) ω))
  · intro a d
    rw [Real.mul_iSup_of_nonneg ((G.abs v).nonneg _)]
    refine iSup_congr fun ω => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  · exact fun d c => (ciSup_le_iff (hb d)).trans Subtype.forall
lemma DetBound.exists_polar [CharZero K] [Countable K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∃ m : AdelicMetric G (Derivation k K K), ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v) := by
  have : Countable (Derivation k K K) := (finBasis K _).equivFun.injective.countable
  have : ∀ v, Nonempty (UltrametricSeminorm (G.abs v) (Derivation k K K)) := fun v =>
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => le_max_left _ _, fun _ _ => (mul_zero _).symm⟩⟩
  choose! m hm using fun v => GloballyValuedField.exists_polar (G := G) (τ := τ) (v := v) (k := k)
  choose r _ hr using h.lat_eval
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with v hv
  exact hm v fun d => ⟨_, hv d⟩
variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}
lemma IsPolar.test (hp : G.IsPolar τ v p) (d : Derivation k K K) (c : ℝ) :
    p d ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d x / x) ≤ c := by
  rw [hp d c]
  constructor
  · intro h x hx
    rw [← pair_dlog]
    exact h _ (lat_mem hx)
  · intro h ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, hx, rfl⟩ := hω
      rw [pair_dlog]; exact h x hx
    | zero => simpa using h 1 (.inr (map_one _))
    | add ω η _ _ h₁ h₂ =>
      rw [map_add]
      exact (G.nonarch v _ _).trans (max_le h₁ h₂)
    | smul a ω _ h₁ =>
      change G.abs v (pair d ((a : K) • ω)) ≤ c
      rw [map_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) a.property).trans h₁
variable {m : AdelicMetric G (Derivation k K K)}
lemma measurable_polar [Countable K] (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    (hτ : AEMeasurable τ G.μ) (d : Derivation k K K) :
    AEMeasurable (fun v => m v d) G.μ := by
  let s (x : K) := {v | τ v = 0 ∨ G.abs v x = 1}
  have hs (x : K) : NullMeasurableSet (s x) G.μ :=
    (nullMeasurableSet_eq_fun hτ (aemeasurable_const (b := 0))).union
      (nullMeasurableSet_eq_fun (G.aemeasurable x) (aemeasurable_const (b := 1)))
  let f x := (s x).indicator (fun v => G.abs v (d x / x))
  have hf x : AEMeasurable (f x) G.μ := (G.aemeasurable _).indicator₀ (hs x)
  refine (AEMeasurable.iSup hf).congr ?_
  filter_upwards [hm] with v hp
  have h x : f x v ≤ m v d := by
    unfold f
    by_cases hv : v ∈ s x
    · rw [Set.indicator_of_mem hv]
      exact (hp.test d _).mp le_rfl x hv
    · rw [Set.indicator_of_notMem hv]
      exact (m v).nonneg _
  refine le_antisymm (ciSup_le h) ((hp.test d _).mpr fun x hx => ?_)
  have hx' : f x v = G.abs v (d x / x) := Set.indicator_of_mem (show v ∈ s x from hx) _
  rw [← hx']
  exact le_ciSup (f := fun y => f y v) ⟨_, Set.forall_mem_range.mpr h⟩ x
lemma DetBound.good_polar [CharZero K] [Countable K]
    [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (hτ : AEMeasurable τ G.μ)
    (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v)) :
    m.Good where
  measurable := measurable_polar hm hτ
  bounded d := by
    obtain ⟨g, hg, hw⟩ := h.lat_eval d
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm, hw] with v hp hv using (hp d _).mpr hv
  lower l := by
    have := finite_differentials k K
    obtain ⟨ω, rfl⟩ := ((evalEquiv K Ω[K⁄k]).trans pair.dualMap).surjective l
    obtain ⟨_, _, _, _, b, hb⟩ := differential_basis k K
    obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
    obtain ⟨f, hf, hw⟩ := G.log_majorant (b.repr ω)
    refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
    filter_upwards [hm] with v hp d
    rw [Real.exp_add, mul_assoc]
    refine pair_bound b d ω (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((m v).nonneg _))
      (fun i => ?_) (hw v).2
    obtain ⟨a, ha, -, hx⟩ := hs v i
    have hy := (hp d _).mp le_rfl _ hx
    rw [map_smul, smul_eq_mul, map_mul] at hy
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right ha ((G.abs v).nonneg _)).trans hy
lemma IsPolar.strict (hp : G.IsPolar τ v p) (hnd : p.Nondegenerate) : p.Strict := by
  intro d hd c hc
  have pos := hnd.pos hd
  have near {s : ℝ} (hs : s < p d) : ∃ a, s < G.abs v a ∧ G.abs v a ≤ p d := by
    have hn := mt (hp d s).mpr hs.not_ge
    push Not at hn
    obtain ⟨ω, hω, ha⟩ := hn
    exact ⟨_, ha, (hp d _).mp le_rfl ω hω⟩
  obtain ⟨a, h₁, h₂⟩ := near (div_lt_self pos hc)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨a, h.ge, h.trans_lt (lt_mul_of_one_lt_left pos hc)⟩
  obtain ⟨b, h₃, h₄⟩ := near h
  have hc' := zero_lt_one.trans hc
  have ha := (div_pos pos hc').trans h₁
  let r := b / a
  have hr : 1 < G.abs v r := by rw [map_div₀, one_lt_div ha]; exact h₃
  have hr' : G.abs v r < c := by
    rw [map_div₀, div_lt_iff₀ ha]
    exact h₄.trans_lt ((div_lt_iff₀' hc').mp h₁)
  obtain ⟨z, h₅, h₆⟩ := near (div_lt_self pos hr)
  refine ⟨r * z, ?_⟩
  rw [map_mul]
  exact ⟨((div_lt_iff₀' (zero_lt_one.trans hr)).mp h₅).le,
    (mul_le_mul_of_nonneg_left h₆ ((G.abs v).nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hr' pos)⟩
lemma IsPolar.preserve (hp : G.IsPolar τ v p) (d : Derivation k K K) (hd : p d ≤ 1)
    (x : K) (hx : G.abs v x ≤ 1) : G.abs v (d x) ≤ 1 := by
  rw [← pair_D]
  exact (hp d 1).mp hd _ (lat_mem_D hx)
lemma IsPolar.bracket (hp : G.IsPolar τ v p) (d e : Derivation k K K)
    (hd : p d ≤ 1) (he : p e ≤ 1) : p ⁅d, e⁆ ≤ 1 := by
  refine (hp.test _ 1).mpr fun x hx => ?_
  have comm : ⁅d, e⁆ x / x = d (e x / x) - e (d x / x) := by
    simp only [Derivation.commutator_apply, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv, smul_eq_mul]
    ring
  rw [comm]
  exact (G.localO v).sub_mem
    (hp.preserve d hd _ ((hp.test e 1).mp he x hx))
    (hp.preserve e he _ ((hp.test d 1).mp hd x hx))
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}
public def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i
variable [Fintype I] [DecidableEq I]
private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp; ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x
variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}
theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩
omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin
omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin : Function.Injective j := by
    intro i k h
    by_contra hik
    have he := hj i (a i)
    rw [h, hj, Basis.repr_self_apply, Basis.repr_self_apply, if_neg hik, if_pos rfl] at he
    exact zero_ne_one he
  let p : (J → K) →ₗ[K] V := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ := fun _ => K) (j i)))
  have hp x i : a.repr (p x) i = x (j i) := by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x : p (f x) = x := a.ext_elem (fun i => by rw [hp, hj])
  refine ⟨p, hr, ?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := h
    have he : p (Pi.single (j i) 1) = a i := by
      apply a.ext_elem
      intro m
      rw [hp, Basis.repr_self_apply]
      by_cases him : i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)), if_neg him]
    rw [he]
    refine ⟨hs i l, ?_⟩
    by_cases hl : l = j i
    · rw [hl, Pi.single_eq_same, hj, Basis.repr_self_apply, if_pos rfl, sub_self, map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl, zero_sub, α.map_neg]
      exact hs ..
  · have he : p (Pi.single k 1) = 0 := by
      apply a.ext_elem
      intro i
      rw [hp, Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_cases hl : l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl, map_zero]
    exact zero_le_one
omit [DecidableEq I] in
theorem exists_pivot_with {S : Type*} [Finite S]
    (b : Basis I K V) (hf : Function.Injective f)
    (t : S → J) (ht : Function.Surjective (fun x s => f x (t s))) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ s, ∃ i, ∀ x, f x (t s) = a.repr x i := by
  cases nonempty_fintype S
  suffices ∀ u : Finset S, ∃ a : Basis I K V, Pivot f a ∧
      ∀ s ∈ u, ∃ i, ∀ x, f x (t s) = a.repr x i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using exists_pivot b hf
  | insert s u hs ih =>
    obtain ⟨a, ha, ho⟩ := ih
    obtain ⟨x, hx⟩ := ht (Pi.single s 1)
    have : ∃ i, a.repr x i ≠ 0 ∧ f (a i) (t s) ≠ 0 := by
      by_contra! hn
      have h := congrFun hx s
      dsimp only at h
      rw [← a.sum_repr x, map_sum, Finset.sum_apply, Pi.single_eq_same] at h
      exact zero_ne_one ((Finset.sum_eq_zero (by
        intro i _
        rw [map_smul, Pi.smul_apply]
        by_cases he : a.repr x i = 0
        · rw [he, zero_smul]
        · rw [hn i he, smul_zero])).symm.trans h)
    obtain ⟨i, hi, hn⟩ := this
    obtain ⟨a', ha', he, ho', -⟩ := ha.exchange hn
    refine ⟨a', ha', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_, he⟩
    obtain ⟨k, hk⟩ := ho r hr
    have ne : k ≠ i := by
      rintro rfl
      apply hi
      rw [← hk]
      exact (congrFun hx r).trans (Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
    exact ⟨k, fun y => (hk y).trans (ho' k ne y)⟩
omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb : Pivot f b) (v : P) (x : V) (i) :
    abv v (b.repr x i) ≤ test v f x := by
  obtain ⟨j, hj⟩ := hb i
  rw [← hj]
  exact Gauge.le_test ..
omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb : Pivot f b) : Function.Injective f := by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j, hj⟩ := hb i
  rw [← hj, ← hj, h]
variable [Finite J]
theorem Pivot.logDet_lower (hb : Pivot f b) (v : P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)) := by
  have h := le_logDet_of_repr_const (v := v) (g := test v f) b 0
    (fun x i => by rw [exp_zero, one_mul]; exact hb.le_test ..)
  linear_combination h
theorem Pivot.entry_le (hb : Pivot f b) (v : P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))) := by
  by_cases h : f (b i) j = 0
  · rw [h, map_zero]; exact (exp_pos _).le
  obtain ⟨c, hc, -, -, hd, -⟩ := hb.exchange h
  have h' := hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c, hd, map_inv₀, log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'
omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩
omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb : Pivot f b) :
    ∃ E : P → ℝ,
      HasMean E (cost (fun v : P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v, 0 ≤ E v) ∧ ∀ v i j, abv v (f (b i) j) ≤ exp (E v) := by
  exact ⟨_, ((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _), hb.logDet_lower, hb.entry_le⟩
theorem cost_test_lower [Laws P] (hf : Function.Injective f) :
    0 ≤ cost (fun v : P => test v f) + finrank K V * log (finrank K V) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨b, hb⟩ := exists_pivot (Module.finBasis K V) hf
  obtain ⟨E, he, h0, -⟩ := hb.exists_height_bound (P := P)
  exact hasMean_zero.le he h0
theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L : Type*} [Finite L]
theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u with
    | zero => simp
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..
theorem le_tensor_test_test (f : V →ₗ[K] (J → K)) (g : W →ₗ[K] (L → K))
    (t : V ⊗[K] W →ₗ[K] K) (j : J) (k : L)
    (ht : ∀ x y, t (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) :
    abv v (t z) ≤ tensor v (test v f) (test v g) z := by
  refine ((isSeminorm_abv v).comp t).le_tensor (fun x y => ?_) z
  rw [ht, map_mul]
  exact mul_le_mul (le_test ..) (le_test ..) ((abv v).nonneg _) (test_nonneg ..)
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeBound
section
noncomputable section
open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
lemma exists_close_basis [DecidableEq ι] (L : Submodule (G.localO v) U)
    (b : Basis ι K U) {C : ℝ}
    (h : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ C)
    (b₀ : Basis ι K U) (h₀ : ∀ i, b₀ i ∈ L)
    {c : ℝ} (hc : 1 < c) :
    ∃ a : Basis ι K U, (∀ i, a i ∈ L) ∧ ∀ x ∈ L, ∀ i, G.abs v (a.repr x i) ≤ c := by
  let S := (fun w => G.abs v (b.det w)) '' {w : ι → U | ∀ i, w i ∈ L}
  have hb : BddAbove S := ⟨C, Set.forall_mem_image.mpr h⟩
  have mem : G.abs v (b.det b₀) ∈ S := ⟨b₀, h₀, rfl⟩
  have pos : 0 < sSup S :=
    ((G.abs v).pos (b.isUnit_det b₀).ne_zero).trans_le (le_csSup hb mem)
  obtain ⟨_, ⟨w, hw, rfl⟩, hi⟩ :=
    exists_lt_of_lt_csSup ⟨_, mem⟩ (div_lt_self pos hc)
  have pc := zero_lt_one.trans hc
  have pa := (div_pos pos pc).trans hi
  obtain ⟨a, rfl⟩ := Gauge.exists_basis_det b ((map_ne_zero _).mp pa.ne')
  refine ⟨a, hw, fun x hx i => ?_⟩
  exact le_of_mul_le_mul_left ((cramer_bound L b (fun _ h => le_csSup hb ⟨_, h, rfl⟩)
    a hw hx i).trans ((div_lt_iff₀ pc).mp hi).le) pa
lemma DetBound.ae_close_basis [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∀ᵐ v ∂G.μ, ∀ c : ℝ, 1 < c →
      ∃ (J : Type) (_ : Fintype J) (a : Basis J K Ω[K⁄k]),
        (∀ j, a j ∈ G.lat k τ v) ∧
        ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c := by
  classical
  obtain ⟨J, hJ, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨_, -, -, hd⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨_, -, hs⟩ := G.scale_basis τ b hb
  filter_upwards [hd] with v hv c hc
  choose x hx _ hm using hs v
  have hu (j : J) : IsUnit (x j) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero _).mp ((Real.exp_pos _).trans_le (hx j)).ne')
  exact ⟨J, hJ, exists_close_basis _ b hv (b.isUnitSMul hu)
    (fun j => by rw [Basis.isUnitSMul_apply]; exact hm j) hc⟩
lemma dualBasis_det [DecidableEq ι] (b e : Basis ι K U) :
    e.dualBasis.det b.dualBasis = b.det e := by
  have h : e.dualBasis.toMatrix b.dualBasis = (b.toMatrix e).transpose := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.dualBasis_apply]
    rfl
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_transpose]
public def project (f : U →ₗ[K] Ω[K⁄k]) : Derivation k K K →ₗ[K] Dual K U :=
  f.dualMap.comp pair.toLinearMap
lemma project_onto {f : U →ₗ[K] Ω[K⁄k]} (hf : Function.Injective f) :
    Function.Surjective (project f) :=
  (LinearMap.dualMap_surjective_of_injective hf).comp pair.surjective
lemma quotient_det_estimate [DecidableEq ι] [Fintype J]
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    {p : UltrametricSeminorm (G.abs v) (Derivation k K K)} (hp : G.IsPolar τ v p)
    (b : Basis ι K U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) → G.abs v (b.det w) ≤ C)
    (a : Basis J K Ω[K⁄k]) (ha : ∀ j, a j ∈ G.lat k τ v)
    {c : ℝ} (hc : ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c) :
    (p.quotient (G.nonarch v) (project f) (project_onto hf)).det b.dualBasis ≤
      C * c ^ Fintype.card ι := by
  let q := p.quotient (G.nonarch v) (project f) (project_onto hf)
  let test := a.equivFun.toLinearMap.comp f
  have hi : Function.Injective test := a.equivFun.injective.comp hf
  obtain ⟨e, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) b hi
  have mem i : f (e i) ∈ G.lat k τ v := by
    rw [← a.sum_repr (f (e i))]
    exact Submodule.sum_mem _ fun j _ => lat_smul_mem (small i j) (ha j)
  have norm i : q (e.dualBasis i) ≤ c := by
    obtain ⟨j, hj⟩ := piv i
    obtain ⟨d, hd⟩ := (pair (k := k)).surjective (a.coord j)
    have eq : project f d = e.dualBasis i := by
      ext x
      change pair d (f x) = _
      rw [hd, Basis.dualBasis_apply]
      exact hj x
    rw [← eq]
    refine (p.quotient_le _ _ _ d).trans ((hp d _).mpr fun ω hω => ?_)
    rw [hd]
    exact hc ω hω j
  refine (q.det_le b.dualBasis e.dualBasis).trans ?_
  rw [dualBasis_det, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (h e mem)
    (Finset.prod_le_prod (fun _ _ => q.nonneg _) (fun i _ => norm i))
    (Finset.prod_nonneg (fun _ _ => q.nonneg _)) hC
variable [CharZero K] [FiniteDimensional K (Derivation k K K)]
  {m : AdelicMetric G (Derivation k K K)}
open Filter Topology in
lemma DetBound.deg_project [FiniteDimensional K U]
    (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (hb : ∀ i, f (b i) = D k K (t i)) :
    (m.sub (LinearMap.ker (project f))).deg ≤ m.deg := by
  classical
  obtain ⟨g, hg, hi, hd⟩ := h ht b f hf hb
  have hq := hm.quotient (project f) (project_onto hf)
  rw [hm.deg_ker_quotient (project f) (project_onto hf), le_add_iff_nonneg_right,
    hq.deg_eq b.dualBasis, neg_nonneg]
  refine (integral_mono_ae (hq.integrable_det _) hg ?_).trans hi
  filter_upwards [hd, hp, h.ae_close_basis, hq.ae_det_pos b.dualBasis]
    with v hv hp approx pos
  rw [Real.log_le_iff_le_exp pos]
  have t1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (t1.pow (Fintype.card ι)).const_mul (Real.exp (g v))
  rw [one_pow, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨_, _, a, ha, hca⟩ := approx c hc
  exact quotient_det_estimate f hf hp b (Real.exp_nonneg _) hv a ha hca
lemma DetBound.deg_ker (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (S : Submodule K (Derivation k K K))
    (hS : ∀ d : Derivation k K K, d ∈ S ↔ ∀ i, d (t i) = 0) :
    (m.sub S).deg ≤ m.deg := by
  let W := Submodule.span K (Set.range (D k K ∘ t))
  let b : Basis ι K W :=
    Basis.span (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp ht)
  have hb (i) : W.subtype (b i) = D k K (t i) := by rw [Basis.span_apply]; rfl
  have := finite_differentials k K
  have val d i : project W.subtype d (b i) = d (t i) := by
    change pair d (W.subtype (b i)) = _
    rw [hb, pair_D]
  have eq : S = LinearMap.ker (project W.subtype) := by
    ext d
    rw [hS, LinearMap.mem_ker]
    constructor
    · exact fun hd => b.ext (fun i => (val d i).trans (hd i))
    · intro hd i
      rw [← val, hd]
      rfl
  rw [eq]
  exact h.deg_project hm hp ht b W.subtype W.injective_subtype hb
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tangentBound_of_transfer
    (iso : DlogIsometry) (transfer : Foliation.Transfer) : TangentBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hs hj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hd : G.DetBound k τ := hj.detBound hs hk iso
  obtain ⟨m, polar⟩ := hd.exists_polar
  have good := hd.good_polar hs.meas polar
  refine ⟨m, good, transfer k K V G m good ?_
    (fun _ _ _ ht => hd.deg_ker good polar ht), ?_⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.preserve, hp.bracket⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.test⟩
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
section
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)
end OAI.NumberTheory.Vojta.Geometry
end

open OAI.NumberTheory.Vojta.Geometry

theorem OMA.solution : OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  ⟨dlogIsometry, tensorBound InvariantTheory.tensorPrinciple dlogIsometry⟩
