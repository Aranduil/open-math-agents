import OMAReductions.R_mo_102644_c2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators
open MeasureTheory OMA.S_mo_102644_c2

namespace OMA.P_mo_102644_c2_R1_H1

noncomputable section







theorem int_indep (P Q : ℤ) (h : (P : ℝ) + Q * Real.goldenRatio = 0) : P = 0 ∧ Q = 0 := by
  have hQ : Q = 0 := by
    by_contra hQ
    apply Real.goldenRatio_irrational
    refine ⟨-P / Q, ?_⟩
    have : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
    push_cast
    rw [div_eq_iff this]
    linarith
  subst hQ
  refine ⟨?_, rfl⟩
  simpa using h

-- Block 1: The ring Z[phi]
structure ZPhi where
  p : ℤ
  q : ℤ
  deriving DecidableEq

theorem ZPhi.ext {a b : ZPhi} (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a; cases b; simp_all

instance : Zero ZPhi := ⟨⟨0, 0⟩⟩
instance : One ZPhi := ⟨⟨1, 0⟩⟩
instance : Add ZPhi := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
instance : Neg ZPhi := ⟨fun a => ⟨-a.p, -a.q⟩⟩
instance : Sub ZPhi := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
instance : Mul ZPhi := ⟨fun a b => ⟨a.p * b.p + a.q * b.q, a.p * b.q + a.q * b.p + a.q * b.q⟩⟩
instance : NatCast ZPhi := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast ZPhi := ⟨fun z => ⟨z, 0⟩⟩

@[simp] theorem ZPhi.zero_p : (0 : ZPhi).p = 0 := rfl
@[simp] theorem ZPhi.zero_q : (0 : ZPhi).q = 0 := rfl
@[simp] theorem ZPhi.one_p : (1 : ZPhi).p = 1 := rfl
@[simp] theorem ZPhi.one_q : (1 : ZPhi).q = 0 := rfl
@[simp] theorem ZPhi.add_p (a b : ZPhi) : (a + b).p = a.p + b.p := rfl
@[simp] theorem ZPhi.add_q (a b : ZPhi) : (a + b).q = a.q + b.q := rfl
@[simp] theorem ZPhi.neg_p (a : ZPhi) : (-a).p = -a.p := rfl
@[simp] theorem ZPhi.neg_q (a : ZPhi) : (-a).q = -a.q := rfl
@[simp] theorem ZPhi.sub_p (a b : ZPhi) : (a - b).p = a.p - b.p := rfl
@[simp] theorem ZPhi.sub_q (a b : ZPhi) : (a - b).q = a.q - b.q := rfl
@[simp] theorem ZPhi.mul_p (a b : ZPhi) : (a * b).p = a.p * b.p + a.q * b.q := rfl
@[simp] theorem ZPhi.mul_q (a b : ZPhi) : (a * b).q = a.p * b.q + a.q * b.p + a.q * b.q := rfl
@[simp] theorem ZPhi.natCast_p (n : ℕ) : (n : ZPhi).p = n := rfl
@[simp] theorem ZPhi.natCast_q (n : ℕ) : (n : ZPhi).q = 0 := rfl
@[simp] theorem ZPhi.intCast_p (z : ℤ) : (z : ZPhi).p = z := rfl
@[simp] theorem ZPhi.intCast_q (z : ℤ) : (z : ZPhi).q = 0 := rfl

instance : CommRing ZPhi where
  add := (· + ·)
  add_assoc a b c := ZPhi.ext (by simp; ring) (by simp; ring)
  zero := 0
  zero_add a := ZPhi.ext (by simp) (by simp)
  add_zero a := ZPhi.ext (by simp) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := ZPhi.ext (by simp; ring) (by simp; ring)
  neg_add_cancel a := ZPhi.ext (by simp) (by simp)
  add_comm a b := ZPhi.ext (by simp; ring) (by simp; ring)
  mul := (· * ·)
  left_distrib a b c := ZPhi.ext (by simp; ring) (by simp; ring)
  right_distrib a b c := ZPhi.ext (by simp; ring) (by simp; ring)
  zero_mul a := ZPhi.ext (by simp) (by simp)
  mul_zero a := ZPhi.ext (by simp) (by simp)
  mul_assoc a b c := ZPhi.ext (by simp; ring) (by simp; ring)
  one := 1
  one_mul a := ZPhi.ext (by simp) (by simp)
  mul_one a := ZPhi.ext (by simp) (by simp)
  natCast := NatCast.natCast
  natCast_zero := ZPhi.ext (by simp) (by simp)
  natCast_succ n := ZPhi.ext (by simp) (by simp)
  intCast := IntCast.intCast
  intCast_ofNat n := ZPhi.ext (by simp) (by simp)
  intCast_negSucc n := ZPhi.ext (by simp [Int.negSucc_eq]) (by simp)
  mul_comm a b := ZPhi.ext (by simp; ring) (by simp; ring)

def ZPhi.eval : ZPhi →+* ℝ where
  toFun a := (a.p : ℝ) + (a.q : ℝ) * Real.goldenRatio
  map_one' := by simp
  map_mul' a b := by
    simp only [ZPhi.mul_p, ZPhi.mul_q, Int.cast_add, Int.cast_mul]
    linear_combination (a.q : ℝ) * (b.q : ℝ) * Real.goldenRatio_sq.symm
  map_zero' := by simp
  map_add' a b := by simp; ring

def ZPhi.conj : ZPhi →+* ZPhi where
  toFun a := ⟨a.p + a.q, -a.q⟩
  map_one' := ZPhi.ext (by simp) (by simp)
  map_mul' a b := ZPhi.ext (by simp; ring) (by simp; ring)
  map_zero' := ZPhi.ext (by simp) (by simp)
  map_add' a b := ZPhi.ext (by simp; ring) (by simp; ring)

def ZPhi.evalConj : ZPhi →+* ℝ := ZPhi.eval.comp ZPhi.conj

theorem ZPhi.evalConj_apply (a : ZPhi) :
    ZPhi.evalConj a = (a.p : ℝ) + (a.q : ℝ) * Real.goldenConj := by
  change ((a.p + a.q : ℤ) : ℝ) + ((-a.q : ℤ) : ℝ) * Real.goldenRatio = _
  push_cast
  linear_combination -(a.q : ℝ) * Real.goldenRatio_add_goldenConj

theorem ZPhi.eval_injective : Function.Injective ZPhi.eval := by
  intro a b h
  have h0 : ZPhi.eval (a - b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨hp, hq⟩ := int_indep (a.p - b.p) (a.q - b.q) h0
  exact ZPhi.ext (by omega) (by omega)

theorem ZPhi.conj_involutive (a : ZPhi) : ZPhi.conj (ZPhi.conj a) = a :=
  ZPhi.ext (by change (a.p + a.q) + (-a.q) = a.p; omega) (by change -(-a.q) = a.q; omega)

theorem ZPhi.evalConj_injective : Function.Injective ZPhi.evalConj := by
  intro a b h
  have := ZPhi.eval_injective h
  have := congrArg ZPhi.conj this
  rwa [ZPhi.conj_involutive, ZPhi.conj_involutive] at this

instance : IsDomain ZPhi :=
  Function.Injective.isDomain ZPhi.eval ZPhi.eval_injective

def ZPhi.normZ (a : ZPhi) : ℤ := a.p ^ 2 + a.p * a.q - a.q ^ 2

theorem ZPhi.mul_conj (a : ZPhi) : a * ZPhi.conj a = (ZPhi.normZ a : ZPhi) := by
  apply ZPhi.ext
  · change a.p * (a.p + a.q) + a.q * (-a.q) = a.p ^ 2 + a.p * a.q - a.q ^ 2; ring
  · change a.p * (-a.q) + a.q * (a.p + a.q) + a.q * (-a.q) = 0; ring

theorem ZPhi.normZ_ne_zero {a : ZPhi} (ha : a ≠ 0) : ZPhi.normZ a ≠ 0 := by
  intro h
  have h1 : a * ZPhi.conj a = 0 := by rw [ZPhi.mul_conj, h, Int.cast_zero]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact ha h2
  · apply ha
    rw [← ZPhi.conj_involutive a, h2, map_zero]

theorem ZPhi.one_le_abs_eval_mul_evalConj {a : ZPhi} (ha : a ≠ 0) :
    1 ≤ |ZPhi.eval a| * |ZPhi.evalConj a| := by
  rw [← abs_mul]
  have heq : ZPhi.eval a * ZPhi.evalConj a = (ZPhi.normZ a : ℝ) := by
    change ZPhi.eval a * ZPhi.eval (ZPhi.conj a) = _
    rw [← map_mul, ZPhi.mul_conj, map_intCast]
  rw [heq]
  have hnz : ZPhi.normZ a ≠ 0 := ZPhi.normZ_ne_zero ha
  have h1 : (1 : ℤ) ≤ |ZPhi.normZ a| := Int.one_le_abs hnz
  exact_mod_cast h1

-- Block 2: Embeddings and Anisotropy
def scaleVec (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons (Real.sqrt Real.goldenRatio) (fun _ => 1)

def scaleConjVec (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons (Real.sqrt (-Real.goldenConj)) (fun _ => 1)

theorem scaleVec_pos (n : ℕ) (i : Fin (n + 1)) : 0 < scaleVec n i := by
  refine Fin.cases ?_ (fun _ => zero_lt_one) i
  exact Real.sqrt_pos.mpr Real.goldenRatio_pos

theorem scaleConjVec_pos (n : ℕ) (i : Fin (n + 1)) : 0 < scaleConjVec n i := by
  refine Fin.cases ?_ (fun _ => zero_lt_one) i
  exact Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg)

def embedVec (n : ℕ) (u : Fin (n + 1) → ZPhi) : Fin (n + 1) → ℝ :=
  fun i => scaleVec n i * ZPhi.eval (u i)

def embedConjVec (n : ℕ) (u : Fin (n + 1) → ZPhi) : Fin (n + 1) → ℝ :=
  fun i => scaleConjVec n i * ZPhi.evalConj (u i)

def bZPhi (n : ℕ) (u v : Fin (n + 1) → ZPhi) : ZPhi :=
  ⟨0, 1⟩ * u 0 * v 0 - ∑ i : Fin n, u i.succ * v i.succ

def bForm (n : ℕ) (x y : Fin (n + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

theorem bForm_self (n : ℕ) (x : Fin (n + 1) → ℝ) : bForm n x x = form n x := by
  simp [bForm, form, sq]

theorem bForm_embed (n : ℕ) (u v : Fin (n + 1) → ZPhi) :
    bForm n (embedVec n u) (embedVec n v) = ZPhi.eval (bZPhi n u v) := by
  unfold bForm bZPhi embedVec scaleVec
  have hphi : ZPhi.eval ⟨0, 1⟩ = Real.goldenRatio := by simp [ZPhi.eval]
  have hsq : Real.sqrt Real.goldenRatio * Real.sqrt Real.goldenRatio = Real.goldenRatio :=
    Real.mul_self_sqrt Real.goldenRatio_pos.le
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, map_sub, map_mul, map_sum, hphi]
  linear_combination (ZPhi.eval (u 0) * ZPhi.eval (v 0)) * hsq

theorem eucl_embedConj (n : ℕ) (u v : Fin (n + 1) → ZPhi) :
    -(∑ j : Fin (n + 1), embedConjVec n u j * embedConjVec n v j) =
      ZPhi.evalConj (bZPhi n u v) := by
  rw [Fin.sum_univ_succ]
  unfold bZPhi embedConjVec scaleConjVec
  have hpsi : ZPhi.evalConj ⟨0, 1⟩ = Real.goldenConj := by
    rw [ZPhi.evalConj_apply]; simp
  have hneg : 0 ≤ -Real.goldenConj := neg_nonneg.mpr Real.goldenConj_neg.le
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, map_sub, map_mul, map_sum, hpsi]
  have hsq : Real.sqrt (-Real.goldenConj) * Real.sqrt (-Real.goldenConj) = -Real.goldenConj :=
    Real.mul_self_sqrt hneg
  calc -(Real.sqrt (-Real.goldenConj) * ZPhi.evalConj (u 0) *
          (Real.sqrt (-Real.goldenConj) * ZPhi.evalConj (v 0)) +
          ∑ i : Fin n, ZPhi.evalConj (u i.succ) * ZPhi.evalConj (v i.succ))
      = -((Real.sqrt (-Real.goldenConj) * Real.sqrt (-Real.goldenConj)) *
          (ZPhi.evalConj (u 0) * ZPhi.evalConj (v 0))) -
          ∑ i : Fin n, ZPhi.evalConj (u i.succ) * ZPhi.evalConj (v i.succ) := by ring
    _ = Real.goldenConj * ZPhi.evalConj (u 0) * ZPhi.evalConj (v 0) -
          ∑ i : Fin n, ZPhi.evalConj (u i.succ) * ZPhi.evalConj (v i.succ) := by rw [hsq]; ring

theorem anisotropy_product_bound (n : ℕ) {u : Fin (n + 1) → ZPhi} (hu : u ≠ 0)
    {w : Fin (n + 1) → ℝ} (hw : form n w = form n (embedVec n u)) :
    1 ≤ (∑ j : Fin (n + 1), w j ^ 2) * (∑ j : Fin (n + 1), embedConjVec n u j ^ 2) := by
  have hex : ∃ j : Fin (n + 1), u j ≠ 0 := by
    by_contra hall
    exact hu (funext fun j => Classical.not_not.mp fun hne => hall ⟨j, hne⟩)
  obtain ⟨j0, hj0⟩ := hex
  have hpos_j0 : 0 < embedConjVec n u j0 ^ 2 := by
    apply sq_pos_of_ne_zero
    unfold embedConjVec
    refine mul_ne_zero (scaleConjVec_pos n j0).ne' ?_
    intro h0
    exact hj0 (ZPhi.evalConj_injective (by simpa using h0))
  have hsum_pos : 0 < ∑ j : Fin (n + 1), embedConjVec n u j ^ 2 :=
    lt_of_lt_of_le hpos_j0 (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ j0))
  have hb_ne : bZPhi n u u ≠ 0 := by
    intro hb0
    have := eucl_embedConj n u u
    simp only [← sq] at this
    rw [hb0, map_zero] at this
    linarith
  have h1 := ZPhi.one_le_abs_eval_mul_evalConj hb_ne
  have he1 : ZPhi.eval (bZPhi n u u) = form n w := by
    rw [← bForm_embed, bForm_self, hw]
  have he2 : ZPhi.evalConj (bZPhi n u u) = -(∑ j : Fin (n + 1), embedConjVec n u j ^ 2) := by
    rw [← eucl_embedConj]; simp [sq]
  rw [he1, he2, abs_neg, abs_of_pos hsum_pos] at h1
  have hform_le : |form n w| ≤ ∑ j : Fin (n + 1), w j ^ 2 := by
    rw [Fin.sum_univ_succ]
    unfold form
    have hs1 : 0 ≤ w 0 ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ ∑ i : Fin n, w i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [abs_le]
    constructor <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hform_le hsum_pos.le)

-- Block 3: Explicit Lorentz boost sending x in Hyp n to e_0
def boostMat (n : ℕ) (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (x 0) (fun j' => -x j'.succ) j)
      (fun i' => Fin.cases (-x i'.succ)
        (fun j' => (if i' = j' then (1 : ℝ) else 0) + (x i'.succ * x j'.succ) / (x 0 + 1)) j)
      i

def boostInvMat (n : ℕ) (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (x 0) (fun j' => x j'.succ) j)
      (fun i' => Fin.cases (x i'.succ)
        (fun j' => (if i' = j' then (1 : ℝ) else 0) + (x i'.succ * x j'.succ) / (x 0 + 1)) j)
      i

theorem boostMat_mulVec_self {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n) :
    (boostMat n x).mulVec x = Pi.single 0 1 := by
  obtain ⟨hf, hx0⟩ := hx
  unfold form at hf
  have hden : x 0 + 1 ≠ 0 := by linarith
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [Matrix.mulVec, dotProduct, boostMat, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, Pi.single_eq_same]
    linarith [sq (x 0), show ∑ j : Fin n, -x j.succ * x j.succ = -∑ j : Fin n, x j.succ ^ 2 by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring]
  · simp only [Matrix.mulVec, dotProduct, boostMat, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i')]
    have hsum : ∑ j : Fin n, ((if i' = j then (1 : ℝ) else 0) +
        x i'.succ * x j.succ / (x 0 + 1)) * x j.succ =
        x i'.succ + (x i'.succ / (x 0 + 1)) * ∑ j : Fin n, x j.succ ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have hss : ∑ j : Fin n, x j.succ ^ 2 = x 0 ^ 2 - 1 := by linarith
    rw [hss]
    field_simp [hden]
    ring

theorem boostMat_preserves_form {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n)
    (z : Fin (n + 1) → ℝ) : form n ((boostMat n x).mulVec z) = form n z := by
  obtain ⟨hf, hx0⟩ := hx
  unfold form at hf ⊢
  have hden : x 0 + 1 ≠ 0 := by linarith
  have hss : ∑ j : Fin n, x j.succ ^ 2 = x 0 ^ 2 - 1 := by linarith
  set S : ℝ := ∑ j : Fin n, x j.succ * z j.succ
  have h0 : ((boostMat n x).mulVec z) 0 = x 0 * z 0 - S := by
    simp only [Matrix.mulVec, dotProduct, boostMat, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, S]
    have : ∑ j : Fin n, -x j.succ * z j.succ = -∑ j : Fin n, x j.succ * z j.succ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hi : ∀ i' : Fin n, ((boostMat n x).mulVec z) i'.succ =
      z i'.succ + (-z 0 + S / (x 0 + 1)) * x i'.succ := by
    intro i'
    simp only [Matrix.mulVec, dotProduct, boostMat, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ j : Fin n, ((if i' = j then (1 : ℝ) else 0) +
        x i'.succ * x j.succ / (x 0 + 1)) * z j.succ =
        z i'.succ + (S / (x 0 + 1)) * x i'.succ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp
      · dsimp only [S]
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  rw [h0]
  simp_rw [hi]
  set α : ℝ := -z 0 + S / (x 0 + 1)
  have hsq_sum : ∑ i : Fin n, (z i.succ + α * x i.succ) ^ 2 =
      (∑ i : Fin n, z i.succ ^ 2) + 2 * α * S + α ^ 2 * (x 0 ^ 2 - 1) := by
    have : ∀ i : Fin n, (z i.succ + α * x i.succ) ^ 2 =
        z i.succ ^ 2 + (2 * α * (x i.succ * z i.succ) + α ^ 2 * x i.succ ^ 2) := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hss]
    simp only [S]; ring
  rw [hsq_sum]
  dsimp only [α]
  field_simp [hden]
  ring

theorem boostInvMat_mul_boostMat {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n) :
    boostInvMat n x * boostMat n x = 1 := by
  obtain ⟨hf, hx0⟩ := hx
  unfold form at hf
  have hden : x 0 + 1 ≠ 0 := by linarith
  have hss : ∑ k : Fin n, x k.succ ^ 2 = x 0 ^ 2 - 1 := by linarith
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [boostInvMat, boostMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
    have : ∑ k : Fin n, x k.succ * -x k.succ = -∑ k : Fin n, x k.succ ^ 2 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hss]; ring
  · simp only [boostInvMat, boostMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      (Fin.succ_ne_zero j').symm, ↓reduceIte]
    have hsum : ∑ k : Fin n, x k.succ *
        ((if k = j' then (1 : ℝ) else 0) + x k.succ * x j'.succ / (x 0 + 1)) =
        x j'.succ + (x j'.succ / (x 0 + 1)) * (x 0 ^ 2 - 1) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [← hss, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; field_simp [hden]; ring
  · simp only [boostInvMat, boostMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_ne_zero i', ↓reduceIte]
    have hsum : ∑ k : Fin n,
        ((if i' = k then (1 : ℝ) else 0) + x i'.succ * x k.succ / (x 0 + 1)) * -x k.succ =
        -x i'.succ - (x i'.succ / (x 0 + 1)) * (x 0 ^ 2 - 1) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin n, (if i' = k then (1 : ℝ) else 0) * -x k.succ = -x i'.succ := by simp
      have h2 : ∑ k : Fin n, x i'.succ * x k.succ / (x 0 + 1) * -x k.succ =
          -(x i'.succ / (x 0 + 1)) * ∑ k : Fin n, x k.succ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, hss]; ring
    rw [hsum]; field_simp [hden]; ring
  · simp only [boostInvMat, boostMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_inj]
    have hsum : ∑ k : Fin n,
        ((if i' = k then (1 : ℝ) else 0) + x i'.succ * x k.succ / (x 0 + 1)) *
        ((if k = j' then (1 : ℝ) else 0) + x k.succ * x j'.succ / (x 0 + 1)) =
        (if i' = j' then (1 : ℝ) else 0) +
        2 * (x i'.succ * x j'.succ / (x 0 + 1)) +
        (x i'.succ * x j'.succ / (x 0 + 1) ^ 2) * (x 0 ^ 2 - 1) := by
      have hexp : ∀ k : Fin n,
          ((if i' = k then (1 : ℝ) else 0) + x i'.succ * x k.succ / (x 0 + 1)) *
          ((if k = j' then (1 : ℝ) else 0) + x k.succ * x j'.succ / (x 0 + 1)) =
          (if i' = k then (1 : ℝ) else 0) * (if k = j' then (1 : ℝ) else 0) +
          ((if i' = k then (1 : ℝ) else 0) * (x k.succ * x j'.succ / (x 0 + 1)) +
           (if k = j' then (1 : ℝ) else 0) * (x i'.succ * x k.succ / (x 0 + 1)) +
           (x i'.succ * x j'.succ / (x 0 + 1) ^ 2) * x k.succ ^ 2) := fun k => by
        field_simp [hden]; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin n, (if i' = k then (1 : ℝ) else 0) * (if k = j' then (1 : ℝ) else 0) =
          if i' = j' then 1 else 0 := by simp
      have s2 : ∑ k : Fin n, (if i' = k then (1 : ℝ) else 0) * (x k.succ * x j'.succ / (x 0 + 1)) =
          x i'.succ * x j'.succ / (x 0 + 1) := by simp
      have s3 : ∑ k : Fin n, (if k = j' then (1 : ℝ) else 0) * (x i'.succ * x k.succ / (x 0 + 1)) =
          x i'.succ * x j'.succ / (x 0 + 1) := by simp
      rw [s1, s2, s3, ← Finset.mul_sum, hss]
      ring
    rw [hsum]
    by_cases hij : i' = j' <;> simp [hij] <;> field_simp [hden] <;> ring

theorem boostMat_mul_boostInvMat {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n) :
    boostMat n x * boostInvMat n x = 1 := by
  let y : Fin (n + 1) → ℝ := Fin.cons (x 0) (fun i => -x i.succ)
  have hy : y ∈ Hyp n := by
    refine ⟨?_, by simpa [y] using hx.2⟩
    simpa [y, form] using hx.1
  have heq1 : boostInvMat n y = boostMat n x := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [boostInvMat, boostMat, y]
  have heq2 : boostMat n y = boostInvMat n x := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [boostInvMat, boostMat, y]
  simpa [heq1, heq2] using boostInvMat_mul_boostMat hy

theorem boostMat_abs_det {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n) :
    |(boostMat n x).det| = 1 := by
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ => (-1 : ℝ)))
  have hJJ : J * J = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i : Fin (n + 1) => Fin.cons (1 : ℝ) (fun _ => (-1 : ℝ)) i *
        Fin.cons (1 : ℝ) (fun _ => (-1 : ℝ)) i) = fun _ => (1 : ℝ) := by
      funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> norm_num
    rw [this, Matrix.diagonal_one]
  have hJdet : J.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hJJ
  have hform_J : ∀ u v : Fin (n + 1) → ℝ, dotProduct u (J.mulVec v) = bForm n u v := by
    intro u v
    simp only [J, bForm, dotProduct, Fin.sum_univ_succ, Matrix.mulVec_diagonal,
      Fin.cons_zero, Fin.cons_succ]
    have : ∑ i : Fin n, u i.succ * (-1 * v i.succ) = -∑ i : Fin n, u i.succ * v i.succ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hpres_b : ∀ u v : Fin (n + 1) → ℝ,
      bForm n ((boostMat n x).mulVec u) ((boostMat n x).mulVec v) = bForm n u v := by
    intro u v
    have hpol : ∀ a b : Fin (n + 1) → ℝ,
        2 * bForm n a b = form n (a + b) - form n a - form n b := by
      intro a b
      simp only [bForm, form, Pi.add_apply, mul_sub]
      have : ∑ i : Fin n, (a i.succ + b i.succ) ^ 2 =
          (∑ i : Fin n, a i.succ ^ 2) + (∑ i : Fin n, b i.succ ^ 2) +
          2 * ∑ i : Fin n, a i.succ * b i.succ := by
        have h1 : ∀ i : Fin n, (a i.succ + b i.succ) ^ 2 =
            a i.succ ^ 2 + b i.succ ^ 2 + 2 * (a i.succ * b i.succ) := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this]; ring
    have := hpol ((boostMat n x).mulVec u) ((boostMat n x).mulVec v)
    rw [← Matrix.mulVec_add, boostMat_preserves_form hx, boostMat_preserves_form hx,
      boostMat_preserves_form hx, ← hpol u v] at this
    linarith
  have hGJG : (boostMat n x).transpose * J * boostMat n x = J := by
    ext i j
    have hl : dotProduct ((boostMat n x).mulVec (Pi.single i 1))
        (J.mulVec ((boostMat n x).mulVec (Pi.single j 1))) =
        ((boostMat n x).transpose * J * boostMat n x) i j := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.col_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hr : dotProduct (Pi.single i (1 : ℝ)) (J.mulVec (Pi.single j 1)) = J i j := by
      rw [Matrix.mulVec_single_one]
      simp [dotProduct, Pi.single_apply]
    have h' := hpres_b (Pi.single i 1) (Pi.single j 1)
    rw [← hform_J, ← hform_J] at h'
    rw [← hl, h', hr]
  have hdet := congrArg Matrix.det hGJG
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hsq : (boostMat n x).det ^ 2 = 1 := by
    apply mul_right_cancel₀ hJdet
    calc (boostMat n x).det ^ 2 * J.det
        = (boostMat n x).det * J.det * (boostMat n x).det := by ring
      _ = 1 * J.det := by rw [hdet, one_mul]
  have habs_sq : |(boostMat n x).det| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp habs_sq

-- Block 4: Minkowski Orthogonal Box and Short Frame Extraction
abbrev Idx (n : ℕ) : Type := Fin (n + 1) ⊕ Fin (n + 1)

def intLat (n : ℕ) : AddSubgroup (Idx n → ℝ) where
  carrier := {v | ∀ idx, ∃ z : ℤ, (z : ℝ) = v idx}
  zero_mem' idx := ⟨0, by simp⟩
  add_mem' {a b} ha hb idx := by
    obtain ⟨za, hza⟩ := ha idx
    obtain ⟨zb, hzb⟩ := hb idx
    exact ⟨za + zb, by push_cast; rw [hza, hzb]; rfl⟩
  neg_mem' {a} ha idx := by
    obtain ⟨za, hza⟩ := ha idx
    exact ⟨-za, by push_cast; rw [hza]; rfl⟩

instance intLat_countable (n : ℕ) : Countable (intLat n) := by
  let f : (Idx n → ℤ) → intLat n := fun z => ⟨fun idx => (z idx : ℝ), fun idx => ⟨z idx, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨v, hv⟩
    let z : Idx n → ℤ := fun idx => (hv idx).choose
    have hz : ∀ idx, (z idx : ℝ) = v idx := fun idx => (hv idx).choose_spec
    exact ⟨z, Subtype.ext (funext hz)⟩
  exact hf.countable

theorem intLat_fundamentalDomain (n : ℕ) :
    IsAddFundamentalDomain (intLat n)
      (Set.univ.pi fun _ : Idx n => Set.Ico (0 : ℝ) 1)
      (volume : Measure (Idx n → ℝ)) := by
  refine IsAddFundamentalDomain.mk' ?_ fun x => ?_
  · exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  · refine ⟨⟨fun i => -(⌊x i⌋ : ℝ), fun i => ⟨-⌊x i⌋, by simp⟩⟩, ?_, ?_⟩
    · intro i _
      change (-(⌊x i⌋ : ℝ)) + x i ∈ Set.Ico (0 : ℝ) 1
      refine ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    · rintro ⟨y, hy⟩ hmem
      ext i
      obtain ⟨z, hz⟩ := hy i
      have hi : y i + x i ∈ Set.Ico (0 : ℝ) 1 := hmem i (Set.mem_univ i)
      rw [← hz] at hi
      have hfl : ⌊x i⌋ = -z := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hi.1], by push_cast; linarith [hi.2]⟩
      change y i = -(⌊x i⌋ : ℝ)
      rw [← hz, hfl]; simp

def B0 (n : ℕ) : Matrix (Idx n) (Idx n) ℝ :=
  let D1 := Matrix.diagonal (scaleVec n)
  let D2 := Matrix.diagonal (scaleConjVec n)
  Matrix.fromBlocks D1 (Real.goldenRatio • D1) D2 (Real.goldenConj • D2)

theorem B0_det_ne_zero (n : ℕ) : (B0 n).det ≠ 0 := by
  let d1_inv : Fin (n + 1) → ℝ := fun i => (scaleVec n i)⁻¹
  let d2_inv : Fin (n + 1) → ℝ := fun i => (scaleConjVec n i)⁻¹
  let D1 := Matrix.diagonal (scaleVec n)
  let D2 := Matrix.diagonal (scaleConjVec n)
  let D1i := Matrix.diagonal d1_inv
  let D2i := Matrix.diagonal d2_inv
  have hD1 : D1i * D1 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => d1_inv i * scaleVec n i) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (scaleVec_pos n i).ne'
    rw [this, Matrix.diagonal_one]
  have hD2 : D2i * D2 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => d2_inv i * scaleConjVec n i) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (scaleConjVec_pos n i).ne'
    rw [this, Matrix.diagonal_one]
  have hdiff : Real.goldenRatio - Real.goldenConj ≠ 0 := by
    have h1 := Real.one_lt_goldenRatio
    have h2 := Real.goldenConj_neg
    linarith
  let δ := (Real.goldenRatio - Real.goldenConj)⁻¹
  let B0i : Matrix (Idx n) (Idx n) ℝ :=
    Matrix.fromBlocks
      ((-Real.goldenConj * δ) • D1i) ((Real.goldenRatio * δ) • D2i)
      (δ • D1i) ((-δ) • D2i)
  have hmul : B0i * B0 n = 1 := by
    dsimp only [B0i, B0]
    dsimp only [D1, D2] at hD1 hD2
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.smul_mul, hD1, hD2, ← add_smul]
      have : -Real.goldenConj * δ + Real.goldenRatio * δ = 1 := by
        dsimp only [δ]; field_simp [hdiff]; ring
      rw [this, one_smul]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD1, hD2, ← add_smul]
      have : Real.goldenRatio * (-Real.goldenConj * δ) +
          Real.goldenConj * (Real.goldenRatio * δ) = 0 := by ring
      rw [this, zero_smul]
    · simp only [Matrix.smul_mul, hD1, hD2, ← add_smul]
      have : δ + -δ = 0 := by ring
      rw [this, zero_smul]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD1, hD2, ← add_smul]
      have : Real.goldenRatio * δ + Real.goldenConj * -δ = 1 := by
        dsimp only [δ]; field_simp [hdiff]; ring
      rw [this, one_smul]
  exact Matrix.det_ne_zero_of_left_inverse hmul

theorem B0_mulVec_int (n : ℕ) (p q : Fin (n + 1) → ℤ) :
    (B0 n).mulVec (Sum.elim (fun i => (p i : ℝ)) (fun i => (q i : ℝ))) =
      Sum.elim (embedVec n (fun i => ⟨p i, q i⟩)) (embedConjVec n (fun i => ⟨p i, q i⟩)) := by
  dsimp only [B0]
  rw [Matrix.fromBlocks_mulVec]
  congr 1 <;> ext i <;>
    (simp [embedVec, embedConjVec, ZPhi.eval, ZPhi.evalConj_apply, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal]; ring)

theorem exists_orth_mat {n k : ℕ} (hk : k < n + 1) (w : Fin k → Fin (n + 1) → ℝ) :
    ∃ Qw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      |Qw.det| = 1 ∧
      (∀ z : Fin (n + 1) → ℝ, ∑ j : Fin (n + 1), ((Qw.transpose.mulVec z) j) ^ 2 =
        ∑ r : Fin (n + 1), z r ^ 2) ∧
      (∀ a : Fin k, (Qw.transpose.mulVec (w a)) 0 = 0) := by
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun q a => ∑ r : Fin (n + 1), q r * w a r
      map_add' := fun q1 q2 => by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by ext a; simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_fin_fun] using hk
  have hex_q0 : ∃ q0 ∈ LinearMap.ker L, q0 ≠ 0 := by
    by_contra hall
    apply hker
    ext q
    simp only [Submodule.mem_bot]
    constructor
    · intro hq
      exact Classical.not_not.mp fun hne => hall ⟨q, hq, hne⟩
    · rintro rfl
      exact Submodule.zero_mem _
  obtain ⟨q0, hq0_ker, hq0_ne⟩ := hex_q0
  have hex_r : ∃ r : Fin (n + 1), q0 r ≠ 0 := by
    by_contra hall
    exact hq0_ne (funext fun r => Classical.not_not.mp fun hne => hall ⟨r, hne⟩)
  obtain ⟨r0, hr0⟩ := hex_r
  have hsq_pos : 0 < ∑ r : Fin (n + 1), q0 r ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hr0)
      (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ r0))
  let s : ℝ := Real.sqrt (∑ r : Fin (n + 1), q0 r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
  let q1 : Fin (n + 1) → ℝ := fun r => q0 r / s
  have hq1_norm : ∑ r : Fin (n + 1), q1 r ^ 2 = 1 := by
    dsimp only [q1]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hsq_pos.le, div_self hsq_pos.ne']
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun _ => WithLp.toLp 2 q1
  have hon : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : (⟨i, hi⟩ : ({0} : Set (Fin (n + 1)))) = ⟨j, hj⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, v, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    simpa [sq] using hq1_norm
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
    simp
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hon
  have hb_zero : b 0 = WithLp.toLp 2 q1 := hb0 0 (Set.mem_singleton 0)
  let Qw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r j => (b j).ofLp r
  have hQtQ : Qw.transpose * Qw = 1 := by
    ext i j
    have h := b.inner_eq_ite i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    simpa [Qw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm] using h
  have hdet_sq : Qw.det ^ 2 = 1 := by
    have := congrArg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    linarith [sq Qw.det]
  have habs_det : |Qw.det| = 1 := by
    have : |Qw.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, hdet_sq, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp this
  refine ⟨Qw, habs_det, ?_, ?_⟩
  · intro z
    let z_lp : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 z
    have hparseval := b.sum_inner_mul_inner z_lp z_lp
    have hlhs : ∑ j : Fin (n + 1), inner ℝ z_lp (b j) * inner ℝ (b j) z_lp =
        ∑ j : Fin (n + 1), ((Qw.transpose.mulVec z) j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Qw, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, z_lp, sq]
      have h1 : ∑ r : Fin (n + 1), (b j).ofLp r * z r = ∑ r : Fin (n + 1), z r * (b j).ofLp r :=
        Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h1]
    have hrhs : inner ℝ z_lp z_lp = ∑ r : Fin (n + 1), z r ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, z_lp, sq]
    linarith
  · intro a
    have hLa : L q0 a = 0 := by
      have : L q0 = 0 := LinearMap.mem_ker.mp hq0_ker
      exact congrFun this a
    simp only [Qw, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      hb_zero, WithLp.ofLp_toLp, q1]
    have : ∑ r : Fin (n + 1), q0 r / s * w a r = (∑ r : Fin (n + 1), q0 r * w a r) / s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [this]
    change L q0 a / s = 0
    rw [hLa, zero_div]

theorem minkowski_box_sum {n : ℕ} {M : Matrix (Idx n) (Idx n) ℝ} (hM : M.det ≠ 0)
    {r : Idx n → ℝ} (hr : ∀ idx, 0 < r idx)
    (hprod : |M.det| < ∏ idx : Idx n, r idx) :
    ∃ p q : Fin (n + 1) → ℤ,
      (p ≠ 0 ∨ q ≠ 0) ∧
      ∀ idx : Idx n,
        |(M.mulVec (Sum.elim (fun i => (p i : ℝ)) (fun i => (q i : ℝ)))) idx| ≤ r idx := by
  let f : (Idx n → ℝ) →ₗ[ℝ] (Idx n → ℝ) := Matrix.toLin' M
  have hf_det : LinearMap.det f = M.det := LinearMap.det_toLin' M
  have hf_ne : LinearMap.det f ≠ 0 := by rwa [hf_det]
  let box : Set (Idx n → ℝ) := Set.Icc (-r) r
  let s : Set (Idx n → ℝ) := f ⁻¹' box
  have hs_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    change f (-v) ∈ Set.Icc (-r) r
    rw [map_neg]
    refine ⟨fun idx => ?_, fun idx => ?_⟩
    · have := hv.2 idx; simp only [Pi.neg_apply] at this ⊢; linarith
    · have := hv.1 idx; simp only [Pi.neg_apply] at this ⊢; linarith
  have hs_conv : Convex ℝ s := (convex_Icc (-r) r).linear_preimage f
  let F : Set (Idx n → ℝ) := Set.univ.pi fun _ : Idx n => Set.Ico (0 : ℝ) 1
  have hvol_F : volume F = 1 := by
    rw [Real.volume_pi_Ico]; simp
  have hvol_box : volume box =
      (2 : ENNReal) ^ Fintype.card (Idx n) * ENNReal.ofReal (∏ idx : Idx n, r idx) := by
    rw [Real.volume_Icc_pi]
    have h1 : (∏ idx : Idx n, ENNReal.ofReal (r idx - (-r) idx)) =
        ENNReal.ofReal (∏ idx : Idx n, (2 * r idx)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun idx _ => by linarith [hr idx]]
      refine Finset.prod_congr rfl fun idx _ => by
        congr 1; simp only [Pi.neg_apply]; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hM
  have hvol_lt : volume F * 2 ^ Module.finrank ℝ (Idx n → ℝ) < volume s := by
    dsimp only [s]
    rw [hvol_F, one_mul, Module.finrank_pi (R := ℝ),
      Measure.addHaar_preimage_linearMap volume hf_ne box, hf_det, hvol_box]
    have hgt : (1 : ENNReal) < ENNReal.ofReal (|M.det|⁻¹) * ENNReal.ofReal (∏ idx, r idx) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le), ENNReal.one_lt_ofReal,
        inv_mul_eq_div, one_lt_div hdet_pos]
      exact hprod
    calc (2 : ENNReal) ^ Fintype.card (Idx n)
        = 1 * (2 : ENNReal) ^ Fintype.card (Idx n) := (one_mul _).symm
      _ < (ENNReal.ofReal |M.det|⁻¹ * ENNReal.ofReal (∏ idx, r idx)) *
            (2 : ENNReal) ^ Fintype.card (Idx n) := by
          rw [ENNReal.mul_lt_mul_iff_left (pow_ne_zero _ (by norm_num))
            (ENNReal.pow_ne_top (by norm_num))]
          exact hgt
      _ = ENNReal.ofReal |M.det⁻¹| *
            ((2 : ENNReal) ^ Fintype.card (Idx n) * ENNReal.ofReal (∏ idx, r idx)) := by
          rw [abs_inv]; ring
  obtain ⟨⟨v, hv⟩, hne, hvs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (intLat_fundamentalDomain n) hs_symm hs_conv hvol_lt
  have hv_ne : v ≠ 0 := fun h => hne (Subtype.ext h)
  let z : Idx n → ℤ := fun idx => (hv idx).choose
  have hz : ∀ idx, (z idx : ℝ) = v idx := fun idx => (hv idx).choose_spec
  let p : Fin (n + 1) → ℤ := fun i => z (Sum.inl i)
  let q : Fin (n + 1) → ℤ := fun i => z (Sum.inr i)
  have hv_eq : v = Sum.elim (fun i => (p i : ℝ)) (fun i => (q i : ℝ)) := by
    ext idx; cases idx with
    | inl i => exact (hz (Sum.inl i)).symm
    | inr i => exact (hz (Sum.inr i)).symm
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h0
    have hp0 : p = 0 := Classical.not_not.mp fun hp => h0 (Or.inl hp)
    have hq0 : q = 0 := Classical.not_not.mp fun hq => h0 (Or.inr hq)
    apply hv_ne
    ext idx
    rw [hv_eq]
    cases idx <;> simp [hp0, hq0]
  refine ⟨p, q, hpq_ne, fun idx => ?_⟩
  rw [← hv_eq]
  exact abs_le.mpr ⟨hvs.1 idx, hvs.2 idx⟩

-- Block 4b: Successive Frame Extraction
def epsBox (n : ℕ) : ℝ := 1 / (2 * ((n + 1 : ℕ) : ℝ))

theorem epsBox_pos (n : ℕ) : 0 < epsBox n := by
  unfold epsBox; positivity

theorem sum_epsBox_sq_le (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (epsBox n) ^ 2 ≤ 1 / 4 := by
  unfold epsBox
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 =
      1 / (4 * ((n + 1 : ℕ) : ℝ)) := by field_simp [hne]; ring
  rw [heq]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

def RBox (n : ℕ) : ℝ := |(B0 n).det| / (epsBox n) ^ (Fintype.card (Idx n) - 1) + 1

theorem RBox_pos (n : ℕ) : 0 < RBox n := by
  unfold RBox
  have h1 : 0 ≤ |(B0 n).det| / (epsBox n) ^ (Fintype.card (Idx n) - 1) :=
    div_nonneg (abs_nonneg _) (pow_nonneg (epsBox_pos n).le _)
  linarith

def entryBound (n : ℕ) : ℝ := RBox n + 1

theorem one_le_entryBound (n : ℕ) : 1 ≤ entryBound n := by
  unfold entryBound; linarith [RBox_pos n]

theorem extract_next_short {n k : ℕ} (hk : k < n + 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n)
    (u_prev : Fin k → Fin (n + 1) → ZPhi) :
    ∃ u : Fin (n + 1) → ZPhi,
      embedVec n u ∉ Submodule.span ℝ (Set.range fun a : Fin k => embedVec n (u_prev a)) ∧
      (∀ i : Fin (n + 1), |((boostMat n x).mulVec (embedVec n u)) i| ≤ entryBound n) ∧
      (∀ i : Fin (n + 1), |embedConjVec n u i| ≤ 1) := by
  let w : Fin k → Fin (n + 1) → ℝ := fun a => (boostMat n x).mulVec (embedVec n (u_prev a))
  obtain ⟨Qw, hQw_det, hQw_norm, hQw_orth⟩ := exists_orth_mat hk w
  let Q : Matrix (Idx n) (Idx n) ℝ := Matrix.fromBlocks Qw 0 0 1
  let Gbig : Matrix (Idx n) (Idx n) ℝ := Matrix.fromBlocks (boostMat n x) 0 0 1
  let M : Matrix (Idx n) (Idx n) ℝ := Q.transpose * (Gbig * B0 n)
  have hQ_det : |Q.det| = 1 := by
    dsimp only [Q]; rw [Matrix.det_fromBlocks_one₂₂]; simpa using hQw_det
  have hG_det : |Gbig.det| = 1 := by
    dsimp only [Gbig]; rw [Matrix.det_fromBlocks_one₂₂]; simpa using boostMat_abs_det hx
  have hM_abs : |M.det| = |(B0 n).det| := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, hQ_det, hG_det,
      one_mul, one_mul]
  have hM_ne : M.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hM_abs
    exact B0_det_ne_zero n (abs_eq_zero.mp hM_abs.symm)
  let r : Idx n → ℝ := fun idx => if idx = Sum.inl 0 then RBox n else epsBox n
  have hr_pos : ∀ idx, 0 < r idx := by
    intro idx; dsimp only [r]; split_ifs
    · exact RBox_pos n
    · exact epsBox_pos n
  have hprod : |M.det| < ∏ idx : Idx n, r idx := by
    let idx0 : Idx n := Sum.inl 0
    rw [hM_abs]
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ idx0)]
    have hr0 : r idx0 = RBox n := by simp [r, idx0]
    have hrest : ∏ idx ∈ Finset.univ.erase idx0, r idx =
        (epsBox n) ^ (Fintype.card (Idx n) - 1) := by
      have hcongr : ∏ idx ∈ Finset.univ.erase idx0, r idx =
          ∏ _ ∈ Finset.univ.erase idx0, epsBox n := by
        refine Finset.prod_congr rfl fun idx hidx => ?_
        have hne : idx ≠ idx0 := (Finset.mem_erase.mp hidx).1
        simp [idx0] at hne
        simp [r, hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    rw [hr0, hrest]
    unfold RBox
    have heps_pow : 0 < (epsBox n) ^ (Fintype.card (Idx n) - 1) :=
      pow_pos (epsBox_pos n) _
    rw [add_mul, div_mul_cancel₀ _ heps_pow.ne', one_mul]
    linarith
  obtain ⟨p, q, hpq_ne, hbox⟩ := minkowski_box_sum hM_ne hr_pos hprod
  let u : Fin (n + 1) → ZPhi := fun i => ⟨p i, q i⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    rcases hpq_ne with hp | hq
    · apply hp; ext i; exact congrArg ZPhi.p (congrFun hu0 i)
    · apply hq; ext i; exact congrArg ZPhi.q (congrFun hu0 i)
  let wu : Fin (n + 1) → ℝ := (boostMat n x).mulVec (embedVec n u)
  have hM_vec : M.mulVec (Sum.elim (fun i => (p i : ℝ)) (fun i => (q i : ℝ))) =
      Sum.elim (Qw.transpose.mulVec wu) (embedConjVec n u) := by
    dsimp only [M, Q, Gbig]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, B0_mulVec_int]
    change (Matrix.fromBlocks Qw 0 0 1).transpose.mulVec
      ((Matrix.fromBlocks (boostMat n x) 0 0 1).mulVec
        (Sum.elim (embedVec n u) (embedConjVec n u))) = _
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
    simp [Matrix.fromBlocks_mulVec, wu]
  have hbox_w0 : |(Qw.transpose.mulVec wu) 0| ≤ RBox n := by
    have := hbox (Sum.inl 0); rw [hM_vec] at this; simpa [r] using this
  have hbox_ws : ∀ j : Fin n, |(Qw.transpose.mulVec wu) j.succ| ≤ epsBox n := by
    intro j
    have := hbox (Sum.inl j.succ); rw [hM_vec] at this
    have hne : (Sum.inl j.succ : Idx n) ≠ Sum.inl 0 := fun h => Fin.succ_ne_zero j (Sum.inl.inj h)
    simpa [r, hne] using this
  have hbox_z : ∀ i : Fin (n + 1), |embedConjVec n u i| ≤ epsBox n := by
    intro i
    have := hbox (Sum.inr i); rw [hM_vec] at this
    simpa [r] using this
  have heps_le_one : epsBox n ≤ 1 := by
    unfold epsBox
    have : (1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    exact div_le_one_of_le₀ this (by positivity)
  have hsum_ws : ∑ j : Fin n, ((Qw.transpose.mulVec wu) j.succ) ^ 2 ≤ 1 / 4 := by
    have hle : ∑ j : Fin n, ((Qw.transpose.mulVec wu) j.succ) ^ 2 ≤
        ∑ _ : Fin n, (epsBox n) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbox_ws j) 2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    have hn_le : (n : ℝ) * (epsBox n) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * (epsBox n) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast Nat.le_succ n
    exact (hle.trans hn_le).trans (sum_epsBox_sq_le n)
  have hsum_z : ∑ i : Fin (n + 1), (embedConjVec n u i) ^ 2 ≤ 1 / 4 := by
    have hle : ∑ i : Fin (n + 1), (embedConjVec n u i) ^ 2 ≤
        ∑ _ : Fin (n + 1), (epsBox n) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbox_z i) 2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    exact hle.trans (sum_epsBox_sq_le n)
  refine ⟨u, ?_, ?_, fun i => (hbox_z i).trans heps_le_one⟩
  · intro hmem
    let φ0 : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (0 : Fin (n + 1))).comp
        (Matrix.toLin' (Qw.transpose * boostMat n x))
    have hspan_ker : Submodule.span ℝ (Set.range fun a : Fin k => embedVec n (u_prev a)) ≤
        LinearMap.ker φ0 := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change ((Qw.transpose * boostMat n x).mulVec (embedVec n (u_prev a))) 0 = 0
      rw [← Matrix.mulVec_mulVec]
      exact hQw_orth a
    have hw0_zero : (Qw.transpose.mulVec wu) 0 = 0 := by
      have hker : φ0 (embedVec n u) = 0 := hspan_ker hmem
      change ((Qw.transpose * boostMat n x).mulVec (embedVec n u)) 0 = 0 at hker
      rwa [← Matrix.mulVec_mulVec] at hker
    have hsum_wu : ∑ r : Fin (n + 1), wu r ^ 2 ≤ 1 / 4 := by
      rw [← hQw_norm wu, Fin.sum_univ_succ, hw0_zero]
      linarith
    have haniso := anisotropy_product_bound n hu_ne (boostMat_preserves_form hx (embedVec n u))
    have hwu_nonneg : 0 ≤ ∑ r : Fin (n + 1), wu r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz_nonneg : 0 ≤ ∑ i : Fin (n + 1), embedConjVec n u i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · intro i
    have hi_sq : wu i ^ 2 ≤ (entryBound n) ^ 2 := by
      have h1 : wu i ^ 2 ≤ ∑ r : Fin (n + 1), wu r ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hQw_norm wu, Fin.sum_univ_succ] at h1
      have h0_sq : ((Qw.transpose.mulVec wu) 0) ^ 2 ≤ (RBox n) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbox_w0 2
      unfold entryBound
      have := RBox_pos n
      nlinarith
    have heb_pos : 0 ≤ entryBound n := ( zero_le_one.trans (one_le_entryBound n) )
    rw [← sq_abs] at hi_sq
    exact le_of_sq_le_sq hi_sq heb_pos

def Eu (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => embedVec n (fun r => U r j) i

def EuConj (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => embedConjVec n (fun r => U r j) i

theorem Eu_eq_diag_mul (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    Eu n U = Matrix.diagonal (scaleVec n) * ZPhi.eval.mapMatrix U := by
  ext i j
  simp [Eu, embedVec, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem EuConj_eq_diag_mul (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    EuConj n U = Matrix.diagonal (scaleConjVec n) * ZPhi.evalConj.mapMatrix U := by
  ext i j
  simp [EuConj, embedConjVec, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem Eu_det_eq (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    (Eu n U).det = Real.sqrt Real.goldenRatio * ZPhi.eval U.det := by
  rw [Eu_eq_diag_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ, ← RingHom.map_det]
  simp [scaleVec]

theorem EuConj_det_eq (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    (EuConj n U).det = Real.sqrt (-Real.goldenConj) * ZPhi.evalConj U.det := by
  rw [EuConj_eq_diag_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ,
    ← RingHom.map_det]
  simp [scaleConjVec]

theorem exists_short_frame {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ Hyp n) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi,
      LinearIndependent ℝ (fun j : Fin (n + 1) => embedVec n (fun r => U r j)) ∧
      U.det ≠ 0 ∧
      (∀ i j : Fin (n + 1), |((boostMat n x * Eu n U) i j)| ≤ entryBound n) ∧
      (∀ i j : Fin (n + 1), |(EuConj n U i j)| ≤ 1) := by
  have hstep : ∀ k : ℕ, k ≤ n + 1 →
      ∃ u_seq : Fin k → Fin (n + 1) → ZPhi,
        LinearIndependent ℝ (fun a : Fin k => embedVec n (u_seq a)) ∧
        (∀ a : Fin k, ∀ i : Fin (n + 1),
          |((boostMat n x).mulVec (embedVec n (u_seq a))) i| ≤ entryBound n) ∧
        (∀ a : Fin k, ∀ i : Fin (n + 1), |embedConjVec n (u_seq a) i| ≤ 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun a => Fin.elim0 a, linearIndependent_empty_type, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < n + 1 := hk
      obtain ⟨u_prev, hli, hbw, hbz⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨u_new, hnot_mem, hbw_new, hbz_new⟩ := extract_next_short hk_lt hx u_prev
      let u_next : Fin (k + 1) → Fin (n + 1) → ZPhi := Fin.cons u_new u_prev
      have hfun : (fun a : Fin (k + 1) => embedVec n (u_next a)) =
          Fin.cons (embedVec n u_new) (fun a : Fin k => embedVec n (u_prev a)) := by
        funext a; refine Fin.cases rfl (fun _ => rfl) a
      refine ⟨u_next, ?_, ?_, ?_⟩
      · rw [hfun]
        exact LinearIndependent.finCons hli hnot_mem
      · intro a i
        refine Fin.cases (hbw_new i) (fun b => hbw b i) a
      · intro a i
        refine Fin.cases (hbz_new i) (fun b => hbz b i) a
  obtain ⟨u_seq, hli, hbw, hbz⟩ := hstep (n + 1) le_rfl
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi := Matrix.of fun i j => u_seq j i
  have hspan : Submodule.span ℝ (Set.range fun j : Fin (n + 1) => embedVec n (u_seq j)) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp)
  have hright_inv : ∀ k : Fin (n + 1), ∃ c : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), c j • embedVec n (u_seq j) = Pi.single k 1 := by
    intro k
    have hmem : (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) ∈
        Submodule.span ℝ (Set.range fun j : Fin (n + 1) => embedVec n (u_seq j)) := by
      rw [hspan]; trivial
    exact Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hmem
  choose c_col hc_col using hright_inv
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j k => c_col k j
  have hEuC : Eu n U * C = 1 := by
    ext i k
    have hk := congrFun (hc_col k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] at hk
    simpa [Eu, U, C, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using hk
  have hEu_det : (Eu n U).det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hEuC
  have hU_det : U.det ≠ 0 := by
    intro h0
    apply hEu_det
    rw [Eu_det_eq, h0, map_zero, mul_zero]
  refine ⟨U, hli, hU_det, ?_, ?_⟩
  · intro i j
    have heq : (boostMat n x * Eu n U) i j =
        ((boostMat n x).mulVec (embedVec n (u_seq j))) i := by
      simp [Eu, U, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact hbw j i
  · intro i j
    exact hbz j i

-- Block 5: Matrix Determinant Bounds, Finite Types, and Cramer Isometry
theorem abs_det_le_of_entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {K : ℝ} (_hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * K ^ m := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      |(Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i : ℝ)| ≤ K ^ m := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i : ℝ)| =
        |∏ i : Fin m, A (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, Finset.abs_prod]
    calc ∏ i : Fin m, |A (σ i) i|
        ≤ ∏ _ : Fin m, K := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
      _ = K ^ m := by simp
  calc ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i : ℝ)|
      ≤ ∑ _ : Equiv.Perm (Fin m), K ^ m := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * K ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_adjugate_le_of_entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {K : ℝ}
    (hK1 : 1 ≤ K) (hA : ∀ i j, |A i j| ≤ K) (i j : Fin m) :
    |A.adjugate i j| ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * K ^ m := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le_of_entry_le _ (zero_le_one.trans hK1) fun r s => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    by_cases hs : s = i <;> simp [hs, zero_le_one.trans hK1, hK1]
  · simp [Matrix.updateRow_ne hr, hA r s]

theorem zphi_abs_p_q_le {a : ZPhi} {M : ℝ} (hM : 0 ≤ M)
    (h1 : |ZPhi.eval a| ≤ M) (h2 : |ZPhi.evalConj a| ≤ M) :
    |(a.p : ℝ)| ≤ 3 * M ∧ |(a.q : ℝ)| ≤ M := by
  have hd : 2 ≤ Real.goldenRatio - Real.goldenConj := by
    rw [Real.goldenRatio_sub_goldenConj]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hdiff : |(a.q : ℝ)| * (Real.goldenRatio - Real.goldenConj) ≤ 2 * M := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.goldenRatio - Real.goldenConj), ← abs_mul]
    have heq : (a.q : ℝ) * (Real.goldenRatio - Real.goldenConj) =
        ZPhi.eval a - ZPhi.evalConj a := by
      rw [ZPhi.evalConj_apply]; simp [ZPhi.eval]; ring
    rw [heq]
    calc |ZPhi.eval a - ZPhi.evalConj a|
        ≤ |ZPhi.eval a| + |ZPhi.evalConj a| := abs_sub _ _
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  have hq : |(a.q : ℝ)| ≤ M := by nlinarith [abs_nonneg (a.q : ℝ)]
  refine ⟨?_, hq⟩
  have hp_eq : (a.p : ℝ) = ZPhi.eval a - (a.q : ℝ) * Real.goldenRatio := by
    simp [ZPhi.eval]
  rw [hp_eq]
  calc |ZPhi.eval a - (a.q : ℝ) * Real.goldenRatio|
      ≤ |ZPhi.eval a| + |(a.q : ℝ) * Real.goldenRatio| := abs_sub _ _
    _ = |ZPhi.eval a| + |(a.q : ℝ)| * Real.goldenRatio := by
        rw [abs_mul, abs_of_pos Real.goldenRatio_pos]
    _ ≤ M + M * 2 := by
        have := Real.goldenRatio_lt_two.le
        nlinarith [abs_nonneg (a.q : ℝ)]
    _ = 3 * M := by ring

def gramMat (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
  Matrix.of fun i j => bZPhi n (fun r => U r i) (fun r => U r j)

def modMat (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ℤ × ℤ) :=
  Matrix.of fun i j =>
    ((U i j).p % ZPhi.normZ U.det, (U i j).q % ZPhi.normZ U.det)

abbrev FrameType (n : ℕ) : Type :=
  Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi ×
    ZPhi ×
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ℤ × ℤ)

def typeOfMat (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi) : FrameType n :=
  (gramMat n U, U.det, modMat n U)



def latPred (n : ℕ) (x : Fin (n + 1) → ℝ) : Prop :=
  (∃ p q : ℤ, x 0 = Real.sqrt Real.goldenRatio * (p + q * Real.goldenRatio)) ∧
    ∀ i : Fin n, ∃ p q : ℤ, x i.succ = p + q * Real.goldenRatio

theorem latPred_iff_exists_embed (n : ℕ) (x : Fin (n + 1) → ℝ) :
    latPred n x ↔ ∃ w : Fin (n + 1) → ZPhi, x = embedVec n w := by
  constructor
  · rintro ⟨⟨p0, q0, h0⟩, hs⟩
    choose p q h using hs
    refine ⟨Fin.cons ⟨p0, q0⟩ (fun i => ⟨p i, q i⟩), ?_⟩
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [embedVec, scaleVec, ZPhi.eval] using h0
    · simpa [embedVec, scaleVec, ZPhi.eval] using h i
  · rintro ⟨w, rfl⟩
    refine ⟨⟨(w 0).p, (w 0).q, ?_⟩, fun i => ⟨(w i.succ).p, (w i.succ).q, ?_⟩⟩
    · simp [embedVec, scaleVec, ZPhi.eval]
    · simp [embedVec, scaleVec, ZPhi.eval]

def negLin (n : ℕ) (δ : Lin n) : Lin n where
  toFun z := -(δ z)
  map_add' a b := by simp [map_add, add_comm]
  map_smul' c a := by simp
  invFun z := -(δ.symm z)
  left_inv z := by simp
  right_inv z := by simp

theorem hyp_pos_of_bForm_pos {n : ℕ} {y w : Fin (n + 1) → ℝ}
    (hy : form n y = 1) (hy0 : 0 < y 0) (hw : form n w = 1) (hb : 0 < bForm n y w) :
    0 < w 0 := by
  by_contra hle
  have hw0 : w 0 ≤ 0 := not_lt.mp hle
  unfold form at hy hw
  unfold bForm at hb
  have hsy0 : 0 ≤ ∑ i : Fin n, y i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsw0 : 0 ≤ ∑ i : Fin n, w i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => y i.succ) (fun i : Fin n => w i.succ)
  have hsy : ∑ i : Fin n, y i.succ ^ 2 = y 0 ^ 2 - 1 := by linarith
  have hsw : ∑ i : Fin n, w i.succ ^ 2 = w 0 ^ 2 - 1 := by linarith
  rw [hsy, hsw] at cs
  have hprod_le : y 0 * w 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0.le hw0
  have hsum_neg : ∑ i : Fin n, y i.succ * w i.succ < y 0 * w 0 := by linarith
  nlinarith

theorem cramer_isometry {n : ℕ} {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi}
    (hU : U.det ≠ 0)
    (hU_li : LinearIndependent ℝ (fun j : Fin (n + 1) => embedVec n (fun r => U r j)))
    (htype : typeOfMat n U = typeOfMat n V) :
    ∃ δ : Lin n,
      (∀ z, form n (δ z) = form n z) ∧
      (∀ z ∈ Hyp n, δ z ∈ Hyp n) ∧
      (∀ z, latPred n (δ z) ↔ latPred n z) ∧
      ∃ s : ℝ, |s| = 1 ∧
        ∀ j : Fin (n + 1),
          δ (embedVec n (fun r => U r j)) = s • embedVec n (fun r => V r j) := by
  have hgram : gramMat n U = gramMat n V := congrArg Prod.fst htype
  have hdet : U.det = V.det := congrArg (fun t => t.2.1) htype
  have hmod : modMat n U = modMat n V := congrArg (fun t => t.2.2) htype
  let d : ℤ := ZPhi.normZ U.det
  have hd_ne : d ≠ 0 := ZPhi.normZ_ne_zero hU
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
    Matrix.of fun i j =>
      ⟨(V i j).p / d - (U i j).p / d, (V i j).q / d - (U i j).q / d⟩
  have hVU : V - U = (d : ZPhi) • W := by
    ext i j
    have hm := congrFun (congrFun hmod i) j
    simp only [modMat, Matrix.of_apply, Prod.mk.injEq] at hm
    have hp1 := ((Int.ediv_emod_unique'' (a := (U i j).p) hd_ne).mp ⟨rfl, rfl⟩).1
    have hp2 := ((Int.ediv_emod_unique'' (a := (V i j).p) hd_ne).mp ⟨rfl, rfl⟩).1
    have hq1 := ((Int.ediv_emod_unique'' (a := (U i j).q) hd_ne).mp ⟨rfl, rfl⟩).1
    have hq2 := ((Int.ediv_emod_unique'' (a := (V i j).q) hd_ne).mp ⟨rfl, rfl⟩).1
    dsimp only [d] at hm hp1 hp2 hq1 hq2 ⊢
    rw [← hdet] at hm
    apply ZPhi.ext
    · change (V i j).p - (U i j).p =
        d * ((V i j).p / d - (U i j).p / d) + 0 * _
      linarith [hm.1]
    · change (V i j).q - (U i j).q =
        d * ((V i j).q / d - (U i j).q / d) + 0 * _ + 0 * _
      linarith [hm.2]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
    1 + W * (ZPhi.conj U.det • U.adjugate)
  let Ai : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
    1 - W * (ZPhi.conj V.det • V.adjugate)
  have hAU : A * U = V := by
    dsimp only [A]
    rw [add_mul, one_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, Matrix.mul_smul, Matrix.mul_one, mul_comm (ZPhi.conj U.det) U.det,
      ZPhi.mul_conj]
    change U + (d : ZPhi) • W = V
    rw [← hVU]; abel
  have hAiV : Ai * V = U := by
    dsimp only [Ai]
    rw [sub_mul, one_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, Matrix.mul_smul, Matrix.mul_one, mul_comm (ZPhi.conj V.det) V.det,
      ZPhi.mul_conj, ← hdet]
    change V - (d : ZPhi) • W = U
    rw [← hVU]; abel
  have hAiA : Ai * A = 1 := by
    have h1 : (Ai * A - 1) * (U.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi)) = 0 := by
      rw [← Matrix.mul_adjugate, ← Matrix.mul_assoc, sub_mul, one_mul, Matrix.mul_assoc Ai A U,
        hAU, hAiV, sub_self, zero_mul]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij
    rcases mul_eq_zero.mp hij with h0 | h0
    · exact absurd h0 hU
    · have : (Ai * A) i j - (1 : Matrix _ _ ZPhi) i j = 0 := h0
      exact sub_eq_zero.mp this
  have hAAi : A * Ai = 1 := by
    have hV : V.det ≠ 0 := by rwa [← hdet]
    have h1 : (A * Ai - 1) * (V.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi)) = 0 := by
      rw [← Matrix.mul_adjugate, ← Matrix.mul_assoc, sub_mul, one_mul, Matrix.mul_assoc A Ai V,
        hAiV, hAU, sub_self, zero_mul]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij
    rcases mul_eq_zero.mp hij with h0 | h0
    · exact absurd h0 hV
    · have : (A * Ai) i j - (1 : Matrix _ _ ZPhi) i j = 0 := h0
      exact sub_eq_zero.mp this
  let D1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal (scaleVec n)
  let D1i : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun i => (scaleVec n i)⁻¹)
  have hD1_mul : D1 * D1i = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => scaleVec n i * (scaleVec n i)⁻¹) = fun _ => 1 :=
      funext fun i => mul_inv_cancel₀ (scaleVec_pos n i).ne'
    rw [this, Matrix.diagonal_one]
  have hD1i_mul : D1i * D1 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => (scaleVec n i)⁻¹ * scaleVec n i) = fun _ => 1 :=
      funext fun i => inv_mul_cancel₀ (scaleVec_pos n i).ne'
    rw [this, Matrix.diagonal_one]
  let MA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := D1 * ZPhi.eval.mapMatrix A * D1i
  let MAi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := D1 * ZPhi.eval.mapMatrix Ai * D1i
  have hMA_MAi : MA * MAi = 1 := by
    dsimp only [MA, MAi]
    calc D1 * ZPhi.eval.mapMatrix A * D1i * (D1 * ZPhi.eval.mapMatrix Ai * D1i)
        = D1 * ZPhi.eval.mapMatrix A * (D1i * D1) * ZPhi.eval.mapMatrix Ai * D1i := by
            simp only [Matrix.mul_assoc]
      _ = D1 * (ZPhi.eval.mapMatrix A * ZPhi.eval.mapMatrix Ai) * D1i := by
            rw [hD1i_mul, Matrix.mul_one, Matrix.mul_assoc D1]
      _ = D1 * ZPhi.eval.mapMatrix (A * Ai) * D1i := by rw [← map_mul]
      _ = 1 := by rw [hAAi, map_one, Matrix.mul_one, hD1_mul]
  have hMAi_MA : MAi * MA = 1 := by
    dsimp only [MA, MAi]
    calc D1 * ZPhi.eval.mapMatrix Ai * D1i * (D1 * ZPhi.eval.mapMatrix A * D1i)
        = D1 * ZPhi.eval.mapMatrix Ai * (D1i * D1) * ZPhi.eval.mapMatrix A * D1i := by
            simp only [Matrix.mul_assoc]
      _ = D1 * (ZPhi.eval.mapMatrix Ai * ZPhi.eval.mapMatrix A) * D1i := by
            rw [hD1i_mul, Matrix.mul_one, Matrix.mul_assoc D1]
      _ = D1 * ZPhi.eval.mapMatrix (Ai * A) * D1i := by rw [← map_mul]
      _ = 1 := by rw [hAiA, map_one, Matrix.mul_one, hD1_mul]
  let δ0 : Lin n :=
    { toLinearMap := Matrix.toLin' MA
      invFun := Matrix.toLin' MAi
      left_inv := fun z => by
        change (MAi.mulVec (MA.mulVec z)) = z
        rw [Matrix.mulVec_mulVec, hMAi_MA, Matrix.one_mulVec]
      right_inv := fun z => by
        change (MA.mulVec (MAi.mulVec z)) = z
        rw [Matrix.mulVec_mulVec, hMA_MAi, Matrix.one_mulVec] }
  have hδ0_embed : ∀ w : Fin (n + 1) → ZPhi,
      δ0 (embedVec n w) = embedVec n (A.mulVec w) := by
    intro w
    have hw : embedVec n w = D1.mulVec (fun i => ZPhi.eval (w i)) := by
      ext i; simp [D1, embedVec, Matrix.mulVec_diagonal]
    change MA.mulVec (embedVec n w) = _
    rw [hw]
    dsimp only [MA]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hD1i_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    ext i
    dsimp only [D1]
    rw [Matrix.mulVec_diagonal]
    simp [embedVec, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hδ0_symm_embed : ∀ w : Fin (n + 1) → ZPhi,
      δ0.symm (embedVec n w) = embedVec n (Ai.mulVec w) := by
    intro w
    have hw : embedVec n w = D1.mulVec (fun i => ZPhi.eval (w i)) := by
      ext i; simp [D1, embedVec, Matrix.mulVec_diagonal]
    change MAi.mulVec (embedVec n w) = _
    rw [hw]
    dsimp only [MAi]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hD1i_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    ext i
    dsimp only [D1]
    rw [Matrix.mulVec_diagonal]
    simp [embedVec, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hδ0_cols : ∀ j : Fin (n + 1),
      δ0 (embedVec n (fun r => U r j)) = embedVec n (fun r => V r j) := by
    intro j
    rw [hδ0_embed]
    congr 1
    ext r
    have := congrFun (congrFun hAU r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hδ0_lat : ∀ z, latPred n (δ0 z) ↔ latPred n z := by
    intro z
    rw [latPred_iff_exists_embed, latPred_iff_exists_embed]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Ai.mulVec w, ?_⟩
      have := congrArg δ0.symm hw
      simpa [hδ0_symm_embed] using this
    · rintro ⟨w, rfl⟩
      exact ⟨A.mulVec w, hδ0_embed w⟩
  have hbForm_bilin_sum : ∀ (c : Fin (n + 1) → ℝ) (f : Fin (n + 1) → Fin (n + 1) → ℝ),
      bForm n (∑ i, c i • f i) (∑ j, c j • f j) =
        ∑ i, ∑ j, c i * c j * bForm n (f i) (f j) := by
    intro c f
    unfold bForm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (∑ i, c i * f i 0) * (∑ j, c j * f j 0) =
        ∑ i, ∑ j, c i * c j * (f i 0 * f j 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ k : Fin n, (∑ i, c i * f i k.succ) * (∑ j, c j * f j k.succ) =
        ∑ i, ∑ j, c i * c j * (∑ k : Fin n, f i k.succ * f j k.succ) := by
      have h1 : ∀ k : Fin n, (∑ i, c i * f i k.succ) * (∑ j, c j * f j k.succ) =
          ∑ i, ∑ j, c i * c j * (f i k.succ * f j k.succ) := by
        intro k
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    rw [h0, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hδ0_form : ∀ z, form n (δ0 z) = form n z := by
    intro z
    have hspan : Submodule.span ℝ
        (Set.range fun j : Fin (n + 1) => embedVec n (fun r => U r j)) = ⊤ :=
      LinearIndependent.span_eq_top_of_card_eq_finrank hU_li (by simp)
    have hz_mem : z ∈ Submodule.span ℝ
        (Set.range fun j : Fin (n + 1) => embedVec n (fun r => U r j)) := by
      rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hz_mem
    have hmap : δ0 (∑ j, c j • embedVec n (fun r => U r j)) =
        ∑ j, c j • embedVec n (fun r => V r j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, hδ0_cols j]
    rw [hmap, ← bForm_self, ← bForm_self, hbForm_bilin_sum, hbForm_bilin_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [bForm_embed, bForm_embed]
    have hg := congrFun (congrFun hgram i) j
    simpa [gramMat] using congrArg ZPhi.eval hg.symm
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  have he0_form : form n e0 = 1 := by simp [e0, form]
  have hδ0_e0_form : form n (δ0 e0) = 1 := (hδ0_form e0).trans he0_form
  have hδ0_e0_ne : (δ0 e0) 0 ≠ 0 := by
    intro h0
    unfold form at hδ0_e0_form
    have : 0 ≤ ∑ i : Fin n, (δ0 e0) i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h0] at hδ0_e0_form; nlinarith
  by_cases hpos : 0 < (δ0 e0) 0
  · refine ⟨δ0, hδ0_form, ?_, hδ0_lat, 1, by norm_num, fun j => by simp [hδ0_cols j]⟩
    intro z ⟨hzf, hz0⟩
    have hzf' : form n (δ0 z) = 1 := (hδ0_form z).trans hzf
    refine ⟨hzf', hyp_pos_of_bForm_pos hδ0_e0_form hpos hzf' ?_⟩
    have hpol : 2 * bForm n (δ0 e0) (δ0 z) = 2 * bForm n e0 z := by
      have hp : ∀ a b, 2 * bForm n a b = form n (a + b) - form n a - form n b := by
        intro a b
        simp only [bForm, form, Pi.add_apply, mul_sub]
        have : ∑ i : Fin n, (a i.succ + b i.succ) ^ 2 =
            (∑ i : Fin n, a i.succ ^ 2) + (∑ i : Fin n, b i.succ ^ 2) +
            2 * ∑ i : Fin n, a i.succ * b i.succ := by
          have h1 : ∀ i : Fin n, (a i.succ + b i.succ) ^ 2 =
              a i.succ ^ 2 + b i.succ ^ 2 + 2 * (a i.succ * b i.succ) := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [this]; ring
      rw [hp, ← map_add, hδ0_form, hδ0_form, hδ0_form, ← hp]
    have hb_e0 : bForm n e0 z = z 0 := by simp [bForm, e0]
    linarith
  · have hlt : (δ0 e0) 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδ0_e0_ne
    let δ : Lin n := negLin n δ0
    have hδ_form : ∀ z, form n (δ z) = form n z := by
      intro z
      have : form n (-(δ0 z)) = form n (δ0 z) := by simp [form]
      exact this.trans (hδ0_form z)
    have hδ_lat : ∀ z, latPred n (δ z) ↔ latPred n z := by
      intro z
      have hneg_lat : ∀ y, latPred n (-y) ↔ latPred n y := by
        intro y
        rw [latPred_iff_exists_embed, latPred_iff_exists_embed]
        constructor
        · rintro ⟨w, hw⟩
          refine ⟨-w, ?_⟩
          ext i
          have hi := congrFun hw i
          simp only [Pi.neg_apply, embedVec, map_neg] at hi ⊢
          linarith
        · rintro ⟨w, rfl⟩
          refine ⟨-w, ?_⟩
          ext i; simp [embedVec]
      exact (hneg_lat (δ0 z)).trans (hδ0_lat z)
    have hδ_e0_pos : 0 < (δ e0) 0 := by
      change 0 < -((δ0 e0) 0); linarith
    have hδ_e0_form : form n (δ e0) = 1 := (hδ_form e0).trans he0_form
    refine ⟨δ, hδ_form, ?_, hδ_lat, -1, by norm_num, fun j => ?_⟩
    · intro z ⟨hzf, hz0⟩
      have hzf' : form n (δ z) = 1 := (hδ_form z).trans hzf
      refine ⟨hzf', hyp_pos_of_bForm_pos hδ_e0_form hδ_e0_pos hzf' ?_⟩
      have hpol : 2 * bForm n (δ e0) (δ z) = 2 * bForm n e0 z := by
        have hp : ∀ a b, 2 * bForm n a b = form n (a + b) - form n a - form n b := by
          intro a b
          simp only [bForm, form, Pi.add_apply, mul_sub]
          have : ∑ i : Fin n, (a i.succ + b i.succ) ^ 2 =
              (∑ i : Fin n, a i.succ ^ 2) + (∑ i : Fin n, b i.succ ^ 2) +
              2 * ∑ i : Fin n, a i.succ * b i.succ := by
            have h1 : ∀ i : Fin n, (a i.succ + b i.succ) ^ 2 =
                a i.succ ^ 2 + b i.succ ^ 2 + 2 * (a i.succ * b i.succ) := fun _ => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [this]; ring
        rw [hp, ← map_add, hδ_form, hδ_form, hδ_form, ← hp]
      have hb_e0 : bForm n e0 z = z 0 := by simp [bForm, e0]
      linarith
    · change -(δ0 (embedVec n (fun r => U r j))) = (-1 : ℝ) • embedVec n (fun r => V r j)
      rw [hδ0_cols j]; simp

-- Block 6: Finiteness of Occurring Types and Final Cocompactness Proof
theorem zphi_box_finite (Z : ℤ) :
    ({a : ZPhi | -Z ≤ a.p ∧ a.p ≤ Z ∧ -Z ≤ a.q ∧ a.q ≤ Z} : Set ZPhi).Finite := by
  let f : ℤ × ℤ → ZPhi := fun pq => ⟨pq.1, pq.2⟩
  have hfin : (Set.Icc (-Z) Z ×ˢ Set.Icc (-Z) Z : Set (ℤ × ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hfin.image f).subset ?_
  rintro ⟨p, q⟩ ⟨hp1, hp2, hq1, hq2⟩
  exact ⟨(p, q), ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩, rfl⟩

theorem mat_zphi_box_finite (m : ℕ) (Z : ℤ) :
    ({A : Matrix (Fin m) (Fin m) ZPhi |
      ∀ i j, -Z ≤ (A i j).p ∧ (A i j).p ≤ Z ∧ -Z ≤ (A i j).q ∧ (A i j).q ≤ Z} :
      Set (Matrix (Fin m) (Fin m) ZPhi)).Finite := by
  let S1 : Set (Fin m → Fin m → ℤ) := Set.Icc (fun _ _ => -Z) (fun _ _ => Z)
  have hS1 : S1.Finite := Set.finite_Icc _ _
  let g : (Fin m → Fin m → ℤ) × (Fin m → Fin m → ℤ) → Matrix (Fin m) (Fin m) ZPhi :=
    fun pq => Matrix.of fun i j => ⟨pq.1 i j, pq.2 i j⟩
  refine ((hS1.prod hS1).image g).subset ?_
  intro A hA
  refine ⟨(fun i j => (A i j).p, fun i j => (A i j).q), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · intro i j; exact (hA i j).1
  · intro i j; exact (hA i j).2.1
  · intro i j; exact (hA i j).2.2.1
  · intro i j; exact (hA i j).2.2.2
  · ext i j; simp [g]

theorem mat_int_pair_box_finite (m : ℕ) (Z : ℤ) :
    ({A : Matrix (Fin m) (Fin m) (ℤ × ℤ) |
      ∀ i j, -Z ≤ (A i j).1 ∧ (A i j).1 ≤ Z ∧ -Z ≤ (A i j).2 ∧ (A i j).2 ≤ Z} :
      Set (Matrix (Fin m) (Fin m) (ℤ × ℤ))).Finite := by
  let S1 : Set (Fin m → Fin m → ℤ) := Set.Icc (fun _ _ => -Z) (fun _ _ => Z)
  have hS1 : S1.Finite := Set.finite_Icc _ _
  let g : (Fin m → Fin m → ℤ) × (Fin m → Fin m → ℤ) → Matrix (Fin m) (Fin m) (ℤ × ℤ) :=
    fun pq => Matrix.of fun i j => (pq.1 i j, pq.2 i j)
  refine ((hS1.prod hS1).image g).subset ?_
  intro A hA
  refine ⟨(fun i j => (A i j).1, fun i j => (A i j).2), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · intro i j; exact (hA i j).1
  · intro i j; exact (hA i j).2.1
  · intro i j; exact (hA i j).2.2.1
  · intro i j; exact (hA i j).2.2.2
  · ext i j <;> simp [g]

theorem prove_H1 : ∀ n : ℕ, 2 ≤ n → ∀ Γ : Subgroup (Lin n),
    (∀ γ : Lin n, γ ∈ Γ ↔ (∀ x, form n (γ x) = form n x) ∧ (∀ x ∈ Hyp n, γ x ∈ Hyp n) ∧
      ∀ x : Fin (n + 1) → ℝ, latPred n (γ x) ↔ latPred n x) →
    Cocompact n Γ := by
  classical
  intro n _ Γ hΓ
  -- Choose a short frame U_of x for every x in Hyp n
  let U_of : (x : Fin (n + 1) → ℝ) → x ∈ Hyp n → Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
    fun x hx => (exists_short_frame hx).choose
  have hU_spec : ∀ x (hx : x ∈ Hyp n),
      LinearIndependent ℝ (fun j : Fin (n + 1) => embedVec n (fun r => U_of x hx r j)) ∧
      (U_of x hx).det ≠ 0 ∧
      (∀ i j : Fin (n + 1), |((boostMat n x * Eu n (U_of x hx)) i j)| ≤ entryBound n) ∧
      (∀ i j : Fin (n + 1), |(EuConj n (U_of x hx) i j)| ≤ 1) :=
    fun x hx => (exists_short_frame hx).choose_spec
  -- Uniform bounds on gramMat, det, and modMat of U_of x hx
  let K : ℝ := entryBound n
  have hK1 : 1 ≤ K := one_le_entryBound n
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  let P_card : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
  have hP_pos : 0 < P_card := by
    dsimp only [P_card]
    have : 0 < Fintype.card (Equiv.Perm (Fin (n + 1))) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast this
  let M_gram : ℝ := ((n + 1 : ℕ) : ℝ) * K ^ 2
  have hM_gram_pos : 0 ≤ M_gram := by positivity
  let M_det : ℝ := P_card * K ^ (n + 1) * (1 / Real.sqrt Real.goldenRatio +
      1 / Real.sqrt (-Real.goldenConj))
  have hM_det_pos : 0 ≤ M_det := by
    dsimp only [M_det]
    have h1 : 0 < Real.sqrt Real.goldenRatio := Real.sqrt_pos.mpr Real.goldenRatio_pos
    have h2 : 0 < Real.sqrt (-Real.goldenConj) :=
      Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg)
    positivity
  let M_norm : ℝ := M_det ^ 2 + 1
  let M_all : ℝ := 3 * M_gram + 3 * M_det + M_norm + 1
  obtain ⟨Z_nat, hZ_nat⟩ := exists_nat_ge M_all
  let Z : ℤ := (Z_nat : ℤ)
  have hM_all_le_Z : M_all ≤ (Z : ℝ) := by exact_mod_cast hZ_nat
  -- Prove every occurring type lies in the finite box [-Z, Z]
  let T_occ : Set (FrameType n) :=
    {τ | ∃ x : Fin (n + 1) → ℝ, ∃ hx : x ∈ Hyp n, typeOfMat n (U_of x hx) = τ}
  have hT_fin : T_occ.Finite := by
    refine ((mat_zphi_box_finite (n + 1) Z).prod
      ((zphi_box_finite Z).prod (mat_int_pair_box_finite (n + 1) Z))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, hU_det, hW_le, hEc_le⟩ := hU_spec x hx
    set U := U_of x hx
    set Wx := boostMat n x * Eu n U
    -- 1) Gram bound
    have hgram_bd : ∀ i j : Fin (n + 1),
        -Z ≤ (gramMat n U i j).p ∧ (gramMat n U i j).p ≤ Z ∧
        -Z ≤ (gramMat n U i j).q ∧ (gramMat n U i j).q ≤ Z := by
      intro i j
      have hpres_b : ∀ u v : Fin (n + 1) → ℝ,
          bForm n ((boostMat n x).mulVec u) ((boostMat n x).mulVec v) = bForm n u v := by
        intro u v
        have hpol : ∀ a b : Fin (n + 1) → ℝ,
            2 * bForm n a b = form n (a + b) - form n a - form n b := by
          intro a b
          simp only [bForm, form, Pi.add_apply, mul_sub]
          have : ∑ k : Fin n, (a k.succ + b k.succ) ^ 2 =
              (∑ k : Fin n, a k.succ ^ 2) + (∑ k : Fin n, b k.succ ^ 2) +
              2 * ∑ k : Fin n, a k.succ * b k.succ := by
            have h1 : ∀ k : Fin n, (a k.succ + b k.succ) ^ 2 =
                a k.succ ^ 2 + b k.succ ^ 2 + 2 * (a k.succ * b k.succ) := fun _ => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [this]; ring
        have := hpol ((boostMat n x).mulVec u) ((boostMat n x).mulVec v)
        rw [← Matrix.mulVec_add, boostMat_preserves_form hx, boostMat_preserves_form hx,
          boostMat_preserves_form hx, ← hpol u v] at this
        linarith
      have hev : |ZPhi.eval (gramMat n U i j)| ≤ M_gram := by
        change |ZPhi.eval (bZPhi n (fun r => U r i) (fun r => U r j))| ≤ _
        rw [← bForm_embed, ← hpres_b]
        have hcol : ∀ c r : Fin (n + 1),
            ((boostMat n x).mulVec (embedVec n (fun s => U s c))) r = Wx r c := by
          intro c r; simp [Wx, Eu, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        unfold bForm
        simp_rw [hcol]
        have h0 : |Wx 0 i * Wx 0 j| ≤ K ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hW_le 0 i) (hW_le 0 j) (abs_nonneg _) hK0
        have hs : |∑ k : Fin n, Wx k.succ i * Wx k.succ j| ≤ (n : ℝ) * K ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k : Fin n, |Wx k.succ i * Wx k.succ j|
              ≤ ∑ _ : Fin n, K ^ 2 := Finset.sum_le_sum fun k _ => by
                  rw [abs_mul, sq]
                  exact mul_le_mul (hW_le k.succ i) (hW_le k.succ j) (abs_nonneg _) hK0
            _ = (n : ℝ) * K ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        calc |Wx 0 i * Wx 0 j - ∑ k : Fin n, Wx k.succ i * Wx k.succ j|
            ≤ |Wx 0 i * Wx 0 j| + |∑ k : Fin n, Wx k.succ i * Wx k.succ j| := abs_sub _ _
          _ ≤ K ^ 2 + (n : ℝ) * K ^ 2 := add_le_add h0 hs
          _ = M_gram := by dsimp only [M_gram]; push_cast; ring
      have hevc : |ZPhi.evalConj (gramMat n U i j)| ≤ M_gram := by
        change |ZPhi.evalConj (bZPhi n (fun r => U r i) (fun r => U r j))| ≤ _
        rw [← eucl_embedConj, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ r : Fin (n + 1), |embedConjVec n (fun s => U s i) r *
                embedConjVec n (fun s => U s j) r|
            ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun r _ => by
                rw [abs_mul]
                have h1 : |embedConjVec n (fun s => U s i) r| ≤ 1 := hEc_le r i
                have h2 : |embedConjVec n (fun s => U s j) r| ≤ 1 := hEc_le r j
                nlinarith [abs_nonneg (embedConjVec n (fun s => U s i) r),
                  abs_nonneg (embedConjVec n (fun s => U s j) r)]
          _ = ((n + 1 : ℕ) : ℝ) := by simp
          _ ≤ M_gram := by
              dsimp only [M_gram]
              have : 1 ≤ K ^ 2 := by nlinarith
              nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity]
      obtain ⟨hp, hq⟩ := zphi_abs_p_q_le hM_gram_pos hev hevc
      have hpZ : |((gramMat n U i j).p : ℝ)| ≤ (Z : ℝ) := by
        refine hp.trans (le_trans ?_ hM_all_le_Z)
        dsimp only [M_all]; linarith [hM_det_pos, show (0 : ℝ) ≤ M_norm by positivity]
      have hqZ : |((gramMat n U i j).q : ℝ)| ≤ (Z : ℝ) := by
        refine hq.trans (le_trans ?_ hM_all_le_Z)
        dsimp only [M_all]; linarith [hM_gram_pos, hM_det_pos, show (0 : ℝ) ≤ M_norm by positivity]
      rw [abs_le] at hpZ hqZ
      exact ⟨by exact_mod_cast hpZ.1, by exact_mod_cast hpZ.2,
             by exact_mod_cast hqZ.1, by exact_mod_cast hqZ.2⟩
    -- 2) Det bound
    have hdet_ev : |ZPhi.eval U.det| ≤ M_det := by
      have hWx_det : |Wx.det| ≤ P_card * K ^ (n + 1) :=
        abs_det_le_of_entry_le Wx hK0 hW_le
      have hWx_eq : |Wx.det| = Real.sqrt Real.goldenRatio * |ZPhi.eval U.det| := by
        dsimp only [Wx]
        rw [Matrix.det_mul, abs_mul, boostMat_abs_det hx, one_mul, Eu_det_eq, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr Real.goldenRatio_pos)]
      rw [hWx_eq] at hWx_det
      have hs_pos : 0 < Real.sqrt Real.goldenRatio := Real.sqrt_pos.mpr Real.goldenRatio_pos
      have h1 : |ZPhi.eval U.det| ≤ P_card * K ^ (n + 1) * (1 / Real.sqrt Real.goldenRatio) := by
        rw [mul_one_div, le_div_iff₀ hs_pos]
        linarith
      refine h1.trans ?_
      dsimp only [M_det]
      have hc_pos : 0 < 1 / Real.sqrt (-Real.goldenConj) :=
        one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))
      have hPK_pos : 0 ≤ P_card * K ^ (n + 1) := by positivity
      nlinarith
    have hdet_evc : |ZPhi.evalConj U.det| ≤ M_det := by
      have hEc_det : |(EuConj n U).det| ≤ P_card * 1 ^ (n + 1) :=
        abs_det_le_of_entry_le (EuConj n U) zero_le_one hEc_le
      rw [one_pow, mul_one, EuConj_det_eq, abs_mul,
        abs_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))] at hEc_det
      have hs_pos : 0 < Real.sqrt (-Real.goldenConj) :=
        Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg)
      have h1 : |ZPhi.evalConj U.det| ≤ P_card * (1 / Real.sqrt (-Real.goldenConj)) := by
        rw [mul_one_div, le_div_iff₀ hs_pos]; linarith
      have hK_pow : 1 ≤ K ^ (n + 1) := one_le_pow₀ hK1
      refine h1.trans ?_
      dsimp only [M_det]
      have hphi_pos : 0 ≤ 1 / Real.sqrt Real.goldenRatio :=
        (one_div_pos.mpr (Real.sqrt_pos.mpr Real.goldenRatio_pos)).le
      have hpsi_pos : 0 ≤ 1 / Real.sqrt (-Real.goldenConj) := (one_div_pos.mpr hs_pos).le
      have hstep1 : P_card * (1 / Real.sqrt (-Real.goldenConj)) ≤
          (P_card * K ^ (n + 1)) * (1 / Real.sqrt (-Real.goldenConj)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP_pos.le hK_pow) hpsi_pos
      have hstep2 : (P_card * K ^ (n + 1)) * (1 / Real.sqrt (-Real.goldenConj)) ≤
          (P_card * K ^ (n + 1)) *
            (1 / Real.sqrt Real.goldenRatio + 1 / Real.sqrt (-Real.goldenConj)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hphi_pos) (by positivity)
      exact hstep1.trans hstep2
    have hdet_bd : -Z ≤ U.det.p ∧ U.det.p ≤ Z ∧ -Z ≤ U.det.q ∧ U.det.q ≤ Z := by
      obtain ⟨hp, hq⟩ := zphi_abs_p_q_le hM_det_pos hdet_ev hdet_evc
      have hpZ : |(U.det.p : ℝ)| ≤ (Z : ℝ) := by
        refine hp.trans (le_trans ?_ hM_all_le_Z)
        dsimp only [M_all]; linarith [hM_gram_pos, show (0 : ℝ) ≤ M_norm by positivity]
      have hqZ : |(U.det.q : ℝ)| ≤ (Z : ℝ) := by
        refine hq.trans (le_trans ?_ hM_all_le_Z)
        dsimp only [M_all]; linarith [hM_gram_pos, hM_det_pos, show (0 : ℝ) ≤ M_norm by positivity]
      rw [abs_le] at hpZ hqZ
      exact ⟨by exact_mod_cast hpZ.1, by exact_mod_cast hpZ.2,
             by exact_mod_cast hqZ.1, by exact_mod_cast hqZ.2⟩
    -- 3) Mod bound
    have hnorm_le : |(ZPhi.normZ U.det : ℝ)| ≤ M_norm := by
      have heq : (ZPhi.normZ U.det : ℝ) = ZPhi.eval U.det * ZPhi.evalConj U.det := by
        change _ = ZPhi.eval U.det * ZPhi.eval (ZPhi.conj U.det)
        rw [← map_mul, ZPhi.mul_conj, map_intCast]
      rw [heq, abs_mul]
      dsimp only [M_norm]
      have : |ZPhi.eval U.det| * |ZPhi.evalConj U.det| ≤ M_det * M_det :=
        mul_le_mul hdet_ev hdet_evc (abs_nonneg _) hM_det_pos
      nlinarith
    have hd_ne : ZPhi.normZ U.det ≠ 0 := ZPhi.normZ_ne_zero hU_det
    have hd_le_Z : |ZPhi.normZ U.det| ≤ Z := by
      have h1 : (|(ZPhi.normZ U.det : ℝ)|) ≤ (Z : ℝ) := by
        refine hnorm_le.trans (le_trans ?_ hM_all_le_Z)
        dsimp only [M_all]; linarith [hM_gram_pos, hM_det_pos]
      rw [← Int.cast_abs] at h1
      exact_mod_cast h1
    have hmod_bd : ∀ i j : Fin (n + 1),
        -Z ≤ (modMat n U i j).1 ∧ (modMat n U i j).1 ≤ Z ∧
        -Z ≤ (modMat n U i j).2 ∧ (modMat n U i j).2 ≤ Z := by
      intro i j
      have emod_bd : ∀ a : ℤ, -Z ≤ a % ZPhi.normZ U.det ∧ a % ZPhi.normZ U.det ≤ Z := by
        intro a
        have h0 : 0 ≤ a % ZPhi.normZ U.det := Int.emod_nonneg a hd_ne
        have hlt : a % ZPhi.normZ U.det < |ZPhi.normZ U.det| := Int.emod_lt_abs a hd_ne
        have hZ0 : 0 ≤ Z := Int.natCast_nonneg Z_nat
        omega
      exact ⟨(emod_bd _).1, (emod_bd _).2, (emod_bd _).1, (emod_bd _).2⟩
    exact ⟨hgram_bd, hdet_bd, hmod_bd⟩
  -- Pick one representative frame matrix V_rep τ for each occurring τ ∈ S_occ
  let S_occ : Finset (FrameType n) := hT_fin.toFinset
  let V_rep : FrameType n → Matrix (Fin (n + 1)) (Fin (n + 1)) ZPhi :=
    fun τ => if h : τ ∈ T_occ then U_of h.choose h.choose_spec.choose else 0
  have hV_rep_type : ∀ τ ∈ T_occ, typeOfMat n (V_rep τ) = τ := by
    intro τ hτ
    dsimp only [V_rep]
    rw [dif_pos hτ]
    exact hτ.choose_spec.choose_spec
  let E_max : ℝ :=
    1 + ∑ τ ∈ S_occ, ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ r j) 0|
  have hE_max_pos : 0 ≤ E_max := by
    dsimp only [E_max]
    have : 0 ≤ ∑ τ ∈ S_occ, ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ r j) 0| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C_coeff : ℝ := P_card ^ 2 * K ^ (n + 1)
  let B_final : ℝ := 1 + C_coeff * E_max
  have hB_ge_one : 1 ≤ B_final := by
    dsimp only [B_final, C_coeff]
    have : 0 ≤ P_card ^ 2 * K ^ (n + 1) * E_max := by positivity
    linarith
  -- Compact witness C
  let C : Set (Fin (n + 1) → ℝ) :=
    {z | form n z = 1 ∧ 1 ≤ z 0 ∧ z 0 ≤ B_final}
  have hC_sub : C ⊆ Hyp n := by
    intro z ⟨hf, hz1, _⟩
    exact ⟨hf, lt_of_lt_of_le zero_lt_one hz1⟩
  have hC_compact : IsCompact C := by
    have hclosed : IsClosed C := by
      have hc_form : Continuous (form n) := by unfold form; fun_prop
      have hc_0 : Continuous (fun z : Fin (n + 1) → ℝ => z 0) := continuous_apply 0
      exact (isClosed_eq hc_form continuous_const).inter
        ((isClosed_le continuous_const hc_0).inter (isClosed_le hc_0 continuous_const))
    let boxC : Set (Fin (n + 1) → ℝ) := Set.Icc (fun _ => -B_final) (fun _ => B_final)
    have hboxC : IsCompact boxC := isCompact_Icc
    refine hboxC.of_isClosed_subset hclosed ?_
    intro z ⟨hf, hz1, hzB⟩
    have hB0 : 0 ≤ B_final := zero_le_one.trans hB_ge_one
    have habs_z : ∀ j : Fin (n + 1), |z j| ≤ B_final := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [abs_of_nonneg (zero_le_one.trans hz1)]; exact hzB
      · unfold form at hf
        have hi_le : z i.succ ^ 2 ≤ ∑ k : Fin n, z k.succ ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin n => z k.succ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq : z i.succ ^ 2 ≤ B_final ^ 2 := by
          have : z 0 ^ 2 ≤ B_final ^ 2 :=
            pow_le_pow_left₀ (zero_le_one.trans hz1) hzB 2
          linarith
        rw [← sq_abs] at hsq
        exact le_of_sq_le_sq hsq hB0
    exact ⟨fun j => (abs_le.mp (habs_z j)).1, fun j => (abs_le.mp (habs_z j)).2⟩
  refine ⟨C, hC_compact, hC_sub, ?_⟩
  intro x hx
  obtain ⟨hU_li, hU_det, hW_le, hEc_le⟩ := hU_spec x hx
  set U := U_of x hx
  set τ := typeOfMat n U
  have hτ_mem : τ ∈ T_occ := ⟨x, hx, rfl⟩
  have hτ_finset : τ ∈ S_occ := hT_fin.mem_toFinset.mpr hτ_mem
  obtain ⟨δ, hδ_form, hδ_hyp, hδ_lat, s, hs_abs, hδ_cols⟩ :=
    cramer_isometry hU_det hU_li (hV_rep_type τ hτ_mem).symm
  have hδ_mem : δ ∈ Γ := (hΓ δ).mpr ⟨hδ_form, hδ_hyp, hδ_lat⟩
  -- Express x in terms of columns of Eu n U via Cramer's rule on Wx = boostMat n x * Eu n U
  set Wx := boostMat n x * Eu n U
  have hsqrt_prod : Real.sqrt Real.goldenRatio * Real.sqrt (-Real.goldenConj) = 1 := by
    rw [← Real.sqrt_mul Real.goldenRatio_pos.le]
    have : Real.goldenRatio * -Real.goldenConj = 1 := by
      linear_combination -Real.goldenRatio_mul_goldenConj
    rw [this, Real.sqrt_one]
  have hEc_det : |(EuConj n U).det| ≤ P_card := by
    simpa using abs_det_le_of_entry_le (EuConj n U) zero_le_one hEc_le
  have hWx_det_ge : 1 / P_card ≤ |Wx.det| := by
    have hprod_det : |Wx.det| * |(EuConj n U).det| =
        |ZPhi.eval U.det| * |ZPhi.evalConj U.det| := by
      dsimp only [Wx]
      rw [Matrix.det_mul, abs_mul, boostMat_abs_det hx, one_mul, Eu_det_eq, EuConj_det_eq,
        abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr Real.goldenRatio_pos),
        abs_of_pos (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))]
      calc (Real.sqrt Real.goldenRatio * |ZPhi.eval U.det|) *
            (Real.sqrt (-Real.goldenConj) * |ZPhi.evalConj U.det|)
          = (Real.sqrt Real.goldenRatio * Real.sqrt (-Real.goldenConj)) *
            (|ZPhi.eval U.det| * |ZPhi.evalConj U.det|) := by ring
        _ = |ZPhi.eval U.det| * |ZPhi.evalConj U.det| := by rw [hsqrt_prod, one_mul]
    have h1 : 1 ≤ |Wx.det| * |(EuConj n U).det| := by
      rw [hprod_det]; exact ZPhi.one_le_abs_eval_mul_evalConj hU_det
    have h2 : |Wx.det| * |(EuConj n U).det| ≤ |Wx.det| * P_card :=
      mul_le_mul_of_nonneg_left hEc_det (abs_nonneg _)
    rw [div_le_iff₀ hP_pos]
    linarith
  have hWx_det_ne : Wx.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hWx_det_ge
    have : 0 < 1 / P_card := one_div_pos.mpr hP_pos
    linarith
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  let c : Fin (n + 1) → ℝ := fun j => Wx.adjugate j 0 / Wx.det
  have hWx_c : Wx.mulVec c = e0 := by
    ext i
    have hmul : (Wx * Wx.adjugate) i 0 = Wx.det * e0 i := by
      rw [Matrix.mul_adjugate]
      simp [e0, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
    calc (Wx.mulVec c) i
        = ∑ j : Fin (n + 1), Wx i j * (Wx.adjugate j 0 / Wx.det) := rfl
      _ = (∑ j : Fin (n + 1), Wx i j * Wx.adjugate j 0) / Wx.det := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ((Wx * Wx.adjugate) i 0) / Wx.det := rfl
      _ = e0 i := by rw [hmul, mul_div_cancel_left₀ _ hWx_det_ne]
  have hx_eq : x = ∑ j : Fin (n + 1), c j • embedVec n (fun r => U r j) := by
    have hboost_eq : (boostMat n x).mulVec x =
        (boostMat n x).mulVec ((Eu n U).mulVec c) := by
      rw [boostMat_mulVec_self hx, Matrix.mulVec_mulVec]
      exact hWx_c.symm
    have hinv := congrArg (boostInvMat n x).mulVec hboost_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, boostInvMat_mul_boostMat hx,
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    rw [hinv]
    ext i
    simp [Eu, Matrix.mulVec, dotProduct, mul_comm]
  have hc_le : ∀ j : Fin (n + 1), |c j| ≤ C_coeff := by
    intro j
    dsimp only [c, C_coeff]
    rw [abs_div]
    have hadj : |Wx.adjugate j 0| ≤ P_card * K ^ (n + 1) :=
      abs_adjugate_le_of_entry_le Wx hK1 hW_le j 0
    have hWx_pos : 0 < |Wx.det| := lt_of_lt_of_le (one_div_pos.mpr hP_pos) hWx_det_ge
    rw [div_le_iff₀ hWx_pos]
    have h1 : P_card * K ^ (n + 1) = (P_card ^ 2 * K ^ (n + 1)) * (1 / P_card) := by
      field_simp [hP_pos.ne']
    have h2 : (P_card ^ 2 * K ^ (n + 1)) * (1 / P_card) ≤
        (P_card ^ 2 * K ^ (n + 1)) * |Wx.det| :=
      mul_le_mul_of_nonneg_left hWx_det_ge (by positivity)
    linarith
  -- Show δ x ∈ C, so γ = δ⁻¹ ∈ Γ and y = δ x ∈ C give γ y = x
  have hδx_hyp : δ x ∈ Hyp n := hδ_hyp x hx
  have hδx_1 : 1 ≤ (δ x) 0 := by
    have hf := hδx_hyp.1
    have hp := hδx_hyp.2
    unfold form at hf
    have : 0 ≤ ∑ i : Fin n, (δ x) i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hδx_B : (δ x) 0 ≤ B_final := by
    have hδx_eq : δ x = ∑ j : Fin (n + 1), c j • (s • embedVec n (fun r => V_rep τ r j)) := by
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, hδ_cols j]
    have h0_le : |(δ x) 0| ≤ C_coeff * E_max := by
      rw [hδx_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin (n + 1),
          |c j * (s * embedVec n (fun r => V_rep τ r j) 0)| ≤
            C_coeff * |embedVec n (fun r => V_rep τ r j) 0| := by
        intro j
        rw [abs_mul, abs_mul, hs_abs, one_mul]
        exact mul_le_mul_of_nonneg_right (hc_le j) (abs_nonneg _)
      calc ∑ j : Fin (n + 1), |c j * (s * embedVec n (fun r => V_rep τ r j) 0)|
          ≤ ∑ j : Fin (n + 1), C_coeff * |embedVec n (fun r => V_rep τ r j) 0| :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = C_coeff * ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ r j) 0| := by
              rw [← Finset.mul_sum]
        _ ≤ C_coeff * E_max := by
              refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C_coeff]; positivity)
              have hle_sum : ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ r j) 0| ≤
                  ∑ τ' ∈ S_occ, ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ' r j) 0| :=
                Finset.single_le_sum
                  (f := fun τ' : FrameType n =>
                    ∑ j : Fin (n + 1), |embedVec n (fun r => V_rep τ' r j) 0|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hτ_finset
              dsimp only [E_max]; linarith
    have : (δ x) 0 ≤ |(δ x) 0| := le_abs_self _
    dsimp only [B_final]; linarith
  have hδx_C : δ x ∈ C := ⟨hδx_hyp.1, hδx_1, hδx_B⟩
  refine ⟨δ⁻¹, inv_mem hδ_mem, δ x, hδx_C, ?_⟩
  exact δ.symm_apply_apply x

end

end OMA.P_mo_102644_c2_R1_H1

theorem OMA.solution : OMA.R_mo_102644_c2_R1.H1 :=
  OMA.P_mo_102644_c2_R1_H1.prove_H1
