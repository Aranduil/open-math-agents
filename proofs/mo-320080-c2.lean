import OMAStatements.S_mo_320080_c2
import Mathlib

/-!
Let `N` be the contraction of `T` with `x` once and `Q` twice. Contracting the relation with
`x_i x_j` gives `Q·T + 2 N·N = c Q`; contracting it once more with `x_k x_l` gives
`3 |Q|² = c · (quartic form at x)`. If the quartic form vanishes at `x`, then `Q = 0`, and then the
diagonal entries of the first identity say `2 |N|² = 0`.
-/

namespace OMA.P_mo_320080_c2

open OMA.S_mo_320080_c2 Finset

variable {n : ℕ} {T : Tensor4 n} {c : ℝ}

/-- One contraction with `x`. -/
def N (T : Tensor4 n) (x : Fin n → ℝ) (j k l : Fin n) : ℝ := ∑ i, T i j k l * x i

/-- Two contractions with `x`. -/
def Q (T : Tensor4 n) (x : Fin n → ℝ) (k l : Fin n) : ℝ := ∑ i, ∑ j, T i j k l * (x i * x j)

lemma pair_swap (hT : IsTotallySymmetric T) (i j k l : Fin n) : T i j k l = T k l i j := by
  rw [(hT i j k l).2.1, (hT i k j l).1, (hT k i j l).2.2, (hT k i l j).2.1]

lemma comm4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ m, ∑ p, f i j m p = ∑ m, ∑ p, ∑ i, ∑ j, f i j m p := by
  have h := Finset.sum_comm (s := (univ : Finset (Fin n × Fin n)))
    (t := (univ : Finset (Fin n × Fin n))) (f := fun a u => f a.1 a.2 u.1 u.2)
  simpa only [Fintype.sum_prod_type] using h

lemma quartic_eq (x : Fin n → ℝ) : quartic T x = ∑ k, ∑ l, Q T x k l * (x k * x l) := by
  unfold quartic Q
  rw [comm4]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- The first term of the relation, contracted twice. -/
lemma term1 (x : Fin n → ℝ) (k l : Fin n) :
    ∑ i, ∑ j, (∑ m, ∑ p, T i j m p * T m p k l) * (x i * x j) =
      ∑ m, ∑ p, Q T x m p * T m p k l := by
  simp only [Q, sum_mul]
  rw [comm4]
  exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => by ring

/-- The other two terms of the relation, contracted twice. -/
lemma term2 (hT : IsTotallySymmetric T) (x : Fin n → ℝ) (k l : Fin n) :
    ∑ i, ∑ j, (∑ m, ∑ p, T i k m p * T m p j l) * (x i * x j) =
      ∑ m, ∑ p, N T x k m p * N T x l m p := by
  simp only [N, sum_mul_sum]
  simp only [sum_mul]
  rw [comm4]
  exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => by rw [pair_swap hT m p j l]; ring

lemma contract (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ)
    (k l : Fin n) :
    (∑ m, ∑ p, Q T x m p * T m p k l) + 2 * (∑ m, ∑ p, N T x k m p * N T x l m p) =
      c * Q T x k l := by
  have h : ∑ i, ∑ j, ((∑ m, ∑ p, T i j m p * T m p k l) + (∑ m, ∑ p, T i k m p * T m p j l) +
      (∑ m, ∑ p, T i l m p * T m p j k)) * (x i * x j) =
      ∑ i, ∑ j, c * T i j k l * (x i * x j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hR i j k l]
  simp only [add_mul, sum_add_distrib] at h
  rw [term1, term2 hT, term2 hT] at h
  have e1 : ∑ m, ∑ p, N T x l m p * N T x k m p = ∑ m, ∑ p, N T x k m p * N T x l m p :=
    sum_congr rfl fun m _ => sum_congr rfl fun p _ => mul_comm _ _
  have e2 : ∑ i, ∑ j, c * T i j k l * (x i * x j) = c * Q T x k l := by
    simp only [Q, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e1, e2] at h
  linarith

lemma Q_eq_N (x : Fin n → ℝ) (m p : Fin n) : Q T x m p = ∑ k, N T x k m p * x k := by
  simp only [Q, N, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Q_eq' (hT : IsTotallySymmetric T) (x : Fin n → ℝ) (m p : Fin n) :
    Q T x m p = ∑ k, ∑ l, T m p k l * (x k * x l) :=
  sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [pair_swap hT m p k l]

lemma square (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ) :
    3 * ∑ m, ∑ p, Q T x m p ^ 2 = c * quartic T x := by
  have h : ∑ k, ∑ l, ((∑ m, ∑ p, Q T x m p * T m p k l) +
      2 * (∑ m, ∑ p, N T x k m p * N T x l m p)) * (x k * x l) =
      ∑ k, ∑ l, c * Q T x k l * (x k * x l) :=
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [contract hT hR x k l]
  simp only [add_mul, sum_add_distrib] at h
  have a1 : ∑ k, ∑ l, (∑ m, ∑ p, Q T x m p * T m p k l) * (x k * x l) =
      ∑ m, ∑ p, Q T x m p ^ 2 := by
    simp only [sum_mul]
    rw [comm4]
    refine sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
    rw [sq]
    conv_rhs => rw [Q_eq' hT x m p, ← Q_eq' hT x m p, mul_comm, Q_eq' hT x m p, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by rw [← Q_eq' hT x m p]; ring
  have a2 : ∑ k, ∑ l, 2 * (∑ m, ∑ p, N T x k m p * N T x l m p) * (x k * x l) =
      2 * ∑ m, ∑ p, Q T x m p ^ 2 := by
    have : ∑ k, ∑ l, 2 * (∑ m, ∑ p, N T x k m p * N T x l m p) * (x k * x l) =
        ∑ k, ∑ l, ∑ m, ∑ p, 2 * (N T x k m p * x k * (N T x l m p * x l)) := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    rw [this, comm4, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sq, Q_eq_N, sum_mul_sum]
    simp only [mul_sum]
  have a3 : ∑ k, ∑ l, c * Q T x k l * (x k * x l) = c * quartic T x := by
    rw [quartic_eq]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [a1, a2, a3] at h
  linarith

lemma sum_sq_zero {f : Fin n → Fin n → ℝ} (h : ∑ m, ∑ p, f m p ^ 2 = 0) (m p : Fin n) :
    f m p = 0 := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun m _ => sum_nonneg fun p _ => sq_nonneg (f m p)).1 h m
    (mem_univ m)
  exact pow_eq_zero_iff (two_ne_zero) |>.1
    ((sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (f m p)).1 h1 p (mem_univ p))

lemma zero_iff (hT : IsTotallySymmetric T) (hR : SatisfiesRelation T c) (x : Fin n → ℝ) :
    quartic T x = 0 ↔ IgnoresDirection T x := by
  constructor
  · intro h0 k m p
    have h1 := square hT hR x
    rw [h0, mul_zero] at h1
    have hQ : ∀ m p, Q T x m p = 0 := sum_sq_zero (by linarith)
    have h2 := contract hT hR x k k
    simp only [hQ, zero_mul, sum_const_zero, mul_zero, zero_add] at h2
    refine sum_sq_zero (f := fun m p => N T x k m p) ?_ m p
    simp only [sq]
    linarith
  · intro h
    rw [quartic_eq]
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    rw [Q_eq_N, sum_eq_zero fun i _ => by rw [show N T x i k l = 0 from h i k l, zero_mul],
      zero_mul]

end OMA.P_mo_320080_c2

open OMA.P_mo_320080_c2 OMA.S_mo_320080_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_320080_c2.main := by
  refine ⟨fun n T c hT hR x => zero_iff hT hR x, fun n T c hT hR hnd hpos x hx => ?_, ?_⟩
  · exact lt_of_le_of_ne (hpos x) fun h => hx (hnd x ((zero_iff hT hR x).1 h.symm))
  · -- the example of the former edition's proof (@xor2k)
    rintro (_ | _ | m) h
    · omega
    · omega
    let e : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨fun i j k l => e i * e j * e k * e l, 3, fun _ _ _ _ => by split_ands <;> ring,
      fun h => by simpa [e] using congr($h 0 0 0 0),
      fun i j k l => by simp [e]; split_ifs <;> norm_num,
      fun x => by simp [quartic, e]; ring_nf; positivity,
      Pi.single 1 1, by simp, by simp [quartic, e]⟩
