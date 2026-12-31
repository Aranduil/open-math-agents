import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1
import Mathlib

open OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
open scoped ComplexConjugate
open Finset

namespace Seven
noncomputable section

abbrev Q (n : ℕ) := Fin n → Bool
abbrev P (n : ℕ) := Fin n → Fin 4
abbrev L := Fin 7
abbrev Edge := L × L
abbrev Cube := (Edge × Edge) × (Edge × Edge)
abbrev Frame (n : ℕ) := L → Q n → ℂ
variable {n a b : ℕ}

def columns (U : Matrix (Q n) (Q n) ℂ) : Frame n :=
  fun i x => U x (binBasis n i)

def cb (n : ℕ) : Frame n :=
  fun i x => if x = binBasis n i then 1 else 0

def tensor (μ : L → ℝ) (A : Frame a) (B : Frame b) (z : Q a × Q b) : ℂ :=
  ∑ i, A i z.1 * B i z.2 * μ i

theorem cb_tensor (μ : L → ℝ) : psiCB a b μ = tensor μ (cb a) (cb b) := by
  funext ⟨x,y⟩
  unfold psiCB tensor
  apply sum_congr rfl
  intro i _
  by_cases hx : x = binBasis a i <;> simp [cb, hx]

def flip (p : P n) (x : Q n) : Q n := fun i => xor (x i) (pauliFlips (p i))

def phase (p : P n) (x : Q n) : ℂ := ∏ i, pauliPhase (p i) (flip p x i)

def elem (A : Frame n) (p : P n) (e : Edge) : ℂ :=
  ∑ x, conj (A e.1 x) * phase p x * A e.2 (flip p x)

def w (μ : L → ℝ) (e : Edge) := μ e.1 * μ e.2

theorem pairSum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ z : ι × κ, f z.1 * g z.2 := by
  rw [Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [mul_sum]

theorem amplitude (μ : L → ℝ) (A : Frame a) (B : Frame b) (p : P a) (q : P b) :
    (∑ z, conj (tensor μ A B z) * applyBipPauli p q (tensor μ A B) z) =
      ∑ e, (w μ e : ℂ) * elem A p e * elem B q e := by
  change (∑ z : Q a × Q b, conj (tensor μ A B z) *
    (phase p z.1 * phase q z.2 * tensor μ A B (flip p z.1, flip q z.2))) = _
  have split_sum (f g : L → ℂ) (t : ℂ) :
      (∑ i, f i) * (t * ∑ j, g j) = ∑ e : Edge, f e.1 * (t * g e.2) := by
    rw [mul_sum, pairSum]
  simp only [tensor, map_sum, split_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [mul_assoc, elem, elem, pairSum, mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [map_mul, Complex.conj_ofReal, w, Complex.ofReal_mul]
  ring

def word (f : Edge → ℂ) (c : Cube) :=
  f c.1.1 * f c.1.2 * conj (f c.2.1 * f c.2.2)

def wt (μ : L → ℝ) (c : Cube) :=
  w μ c.1.1 * w μ c.1.2 * (w μ c.2.1 * w μ c.2.2)

theorem fourth (μ : L → ℝ) (f g : Edge → ℂ) :
    ((Complex.normSq (∑ e, (w μ e : ℂ) * f e * g e) ^ 2 : ℝ) : ℂ) =
      ∑ c, (wt μ c : ℂ) * word f c * word g c := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, ← map_pow, sq, pairSum, map_sum, pairSum]
  apply sum_congr rfl
  intro c _
  simp only [wt, word, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

def moment (A : Frame n) (c : Cube) : ℂ :=
  (2 : ℂ)⁻¹ ^ n * ∑ p, word (elem A p) c

theorem purity (μ : L → ℝ) (A : Frame a) (B : Frame b) :
    (stabilizerPurity (tensor μ A B) : ℂ) =
      ∑ c, (wt μ c : ℂ) * moment A c * moment B c := by
  simp only [stabilizerPurity, amplitude, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_sum]
  simp only [← Complex.ofReal_pow, fourth]
  have exchange (f : P a → P b → Cube → ℂ) :
      (∑ p, ∑ q, ∑ c, f p q c) = ∑ c, ∑ p, ∑ q, f p q c := by
    simp_rw [show ∀ p, (∑ q, ∑ c, f p q c) = ∑ c, ∑ q, f p q c from fun p => sum_comm]
    rw [sum_comm]
  rw [exchange, mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [moment, pow_add, ← mul_sum, ← sum_mul]
  ring

def bitEntry (e : Edge) (k : ℕ) (p : Fin 4) : ℂ :=
  if (e.1.val.testBit k ^^ pauliFlips p) = e.2.val.testBit k then
    pauliPhase p (e.2.val.testBit k)
  else 0

theorem cb_elem (p : P n) (e : Edge) :
    elem (cb n) p e = ∏ i, bitEntry e i.val (p i) := by
  unfold elem cb bitEntry
  rw [sum_eq_single (binBasis n e.1)]
  · simp only [if_true, map_one, one_mul, Fintype.prod_ite_zero]
    have hh : (∀ i : Fin n, (e.1.val.testBit i.val ^^ pauliFlips (p i)) = e.2.val.testBit i.val)
        ↔ flip p (binBasis n e.1) = binBasis n e.2 := funext_iff.symm
    simp only [hh]
    split
    · rename_i h
      simp only [phase, h, mul_one]
      rfl
    · simp
  · intro x _ hx
    simp [hx]
  · simp

def site (c : Cube) (k : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ p, word (fun e => bitEntry e k p) c

theorem cb_factor (c : Cube) : moment (cb n) c = ∏ k : Fin n, site c k.val := by
  unfold moment site word
  rw [prod_mul_distrib, Fintype.prod_sum]
  simp only [prod_const, card_univ, Fintype.card_fin, cb_elem, ← prod_mul_distrib, map_prod]

theorem site_high (c : Cube) (k : ℕ) (hk : 3 ≤ k) : site c k = 1 := by
  have ht (i : L) : i.val.testBit k = false := by
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le (show i.val < 2 ^ 3 by omega) (Nat.pow_le_pow_right (by decide) hk)
  norm_num [site, word, bitEntry, ht, Fin.sum_univ_four, pauliPhase, pauliFlips]

def shift (e : Edge) : ℕ := e.1.val ^^^ e.2.val

def good (c : Cube) (k : ℕ) : Prop :=
  let t := (shift c.1.1).testBit k
  (shift c.1.2).testBit k = t ∧ (shift c.2.1).testBit k = t ∧
    (shift c.2.2).testBit k = t ∧
    (c.1.1.2.val.testBit k ^^ c.1.2.2.val.testBit k) =
      (c.2.1.2.val.testBit k ^^ c.2.2.2.val.testBit k)

instance (c : Cube) (k : ℕ) : Decidable (good c k) := by unfold good; infer_instance

theorem bitEntry_iff (e : Edge) (k : ℕ) (p : Fin 4) :
    bitEntry e k p = if (shift e).testBit k = pauliFlips p then
      pauliPhase p (e.2.val.testBit k) else 0 := by
  unfold bitEntry shift
  rw [Nat.testBit_xor]
  have aux (x y t : Bool) : (x ^^ t) = y ↔ (x ^^ y) = t := by
    cases x <;> cases y <;> cases t <;> decide
  exact if_congr (aux _ _ _) rfl rfl

theorem sumPhases (w x y z : Bool) (t : Bool) :
    (2 : ℂ)⁻¹ * ∑ p : Fin 4, (if t = pauliFlips p then
        pauliPhase p w * pauliPhase p x * conj (pauliPhase p y * pauliPhase p z) else 0) =
      if (w ^^ x) = (y ^^ z) then 1 else 0 := by
  cases t <;> cases w <;> cases x <;> cases y <;> cases z <;>
    norm_num [Fin.sum_univ_four, pauliPhase, pauliFlips, Complex.I_mul_I]

theorem site_value (c : Cube) (k : ℕ) : site c k = if good c k then 1 else 0 := by
  let t := (shift c.1.1).testBit k
  let same : Prop := (shift c.1.2).testBit k = t ∧ (shift c.2.1).testBit k = t ∧
    (shift c.2.2).testBit k = t
  by_cases h : same
  · obtain ⟨h₁,h₂,h₃⟩ := h
    unfold site good
    simp only [word, bitEntry_iff, h₁, h₂, h₃, t, true_and]
    rw [← sumPhases _ _ _ _ t]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases hf : (shift c.1.1).testBit k = pauliFlips p <;> simp [t, hf]
  · have ng : ¬ good c k := fun ⟨a,b,d,_⟩ => h ⟨a,b,d⟩
    rw [if_neg ng, site, sum_eq_zero, mul_zero]
    intro p _
    simp only [word, bitEntry_iff]
    by_cases h₀ : t = pauliFlips p
    · by_cases h₁ : (shift c.1.2).testBit k = t
      · by_cases h₂ : (shift c.2.1).testBit k = t
        · have h₃ : (shift c.2.2).testBit k ≠ t := fun he => h ⟨h₁,h₂,he⟩
          simp [← h₀, h₃]
        · simp [← h₀, h₂]
      · simp [← h₀, h₁]
    · simp [show (shift c.1.1).testBit k ≠ pauliFlips p from h₀]

def affine (c : Cube) : Prop :=
  shift c.1.2 = shift c.1.1 ∧ shift c.2.1 = shift c.1.1 ∧ shift c.2.2 = shift c.1.1 ∧
    (c.1.1.2.val ^^^ c.1.2.2.val) = (c.2.1.2.val ^^^ c.2.2.2.val)

instance (c : Cube) : Decidable (affine c) := by unfold affine; infer_instance

theorem all_good (c : Cube) (hn : 3 ≤ n) : (∀ i : Fin n, good c i.val) ↔ affine c := by
  have bit (x y : ℕ) : x = y ↔ ∀ k, x.testBit k = y.testBit k :=
    ⟨by rintro rfl _; rfl, Nat.eq_of_testBit_eq⟩
  have h : (∀ i : Fin n, good c i.val) ↔ (∀ k : ℕ, good c k) := by
    constructor
    · intro h k
      by_cases hk : k < n
      · exact h ⟨k,hk⟩
      · by_contra he
        have ht := site_high c k (by omega)
        rw [site_value, if_neg he] at ht
        exact zero_ne_one ht
    · exact fun h i => h _
  rw [h]
  unfold affine
  rw [bit, bit (shift c.2.1), bit (shift c.2.2), bit (_ ^^^ _)]
  simp only [good, forall_and, Nat.testBit_xor]

theorem cb_moment (hn : 3 ≤ n) (c : Cube) :
    moment (cb n) c = if affine c then 1 else 0 := by
  rw [cb_factor]
  simp only [site_value, prod_boole, mem_univ, forall_const, all_good c hn]

def target (μ : L → ℝ) : ℝ := ∑ c, if affine c then wt μ c else 0

theorem cb_purity (ha : 3 ≤ a) (hb : 3 ≤ b) (μ : L → ℝ) :
    stabilizerPurity (psiCB a b μ) = target μ := by
  apply Complex.ofReal_injective
  rw [cb_tensor, purity, target, Complex.ofReal_sum]
  apply sum_congr rfl
  intro c _
  rw [cb_moment ha, cb_moment hb]
  split <;> simp
abbrev D := Fin 8
def pad (μ : L → ℝ) (i : ℕ) := if h : i < 7 then μ ⟨i,h⟩ else 0
def along (μ : L → ℝ) (d i : ℕ) := pad μ (d ^^^ i) * pad μ i
def corr (μ : L → ℝ) (d r : D) :=
  ∑ i : L, along μ d.val i.val * along μ d.val (i.val ^^^ r.val)

theorem xor_eq (i j k : ℕ) : i ^^^ j = k ↔ i = k ^^^ j := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

theorem sum_pad (μ : L → ℝ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ i : L, if i.val = k then μ i * f i.val else 0) = pad μ k * f k := by
  unfold pad
  split
  · rename_i h
    rw [sum_eq_single (⟨k,h⟩ : L)]
    · simp
    · intro j _ hj
      exact if_neg (fun h => hj (Fin.ext h))
    · simp
  · rename_i h
    rw [sum_eq_zero, zero_mul]
    intro j _
    exact if_neg (by omega)

theorem sum_edge (μ : L → ℝ) (d : D) (f : ℕ → ℝ) :
    (∑ e : Edge, if shift e = d.val then w μ e * f e.2.val else 0) =
      ∑ i : L, along μ d.val i.val * f i.val := by
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [shift, w, xor_eq _ i.val d.val, mul_assoc]
  rw [sum_pad μ (fun _ => μ i * f i.val)]
  simp [along, pad, mul_assoc]

def block (μ : L → ℝ) (d r : D) (z : Edge × Edge) : ℝ :=
  if shift z.1 = d.val ∧ shift z.2 = d.val ∧ z.1.2.val ^^^ z.2.2.val = r.val then
    w μ z.1 * w μ z.2 else 0

theorem block_corr (μ : L → ℝ) (d r : D) :
    (∑ z, block μ d r z) = corr μ d r := by
  have h (j : ℕ) :
      (∑ e, if shift e = d.val ∧ j ^^^ e.2.val = r.val then w μ e else 0) =
        along μ d.val (j ^^^ r.val) := by
    have first (k : ℕ) : j ^^^ k = r.val ↔ k = j ^^^ r.val := by
      rw [Nat.xor_comm j k, xor_eq, Nat.xor_comm r.val]
    simp only [ite_and, first]
    have he := sum_edge μ d (fun k => if k = j ^^^ r.val then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at he
    rw [he]
    have ht := sum_pad μ (fun k => pad μ (d.val ^^^ k)) (j ^^^ r.val)
    simp only [along, show ∀ i : L, pad μ i.val = μ i from fun i => by simp [pad]]
    simpa only [mul_comm] using ht
  rw [Fintype.sum_prod_type]
  trans ∑ e : Edge, if shift e = d.val then w μ e * along μ d.val (e.2.val ^^^ r.val) else 0
  · apply sum_congr rfl
    intro e _
    rw [← h e.2.val]
    by_cases hx : shift e = d.val <;> simp [block, hx, mul_sum, mul_ite]
  · exact sum_edge μ d (fun k => along μ d.val (k ^^^ r.val))

theorem xor_small (i j : L) : i.val ^^^ j.val < 8 := by
  have h : ∀ i j : Fin 7, i.val ^^^ j.val < 8 := by decide
  exact h i j

theorem block_mul (μ : L → ℝ) (z z' : Edge × Edge) :
    (∑ d, ∑ r, block μ d r z * block μ d r z') =
      if affine (z,z') then wt μ (z,z') else 0 := by
  let d : D := ⟨shift z.1, xor_small _ _⟩
  let r : D := ⟨z.1.2.val ^^^ z.2.2.val, xor_small _ _⟩
  rw [sum_eq_single d, sum_eq_single r]
  · simp only [block, affine, wt, d, r, true_and]
    simp only [and_true, eq_comm (a := z.1.2.val ^^^ z.2.2.val) (b := z'.1.2.val ^^^ z'.2.2.val)]
    by_cases hh : shift z.2 = shift z.1 <;> simp [hh, mul_ite]
  · intro i _ hi
    have hne : z.1.2.val ^^^ z.2.2.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [block, hne]
  · simp
  · intro i _ hi
    have hne : shift z.1 ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [block, hne]
  · simp

theorem target_corr (μ : L → ℝ) :
    target μ = ∑ d : D, ∑ r : D, corr μ d r ^ 2 := by
  have hc (d r : D) : corr μ d r ^ 2 =
      ∑ c : Cube, block μ d r c.1 * block μ d r c.2 := by
    rw [Fintype.sum_prod_type, sq, ← block_corr, sum_mul]
    simp_rw [mul_sum]
  have hr (d : D) : (∑ r, corr μ d r ^ 2) =
      ∑ c : Cube, ∑ r, block μ d r c.1 * block μ d r c.2 := by
    simp_rw [hc]
    rw [sum_comm]
  simp_rw [hr]
  rw [sum_comm (s := (univ : Finset D))]
  exact sum_congr rfl (fun c _ => (block_mul μ c.1 c.2).symm)

def formula (μ : L → ℝ) : ℝ :=
  7 * ((μ 0) ^ 4 + (μ 1) ^ 4 + (μ 2) ^ 4 + (μ 3) ^ 4 + (μ 4) ^ 4 + (μ 5) ^ 4 + (μ 6) ^ 4) ^ 2 -
  6 * ((μ 0) ^ 8 + (μ 1) ^ 8 + (μ 2) ^ 8 + (μ 3) ^ 8 + (μ 4) ^ 8 + (μ 5) ^ 8 + (μ 6) ^ 8) +
  168 * ((μ 0) ^ 2 * (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 3) ^ 2 +
    (μ 0) ^ 2 * (μ 1) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2 +
    (μ 0) ^ 2 * (μ 2) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 0) ^ 2 * (μ 3) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 5) ^ 2 * (μ 6) ^ 2 +
    (μ 1) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 6) ^ 2 +
    (μ 2) ^ 2 * (μ 3) ^ 2 * (μ 4) ^ 2 * (μ 5) ^ 2)

theorem seven_sum (f : L → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [L, Fin.sum_univ_succ]
  ring

theorem eight_sum (f : D → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [D, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1200000 in
theorem row_0 (μ : L → ℝ) : (∑ r, corr μ 0 r ^ 2) =
    ((μ 0) ^ 4 + (μ 1) ^ 4 + (μ 2) ^ 4 + (μ 3) ^ 4 + (μ 4) ^ 4 + (μ 5) ^ 4 + (μ 6) ^ 4) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 1) ^ 2 + (μ 2) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 2) ^ 2 + (μ 1) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 3) ^ 2 + (μ 1) ^ 2 * (μ 2) ^ 2 + (μ 5) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 4) ^ 2 + (μ 1) ^ 2 * (μ 5) ^ 2 + (μ 2) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 5) ^ 2 + (μ 1) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (2 * ((μ 1) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 5) ^ 2 + (μ 3) ^ 2 * (μ 4) ^ 2)) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 0 * μ 0 * (μ 0 * μ 0)) + (μ 1 * μ 1 * (μ 1 * μ 1)) + (μ 2 * μ 2 * (μ 2 * μ 2)) + (μ 3 * μ 3 * (μ 3 * μ 3)) + (μ 4 * μ 4 * (μ 4 * μ 4)) + (μ 5 * μ 5 * (μ 5 * μ 5)) + (μ 6 * μ 6 * (μ 6 * μ 6))) ^ 2 +
    ((μ 0 * μ 0 * (μ 1 * μ 1)) + (μ 1 * μ 1 * (μ 0 * μ 0)) + (μ 2 * μ 2 * (μ 3 * μ 3)) + (μ 3 * μ 3 * (μ 2 * μ 2)) + (μ 4 * μ 4 * (μ 5 * μ 5)) + (μ 5 * μ 5 * (μ 4 * μ 4)) + (μ 6 * μ 6 * (0 * 0))) ^ 2 +
    ((μ 0 * μ 0 * (μ 2 * μ 2)) + (μ 1 * μ 1 * (μ 3 * μ 3)) + (μ 2 * μ 2 * (μ 0 * μ 0)) + (μ 3 * μ 3 * (μ 1 * μ 1)) + (μ 4 * μ 4 * (μ 6 * μ 6)) + (μ 5 * μ 5 * (0 * 0)) + (μ 6 * μ 6 * (μ 4 * μ 4))) ^ 2 +
    ((μ 0 * μ 0 * (μ 3 * μ 3)) + (μ 1 * μ 1 * (μ 2 * μ 2)) + (μ 2 * μ 2 * (μ 1 * μ 1)) + (μ 3 * μ 3 * (μ 0 * μ 0)) + (μ 4 * μ 4 * (0 * 0)) + (μ 5 * μ 5 * (μ 6 * μ 6)) + (μ 6 * μ 6 * (μ 5 * μ 5))) ^ 2 +
    ((μ 0 * μ 0 * (μ 4 * μ 4)) + (μ 1 * μ 1 * (μ 5 * μ 5)) + (μ 2 * μ 2 * (μ 6 * μ 6)) + (μ 3 * μ 3 * (0 * 0)) + (μ 4 * μ 4 * (μ 0 * μ 0)) + (μ 5 * μ 5 * (μ 1 * μ 1)) + (μ 6 * μ 6 * (μ 2 * μ 2))) ^ 2 +
    ((μ 0 * μ 0 * (μ 5 * μ 5)) + (μ 1 * μ 1 * (μ 4 * μ 4)) + (μ 2 * μ 2 * (0 * 0)) + (μ 3 * μ 3 * (μ 6 * μ 6)) + (μ 4 * μ 4 * (μ 1 * μ 1)) + (μ 5 * μ 5 * (μ 0 * μ 0)) + (μ 6 * μ 6 * (μ 3 * μ 3))) ^ 2 +
    ((μ 0 * μ 0 * (μ 6 * μ 6)) + (μ 1 * μ 1 * (0 * 0)) + (μ 2 * μ 2 * (μ 4 * μ 4)) + (μ 3 * μ 3 * (μ 5 * μ 5)) + (μ 4 * μ 4 * (μ 2 * μ 2)) + (μ 5 * μ 5 * (μ 3 * μ 3)) + (μ 6 * μ 6 * (μ 0 * μ 0))) ^ 2 +
    ((μ 0 * μ 0 * (0 * 0)) + (μ 1 * μ 1 * (μ 6 * μ 6)) + (μ 2 * μ 2 * (μ 5 * μ 5)) + (μ 3 * μ 3 * (μ 4 * μ 4)) + (μ 4 * μ 4 * (μ 3 * μ 3)) + (μ 5 * μ 5 * (μ 2 * μ 2)) + (μ 6 * μ 6 * (μ 1 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_1 (μ : L → ℝ) : (∑ r, corr μ 1 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 1) ^ 2 + (μ 2) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 1) ^ 2 + (μ 2) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 1 * μ 0 * (μ 1 * μ 0)) + (μ 0 * μ 1 * (μ 0 * μ 1)) + (μ 3 * μ 2 * (μ 3 * μ 2)) + (μ 2 * μ 3 * (μ 2 * μ 3)) + (μ 5 * μ 4 * (μ 5 * μ 4)) + (μ 4 * μ 5 * (μ 4 * μ 5)) + (0 * μ 6 * (0 * μ 6))) ^ 2 +
    ((μ 1 * μ 0 * (μ 0 * μ 1)) + (μ 0 * μ 1 * (μ 1 * μ 0)) + (μ 3 * μ 2 * (μ 2 * μ 3)) + (μ 2 * μ 3 * (μ 3 * μ 2)) + (μ 5 * μ 4 * (μ 4 * μ 5)) + (μ 4 * μ 5 * (μ 5 * μ 4)) + (0 * μ 6 * (μ 6 * 0))) ^ 2 +
    ((μ 1 * μ 0 * (μ 3 * μ 2)) + (μ 0 * μ 1 * (μ 2 * μ 3)) + (μ 3 * μ 2 * (μ 1 * μ 0)) + (μ 2 * μ 3 * (μ 0 * μ 1)) + (μ 5 * μ 4 * (0 * μ 6)) + (μ 4 * μ 5 * (μ 6 * 0)) + (0 * μ 6 * (μ 5 * μ 4))) ^ 2 +
    ((μ 1 * μ 0 * (μ 2 * μ 3)) + (μ 0 * μ 1 * (μ 3 * μ 2)) + (μ 3 * μ 2 * (μ 0 * μ 1)) + (μ 2 * μ 3 * (μ 1 * μ 0)) + (μ 5 * μ 4 * (μ 6 * 0)) + (μ 4 * μ 5 * (0 * μ 6)) + (0 * μ 6 * (μ 4 * μ 5))) ^ 2 +
    ((μ 1 * μ 0 * (μ 5 * μ 4)) + (μ 0 * μ 1 * (μ 4 * μ 5)) + (μ 3 * μ 2 * (0 * μ 6)) + (μ 2 * μ 3 * (μ 6 * 0)) + (μ 5 * μ 4 * (μ 1 * μ 0)) + (μ 4 * μ 5 * (μ 0 * μ 1)) + (0 * μ 6 * (μ 3 * μ 2))) ^ 2 +
    ((μ 1 * μ 0 * (μ 4 * μ 5)) + (μ 0 * μ 1 * (μ 5 * μ 4)) + (μ 3 * μ 2 * (μ 6 * 0)) + (μ 2 * μ 3 * (0 * μ 6)) + (μ 5 * μ 4 * (μ 0 * μ 1)) + (μ 4 * μ 5 * (μ 1 * μ 0)) + (0 * μ 6 * (μ 2 * μ 3))) ^ 2 +
    ((μ 1 * μ 0 * (0 * μ 6)) + (μ 0 * μ 1 * (μ 6 * 0)) + (μ 3 * μ 2 * (μ 5 * μ 4)) + (μ 2 * μ 3 * (μ 4 * μ 5)) + (μ 5 * μ 4 * (μ 3 * μ 2)) + (μ 4 * μ 5 * (μ 2 * μ 3)) + (0 * μ 6 * (μ 1 * μ 0))) ^ 2 +
    ((μ 1 * μ 0 * (μ 6 * 0)) + (μ 0 * μ 1 * (0 * μ 6)) + (μ 3 * μ 2 * (μ 4 * μ 5)) + (μ 2 * μ 3 * (μ 5 * μ 4)) + (μ 5 * μ 4 * (μ 2 * μ 3)) + (μ 4 * μ 5 * (μ 3 * μ 2)) + (0 * μ 6 * (μ 0 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_2 (μ : L → ℝ) : (∑ r, corr μ 2 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 2) ^ 2 + (μ 1) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 2) ^ 2 + (μ 1) ^ 2 * (μ 3) ^ 2 + (μ 4) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 2 * μ 0 * (μ 2 * μ 0)) + (μ 3 * μ 1 * (μ 3 * μ 1)) + (μ 0 * μ 2 * (μ 0 * μ 2)) + (μ 1 * μ 3 * (μ 1 * μ 3)) + (μ 6 * μ 4 * (μ 6 * μ 4)) + (0 * μ 5 * (0 * μ 5)) + (μ 4 * μ 6 * (μ 4 * μ 6))) ^ 2 +
    ((μ 2 * μ 0 * (μ 3 * μ 1)) + (μ 3 * μ 1 * (μ 2 * μ 0)) + (μ 0 * μ 2 * (μ 1 * μ 3)) + (μ 1 * μ 3 * (μ 0 * μ 2)) + (μ 6 * μ 4 * (0 * μ 5)) + (0 * μ 5 * (μ 6 * μ 4)) + (μ 4 * μ 6 * (μ 5 * 0))) ^ 2 +
    ((μ 2 * μ 0 * (μ 0 * μ 2)) + (μ 3 * μ 1 * (μ 1 * μ 3)) + (μ 0 * μ 2 * (μ 2 * μ 0)) + (μ 1 * μ 3 * (μ 3 * μ 1)) + (μ 6 * μ 4 * (μ 4 * μ 6)) + (0 * μ 5 * (μ 5 * 0)) + (μ 4 * μ 6 * (μ 6 * μ 4))) ^ 2 +
    ((μ 2 * μ 0 * (μ 1 * μ 3)) + (μ 3 * μ 1 * (μ 0 * μ 2)) + (μ 0 * μ 2 * (μ 3 * μ 1)) + (μ 1 * μ 3 * (μ 2 * μ 0)) + (μ 6 * μ 4 * (μ 5 * 0)) + (0 * μ 5 * (μ 4 * μ 6)) + (μ 4 * μ 6 * (0 * μ 5))) ^ 2 +
    ((μ 2 * μ 0 * (μ 6 * μ 4)) + (μ 3 * μ 1 * (0 * μ 5)) + (μ 0 * μ 2 * (μ 4 * μ 6)) + (μ 1 * μ 3 * (μ 5 * 0)) + (μ 6 * μ 4 * (μ 2 * μ 0)) + (0 * μ 5 * (μ 3 * μ 1)) + (μ 4 * μ 6 * (μ 0 * μ 2))) ^ 2 +
    ((μ 2 * μ 0 * (0 * μ 5)) + (μ 3 * μ 1 * (μ 6 * μ 4)) + (μ 0 * μ 2 * (μ 5 * 0)) + (μ 1 * μ 3 * (μ 4 * μ 6)) + (μ 6 * μ 4 * (μ 3 * μ 1)) + (0 * μ 5 * (μ 2 * μ 0)) + (μ 4 * μ 6 * (μ 1 * μ 3))) ^ 2 +
    ((μ 2 * μ 0 * (μ 4 * μ 6)) + (μ 3 * μ 1 * (μ 5 * 0)) + (μ 0 * μ 2 * (μ 6 * μ 4)) + (μ 1 * μ 3 * (0 * μ 5)) + (μ 6 * μ 4 * (μ 0 * μ 2)) + (0 * μ 5 * (μ 1 * μ 3)) + (μ 4 * μ 6 * (μ 2 * μ 0))) ^ 2 +
    ((μ 2 * μ 0 * (μ 5 * 0)) + (μ 3 * μ 1 * (μ 4 * μ 6)) + (μ 0 * μ 2 * (0 * μ 5)) + (μ 1 * μ 3 * (μ 6 * μ 4)) + (μ 6 * μ 4 * (μ 1 * μ 3)) + (0 * μ 5 * (μ 0 * μ 2)) + (μ 4 * μ 6 * (μ 3 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_3 (μ : L → ℝ) : (∑ r, corr μ 3 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 3) ^ 2 + (μ 1) ^ 2 * (μ 2) ^ 2 + (μ 5) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 2) * (μ 3))) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 3) ^ 2 + (μ 1) ^ 2 * (μ 2) ^ 2 + (μ 5) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 3 * μ 0 * (μ 3 * μ 0)) + (μ 2 * μ 1 * (μ 2 * μ 1)) + (μ 1 * μ 2 * (μ 1 * μ 2)) + (μ 0 * μ 3 * (μ 0 * μ 3)) + (0 * μ 4 * (0 * μ 4)) + (μ 6 * μ 5 * (μ 6 * μ 5)) + (μ 5 * μ 6 * (μ 5 * μ 6))) ^ 2 +
    ((μ 3 * μ 0 * (μ 2 * μ 1)) + (μ 2 * μ 1 * (μ 3 * μ 0)) + (μ 1 * μ 2 * (μ 0 * μ 3)) + (μ 0 * μ 3 * (μ 1 * μ 2)) + (0 * μ 4 * (μ 6 * μ 5)) + (μ 6 * μ 5 * (0 * μ 4)) + (μ 5 * μ 6 * (μ 4 * 0))) ^ 2 +
    ((μ 3 * μ 0 * (μ 1 * μ 2)) + (μ 2 * μ 1 * (μ 0 * μ 3)) + (μ 1 * μ 2 * (μ 3 * μ 0)) + (μ 0 * μ 3 * (μ 2 * μ 1)) + (0 * μ 4 * (μ 5 * μ 6)) + (μ 6 * μ 5 * (μ 4 * 0)) + (μ 5 * μ 6 * (0 * μ 4))) ^ 2 +
    ((μ 3 * μ 0 * (μ 0 * μ 3)) + (μ 2 * μ 1 * (μ 1 * μ 2)) + (μ 1 * μ 2 * (μ 2 * μ 1)) + (μ 0 * μ 3 * (μ 3 * μ 0)) + (0 * μ 4 * (μ 4 * 0)) + (μ 6 * μ 5 * (μ 5 * μ 6)) + (μ 5 * μ 6 * (μ 6 * μ 5))) ^ 2 +
    ((μ 3 * μ 0 * (0 * μ 4)) + (μ 2 * μ 1 * (μ 6 * μ 5)) + (μ 1 * μ 2 * (μ 5 * μ 6)) + (μ 0 * μ 3 * (μ 4 * 0)) + (0 * μ 4 * (μ 3 * μ 0)) + (μ 6 * μ 5 * (μ 2 * μ 1)) + (μ 5 * μ 6 * (μ 1 * μ 2))) ^ 2 +
    ((μ 3 * μ 0 * (μ 6 * μ 5)) + (μ 2 * μ 1 * (0 * μ 4)) + (μ 1 * μ 2 * (μ 4 * 0)) + (μ 0 * μ 3 * (μ 5 * μ 6)) + (0 * μ 4 * (μ 2 * μ 1)) + (μ 6 * μ 5 * (μ 3 * μ 0)) + (μ 5 * μ 6 * (μ 0 * μ 3))) ^ 2 +
    ((μ 3 * μ 0 * (μ 5 * μ 6)) + (μ 2 * μ 1 * (μ 4 * 0)) + (μ 1 * μ 2 * (0 * μ 4)) + (μ 0 * μ 3 * (μ 6 * μ 5)) + (0 * μ 4 * (μ 1 * μ 2)) + (μ 6 * μ 5 * (μ 0 * μ 3)) + (μ 5 * μ 6 * (μ 3 * μ 0))) ^ 2 +
    ((μ 3 * μ 0 * (μ 4 * 0)) + (μ 2 * μ 1 * (μ 5 * μ 6)) + (μ 1 * μ 2 * (μ 6 * μ 5)) + (μ 0 * μ 3 * (0 * μ 4)) + (0 * μ 4 * (μ 0 * μ 3)) + (μ 6 * μ 5 * (μ 1 * μ 2)) + (μ 5 * μ 6 * (μ 2 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_4 (μ : L → ℝ) : (∑ r, corr μ 4 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 4) ^ 2 + (μ 1) ^ 2 * (μ 5) ^ 2 + (μ 2) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 4) ^ 2 + (μ 1) ^ 2 * (μ 5) ^ 2 + (μ 2) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 4 * μ 0 * (μ 4 * μ 0)) + (μ 5 * μ 1 * (μ 5 * μ 1)) + (μ 6 * μ 2 * (μ 6 * μ 2)) + (0 * μ 3 * (0 * μ 3)) + (μ 0 * μ 4 * (μ 0 * μ 4)) + (μ 1 * μ 5 * (μ 1 * μ 5)) + (μ 2 * μ 6 * (μ 2 * μ 6))) ^ 2 +
    ((μ 4 * μ 0 * (μ 5 * μ 1)) + (μ 5 * μ 1 * (μ 4 * μ 0)) + (μ 6 * μ 2 * (0 * μ 3)) + (0 * μ 3 * (μ 6 * μ 2)) + (μ 0 * μ 4 * (μ 1 * μ 5)) + (μ 1 * μ 5 * (μ 0 * μ 4)) + (μ 2 * μ 6 * (μ 3 * 0))) ^ 2 +
    ((μ 4 * μ 0 * (μ 6 * μ 2)) + (μ 5 * μ 1 * (0 * μ 3)) + (μ 6 * μ 2 * (μ 4 * μ 0)) + (0 * μ 3 * (μ 5 * μ 1)) + (μ 0 * μ 4 * (μ 2 * μ 6)) + (μ 1 * μ 5 * (μ 3 * 0)) + (μ 2 * μ 6 * (μ 0 * μ 4))) ^ 2 +
    ((μ 4 * μ 0 * (0 * μ 3)) + (μ 5 * μ 1 * (μ 6 * μ 2)) + (μ 6 * μ 2 * (μ 5 * μ 1)) + (0 * μ 3 * (μ 4 * μ 0)) + (μ 0 * μ 4 * (μ 3 * 0)) + (μ 1 * μ 5 * (μ 2 * μ 6)) + (μ 2 * μ 6 * (μ 1 * μ 5))) ^ 2 +
    ((μ 4 * μ 0 * (μ 0 * μ 4)) + (μ 5 * μ 1 * (μ 1 * μ 5)) + (μ 6 * μ 2 * (μ 2 * μ 6)) + (0 * μ 3 * (μ 3 * 0)) + (μ 0 * μ 4 * (μ 4 * μ 0)) + (μ 1 * μ 5 * (μ 5 * μ 1)) + (μ 2 * μ 6 * (μ 6 * μ 2))) ^ 2 +
    ((μ 4 * μ 0 * (μ 1 * μ 5)) + (μ 5 * μ 1 * (μ 0 * μ 4)) + (μ 6 * μ 2 * (μ 3 * 0)) + (0 * μ 3 * (μ 2 * μ 6)) + (μ 0 * μ 4 * (μ 5 * μ 1)) + (μ 1 * μ 5 * (μ 4 * μ 0)) + (μ 2 * μ 6 * (0 * μ 3))) ^ 2 +
    ((μ 4 * μ 0 * (μ 2 * μ 6)) + (μ 5 * μ 1 * (μ 3 * 0)) + (μ 6 * μ 2 * (μ 0 * μ 4)) + (0 * μ 3 * (μ 1 * μ 5)) + (μ 0 * μ 4 * (μ 6 * μ 2)) + (μ 1 * μ 5 * (0 * μ 3)) + (μ 2 * μ 6 * (μ 4 * μ 0))) ^ 2 +
    ((μ 4 * μ 0 * (μ 3 * 0)) + (μ 5 * μ 1 * (μ 2 * μ 6)) + (μ 6 * μ 2 * (μ 1 * μ 5)) + (0 * μ 3 * (μ 0 * μ 4)) + (μ 0 * μ 4 * (0 * μ 3)) + (μ 1 * μ 5 * (μ 6 * μ 2)) + (μ 2 * μ 6 * (μ 5 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_5 (μ : L → ℝ) : (∑ r, corr μ 5 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 5) ^ 2 + (μ 1) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 1) * (μ 4) * (μ 5))) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 5) ^ 2 + (μ 1) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 6) ^ 2)) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 5 * μ 0 * (μ 5 * μ 0)) + (μ 4 * μ 1 * (μ 4 * μ 1)) + (0 * μ 2 * (0 * μ 2)) + (μ 6 * μ 3 * (μ 6 * μ 3)) + (μ 1 * μ 4 * (μ 1 * μ 4)) + (μ 0 * μ 5 * (μ 0 * μ 5)) + (μ 3 * μ 6 * (μ 3 * μ 6))) ^ 2 +
    ((μ 5 * μ 0 * (μ 4 * μ 1)) + (μ 4 * μ 1 * (μ 5 * μ 0)) + (0 * μ 2 * (μ 6 * μ 3)) + (μ 6 * μ 3 * (0 * μ 2)) + (μ 1 * μ 4 * (μ 0 * μ 5)) + (μ 0 * μ 5 * (μ 1 * μ 4)) + (μ 3 * μ 6 * (μ 2 * 0))) ^ 2 +
    ((μ 5 * μ 0 * (0 * μ 2)) + (μ 4 * μ 1 * (μ 6 * μ 3)) + (0 * μ 2 * (μ 5 * μ 0)) + (μ 6 * μ 3 * (μ 4 * μ 1)) + (μ 1 * μ 4 * (μ 3 * μ 6)) + (μ 0 * μ 5 * (μ 2 * 0)) + (μ 3 * μ 6 * (μ 1 * μ 4))) ^ 2 +
    ((μ 5 * μ 0 * (μ 6 * μ 3)) + (μ 4 * μ 1 * (0 * μ 2)) + (0 * μ 2 * (μ 4 * μ 1)) + (μ 6 * μ 3 * (μ 5 * μ 0)) + (μ 1 * μ 4 * (μ 2 * 0)) + (μ 0 * μ 5 * (μ 3 * μ 6)) + (μ 3 * μ 6 * (μ 0 * μ 5))) ^ 2 +
    ((μ 5 * μ 0 * (μ 1 * μ 4)) + (μ 4 * μ 1 * (μ 0 * μ 5)) + (0 * μ 2 * (μ 3 * μ 6)) + (μ 6 * μ 3 * (μ 2 * 0)) + (μ 1 * μ 4 * (μ 5 * μ 0)) + (μ 0 * μ 5 * (μ 4 * μ 1)) + (μ 3 * μ 6 * (0 * μ 2))) ^ 2 +
    ((μ 5 * μ 0 * (μ 0 * μ 5)) + (μ 4 * μ 1 * (μ 1 * μ 4)) + (0 * μ 2 * (μ 2 * 0)) + (μ 6 * μ 3 * (μ 3 * μ 6)) + (μ 1 * μ 4 * (μ 4 * μ 1)) + (μ 0 * μ 5 * (μ 5 * μ 0)) + (μ 3 * μ 6 * (μ 6 * μ 3))) ^ 2 +
    ((μ 5 * μ 0 * (μ 3 * μ 6)) + (μ 4 * μ 1 * (μ 2 * 0)) + (0 * μ 2 * (μ 1 * μ 4)) + (μ 6 * μ 3 * (μ 0 * μ 5)) + (μ 1 * μ 4 * (0 * μ 2)) + (μ 0 * μ 5 * (μ 6 * μ 3)) + (μ 3 * μ 6 * (μ 5 * μ 0))) ^ 2 +
    ((μ 5 * μ 0 * (μ 2 * 0)) + (μ 4 * μ 1 * (μ 3 * μ 6)) + (0 * μ 2 * (μ 0 * μ 5)) + (μ 6 * μ 3 * (μ 1 * μ 4)) + (μ 1 * μ 4 * (μ 6 * μ 3)) + (μ 0 * μ 5 * (0 * μ 2)) + (μ 3 * μ 6 * (μ 4 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_6 (μ : L → ℝ) : (∑ r, corr μ 6 r ^ 2) =
    (2 * ((μ 0) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 2) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 0) * (μ 3) * (μ 5) * (μ 6))) ^ 2 +
    (2 * ((μ 0) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 4) ^ 2 + (μ 3) ^ 2 * (μ 5) ^ 2)) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((μ 6 * μ 0 * (μ 6 * μ 0)) + (0 * μ 1 * (0 * μ 1)) + (μ 4 * μ 2 * (μ 4 * μ 2)) + (μ 5 * μ 3 * (μ 5 * μ 3)) + (μ 2 * μ 4 * (μ 2 * μ 4)) + (μ 3 * μ 5 * (μ 3 * μ 5)) + (μ 0 * μ 6 * (μ 0 * μ 6))) ^ 2 +
    ((μ 6 * μ 0 * (0 * μ 1)) + (0 * μ 1 * (μ 6 * μ 0)) + (μ 4 * μ 2 * (μ 5 * μ 3)) + (μ 5 * μ 3 * (μ 4 * μ 2)) + (μ 2 * μ 4 * (μ 3 * μ 5)) + (μ 3 * μ 5 * (μ 2 * μ 4)) + (μ 0 * μ 6 * (μ 1 * 0))) ^ 2 +
    ((μ 6 * μ 0 * (μ 4 * μ 2)) + (0 * μ 1 * (μ 5 * μ 3)) + (μ 4 * μ 2 * (μ 6 * μ 0)) + (μ 5 * μ 3 * (0 * μ 1)) + (μ 2 * μ 4 * (μ 0 * μ 6)) + (μ 3 * μ 5 * (μ 1 * 0)) + (μ 0 * μ 6 * (μ 2 * μ 4))) ^ 2 +
    ((μ 6 * μ 0 * (μ 5 * μ 3)) + (0 * μ 1 * (μ 4 * μ 2)) + (μ 4 * μ 2 * (0 * μ 1)) + (μ 5 * μ 3 * (μ 6 * μ 0)) + (μ 2 * μ 4 * (μ 1 * 0)) + (μ 3 * μ 5 * (μ 0 * μ 6)) + (μ 0 * μ 6 * (μ 3 * μ 5))) ^ 2 +
    ((μ 6 * μ 0 * (μ 2 * μ 4)) + (0 * μ 1 * (μ 3 * μ 5)) + (μ 4 * μ 2 * (μ 0 * μ 6)) + (μ 5 * μ 3 * (μ 1 * 0)) + (μ 2 * μ 4 * (μ 6 * μ 0)) + (μ 3 * μ 5 * (0 * μ 1)) + (μ 0 * μ 6 * (μ 4 * μ 2))) ^ 2 +
    ((μ 6 * μ 0 * (μ 3 * μ 5)) + (0 * μ 1 * (μ 2 * μ 4)) + (μ 4 * μ 2 * (μ 1 * 0)) + (μ 5 * μ 3 * (μ 0 * μ 6)) + (μ 2 * μ 4 * (0 * μ 1)) + (μ 3 * μ 5 * (μ 6 * μ 0)) + (μ 0 * μ 6 * (μ 5 * μ 3))) ^ 2 +
    ((μ 6 * μ 0 * (μ 0 * μ 6)) + (0 * μ 1 * (μ 1 * 0)) + (μ 4 * μ 2 * (μ 2 * μ 4)) + (μ 5 * μ 3 * (μ 3 * μ 5)) + (μ 2 * μ 4 * (μ 4 * μ 2)) + (μ 3 * μ 5 * (μ 5 * μ 3)) + (μ 0 * μ 6 * (μ 6 * μ 0))) ^ 2 +
    ((μ 6 * μ 0 * (μ 1 * 0)) + (0 * μ 1 * (μ 0 * μ 6)) + (μ 4 * μ 2 * (μ 3 * μ 5)) + (μ 5 * μ 3 * (μ 2 * μ 4)) + (μ 2 * μ 4 * (μ 5 * μ 3)) + (μ 3 * μ 5 * (μ 4 * μ 2)) + (μ 0 * μ 6 * (0 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 1200000 in
theorem row_7 (μ : L → ℝ) : (∑ r, corr μ 7 r ^ 2) =
    (2 * ((μ 1) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 5) ^ 2 + (μ 3) ^ 2 * (μ 4) ^ 2)) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 2) * (μ 5) * (μ 6))) ^ 2 +
    (4 * ((μ 1) * (μ 3) * (μ 4) * (μ 6))) ^ 2 +
    (4 * ((μ 2) * (μ 3) * (μ 4) * (μ 5))) ^ 2 +
    (2 * ((μ 1) ^ 2 * (μ 6) ^ 2 + (μ 2) ^ 2 * (μ 5) ^ 2 + (μ 3) ^ 2 * (μ 4) ^ 2)) ^ 2 := by
  rw [eight_sum]
  simp only [corr, seven_sum]
  change ((0 * μ 0 * (0 * μ 0)) + (μ 6 * μ 1 * (μ 6 * μ 1)) + (μ 5 * μ 2 * (μ 5 * μ 2)) + (μ 4 * μ 3 * (μ 4 * μ 3)) + (μ 3 * μ 4 * (μ 3 * μ 4)) + (μ 2 * μ 5 * (μ 2 * μ 5)) + (μ 1 * μ 6 * (μ 1 * μ 6))) ^ 2 +
    ((0 * μ 0 * (μ 6 * μ 1)) + (μ 6 * μ 1 * (0 * μ 0)) + (μ 5 * μ 2 * (μ 4 * μ 3)) + (μ 4 * μ 3 * (μ 5 * μ 2)) + (μ 3 * μ 4 * (μ 2 * μ 5)) + (μ 2 * μ 5 * (μ 3 * μ 4)) + (μ 1 * μ 6 * (μ 0 * 0))) ^ 2 +
    ((0 * μ 0 * (μ 5 * μ 2)) + (μ 6 * μ 1 * (μ 4 * μ 3)) + (μ 5 * μ 2 * (0 * μ 0)) + (μ 4 * μ 3 * (μ 6 * μ 1)) + (μ 3 * μ 4 * (μ 1 * μ 6)) + (μ 2 * μ 5 * (μ 0 * 0)) + (μ 1 * μ 6 * (μ 3 * μ 4))) ^ 2 +
    ((0 * μ 0 * (μ 4 * μ 3)) + (μ 6 * μ 1 * (μ 5 * μ 2)) + (μ 5 * μ 2 * (μ 6 * μ 1)) + (μ 4 * μ 3 * (0 * μ 0)) + (μ 3 * μ 4 * (μ 0 * 0)) + (μ 2 * μ 5 * (μ 1 * μ 6)) + (μ 1 * μ 6 * (μ 2 * μ 5))) ^ 2 +
    ((0 * μ 0 * (μ 3 * μ 4)) + (μ 6 * μ 1 * (μ 2 * μ 5)) + (μ 5 * μ 2 * (μ 1 * μ 6)) + (μ 4 * μ 3 * (μ 0 * 0)) + (μ 3 * μ 4 * (0 * μ 0)) + (μ 2 * μ 5 * (μ 6 * μ 1)) + (μ 1 * μ 6 * (μ 5 * μ 2))) ^ 2 +
    ((0 * μ 0 * (μ 2 * μ 5)) + (μ 6 * μ 1 * (μ 3 * μ 4)) + (μ 5 * μ 2 * (μ 0 * 0)) + (μ 4 * μ 3 * (μ 1 * μ 6)) + (μ 3 * μ 4 * (μ 6 * μ 1)) + (μ 2 * μ 5 * (0 * μ 0)) + (μ 1 * μ 6 * (μ 4 * μ 3))) ^ 2 +
    ((0 * μ 0 * (μ 1 * μ 6)) + (μ 6 * μ 1 * (μ 0 * 0)) + (μ 5 * μ 2 * (μ 3 * μ 4)) + (μ 4 * μ 3 * (μ 2 * μ 5)) + (μ 3 * μ 4 * (μ 5 * μ 2)) + (μ 2 * μ 5 * (μ 4 * μ 3)) + (μ 1 * μ 6 * (0 * μ 0))) ^ 2 +
    ((0 * μ 0 * (μ 0 * 0)) + (μ 6 * μ 1 * (μ 1 * μ 6)) + (μ 5 * μ 2 * (μ 2 * μ 5)) + (μ 4 * μ 3 * (μ 3 * μ 4)) + (μ 3 * μ 4 * (μ 4 * μ 3)) + (μ 2 * μ 5 * (μ 5 * μ 2)) + (μ 1 * μ 6 * (μ 6 * μ 1))) ^ 2 = _
  ring

set_option maxHeartbeats 2000000 in
theorem target_formula (μ : L → ℝ) : target μ = formula μ := by
  rw [target_corr, eight_sum, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, formula]
  ring



end
end Seven

open Seven in
theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1.H2 := by
  intro a b ha hb μ
  exact (cb_purity ha hb μ).trans (target_formula μ)
