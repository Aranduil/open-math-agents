import OMAReductions.R_oeis_a402155_R1_H4_R2
import Mathlib

open OMA.S_oeis_a402155

namespace A402155H2

def fS (u : ℤ) : ℤ := (u + 3) / 4
def fE (u : ℤ) : ℤ := (u + 2) / 4
def fN (u : ℤ) : ℤ := (u + 1) / 4
def fW (u : ℤ) : ℤ := u / 4

lemma f_sum (u : ℤ) : fS u + fE u + fN u + fW u = u := by
  unfold fS fE fN fW; omega

lemma fS_mono {a b : ℤ} (h : a ≤ b) : fS a ≤ fS b := by unfold fS; omega
lemma fE_mono {a b : ℤ} (h : a ≤ b) : fE a ≤ fE b := by unfold fE; omega
lemma fN_mono {a b : ℤ} (h : a ≤ b) : fN a ≤ fN b := by unfold fN; omega
lemma fW_mono {a b : ℤ} (h : a ≤ b) : fW a ≤ fW b := by unfold fW; omega

lemma fS_zero : fS 0 = 0 := by decide
lemma fE_zero : fE 0 = 0 := by decide
lemma fN_zero : fN 0 = 0 := by decide
lemma fW_zero : fW 0 = 0 := by decide

lemma fS_succ_nat (u : ℕ) :
    fS ((u + 1 : ℕ) : ℤ) = fS (u : ℤ) + if u % 4 = 0 then 1 else 0 := by
  unfold fS; omega

lemma fE_succ_nat (u : ℕ) :
    fE ((u + 1 : ℕ) : ℤ) = fE (u : ℤ) + if u % 4 = 1 then 1 else 0 := by
  unfold fE; omega

lemma fN_succ_nat (u : ℕ) :
    fN ((u + 1 : ℕ) : ℤ) = fN (u : ℤ) + if u % 4 = 2 then 1 else 0 := by
  unfold fN; omega

lemma fW_succ_nat (u : ℕ) :
    fW ((u + 1 : ℕ) : ℤ) = fW (u : ℤ) + if u % 4 = 3 then 1 else 0 := by
  unfold fW; omega

lemma fS_decomp (b d : ℤ) : fS (4 * b + d) = b + (d + 3) / 4 := by unfold fS; omega
lemma fE_decomp (b d : ℤ) : fE (4 * b + d) = b + (d + 2) / 4 := by unfold fE; omega
lemma fN_decomp (b d : ℤ) : fN (4 * b + d) = b + (d + 1) / 4 := by unfold fN; omega
lemma fW_decomp (b d : ℤ) : fW (4 * b + d) = b + d / 4 := by unfold fW; omega

-- Local copies of A, F, B matching OMA.R_oeis_a402155_R1_H4_R2.H2 definitionally
def A (d : ℤ × ℤ → ℤ) (x y : ℤ) : ℤ :=
  (d (x, y + 1) + 3) / 4 + (d (x - 1, y) + 2) / 4 + (d (x, y - 1) + 1) / 4 + d (x + 1, y) / 4

def F (d b : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
  let x := v.1
  let y := v.2 + 1
  4 * b (x, y) - b (x, y + 1) - b (x - 1, y) - b (x + 1, y) + d (x, y) - A d x y

def B (H : ℕ) (d : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ := (F d)^[H + 1] (fun _ => 0)

def accept (n H : ℕ) (d : ℤ × ℤ → ℤ) : Prop :=
  ((∀ v, 0 ≤ d v ∧ d v < 4) ∧
   (∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)) ∧
  ∀ x : ℤ, B H d (x, 0) = if x = 0 then (n : ℤ) else 0

def X (H : ℕ) (d : ℤ × ℤ → ℤ) (m : ℤ) : ℤ := B H d (m, 1) + (d (m, 1) + 3) / 4

-- Part 1: Properties of iterating F d from 0 (top-down exact recovery & fixed point)

lemma A_eq_zero_of_high {H : ℕ} {d : ℤ × ℤ → ℤ}
    (hsupp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)
    {x y : ℤ} (hy : (H : ℤ) + 2 ≤ y) : A d x y = 0 := by
  have hd0 : ∀ v : ℤ × ℤ, (H : ℤ) + 1 ≤ v.2 → d v = 0 := by
    intro v hv; by_contra h; have := hsupp v h; omega
  unfold A
  rw [hd0 (x, y + 1) (by omega), hd0 (x - 1, y) (by omega),
      hd0 (x, y - 1) (by omega), hd0 (x + 1, y) (by omega)]
  decide

lemma iter_zero_of_high {H : ℕ} {d : ℤ × ℤ → ℤ}
    (hsupp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H) :
    ∀ k : ℕ, ∀ x y : ℤ, (H : ℤ) + 1 ≤ y → ((F d)^[k] (fun _ => 0)) (x, y) = 0 := by
  intro k
  induction k with
  | zero => intro x y _; rfl
  | succ k ih =>
    intro x y hy
    rw [Function.iterate_succ_apply']
    have hd0 : d (x, y + 1) = 0 := by
      by_contra h; have := hsupp (x, y + 1) h; omega
    simp only [F]
    rw [ih x (y + 1) (by omega), ih x (y + 1 + 1) (by omega),
        ih (x - 1) (y + 1) (by omega), ih (x + 1) (y + 1) (by omega),
        hd0, A_eq_zero_of_high hsupp (by omega)]
    ring

lemma iter_zero_of_wide {H : ℕ} {d : ℤ × ℤ → ℤ}
    (hsupp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H) :
    ∀ k : ℕ, ∀ x y : ℤ, (H : ℤ) + k < |x| → ((F d)^[k] (fun _ => 0)) (x, y) = 0 := by
  intro k
  induction k with
  | zero => intro x y _; rfl
  | succ k ih =>
    intro x y hx
    rw [Function.iterate_succ_apply']
    have hd0 : ∀ u w : ℤ, (H : ℤ) < |u| → d (u, w) = 0 := by
      intro u w hu; by_contra h
      have := hsupp (u, w) h
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hu; omega
      · rw [abs_of_neg h0] at hu; omega
    have hxm : (H : ℤ) + k < |x - 1| := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hx; rw [abs_of_neg (by omega)]; omega
    have hxp : (H : ℤ) + k < |x + 1| := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hx; rw [abs_of_neg (by omega)]; omega
    have hx0 : (H : ℤ) + k < |x| := by omega
    have hA : A d x (y + 1) = 0 := by
      unfold A
      rw [hd0 x (y + 1 + 1) (by omega), hd0 (x - 1) (y + 1) (by omega),
          hd0 x (y + 1 - 1) (by omega), hd0 (x + 1) (y + 1) (by omega)]
      decide
    simp only [F]
    rw [ih x (y + 1) hx0, ih x (y + 1 + 1) hx0,
        ih (x - 1) (y + 1) hxm, ih (x + 1) (y + 1) hxp,
        hd0 x (y + 1) (by omega), hA]
    ring

lemma iter_stab {H : ℕ} {d : ℤ × ℤ → ℤ}
    (hsupp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H) :
    ∀ k : ℕ, ∀ x y : ℤ, (H : ℤ) + 1 - k ≤ y →
      ((F d)^[k + 1] (fun _ => 0)) (x, y) = ((F d)^[k] (fun _ => 0)) (x, y) := by
  intro k
  induction k with
  | zero =>
    intro x y hy
    rw [iter_zero_of_high hsupp 1 x y (by omega)]
    rfl
  | succ k ih =>
    intro x y hy
    have h1 : (F d)^[k + 1 + 1] (fun _ => 0) = F d ((F d)^[k + 1] (fun _ => 0)) :=
      Function.iterate_succ_apply' (F d) (k + 1) _
    have h2 : (F d)^[k + 1] (fun _ => 0) = F d ((F d)^[k] (fun _ => 0)) :=
      Function.iterate_succ_apply' (F d) k _
    rw [h1]
    conv_rhs => rw [h2]
    simp only [F]
    rw [ih x (y + 1) (by omega), ih x (y + 1 + 1) (by omega),
        ih (x - 1) (y + 1) (by omega), ih (x + 1) (y + 1) (by omega)]

lemma B_fixed {H : ℕ} {d : ℤ × ℤ → ℤ}
    (hsupp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)
    (x y : ℤ) (hy : 0 ≤ y) : B H d (x, y) = F d (B H d) (x, y) := by
  unfold B
  rw [← Function.iterate_succ_apply' (F d) (H + 1)]
  exact (iter_stab hsupp (H + 1) x y (by omega)).symm

lemma iter_recover {H : ℕ} {d b : ℤ × ℤ → ℤ}
    (hbhigh : ∀ x y : ℤ, (H : ℤ) + 1 ≤ y → b (x, y) = 0)
    (hbfix : ∀ x y : ℤ, 0 ≤ y → b (x, y) = F d b (x, y)) :
    ∀ k : ℕ, ∀ x y : ℤ, 0 ≤ y → (H : ℤ) + 1 - k ≤ y →
      ((F d)^[k] (fun _ => 0)) (x, y) = b (x, y) := by
  intro k
  induction k with
  | zero =>
    intro x y _ hy
    exact (hbhigh x y (by omega)).symm
  | succ k ih =>
    intro x y hy0 hy
    rw [Function.iterate_succ_apply', hbfix x y hy0]
    simp only [F]
    rw [ih x (y + 1) (by omega) (by omega), ih x (y + 1 + 1) (by omega) (by omega),
        ih (x - 1) (y + 1) (by omega) (by omega), ih (x + 1) (y + 1) (by omega) (by omega)]

-- Part 2: Positive-part cut uniqueness of exit counts for signed balance tables

lemma cut_dir_identity {α : Type*} [DecidableEq α] (P : Finset α)
    (step inv : α → α) (hsi : ∀ a, inv (step a) = a) (his : ∀ a, step (inv a) = a)
    (g : α → ℤ) :
    (∑ v ∈ P, g v) - (∑ v ∈ P, g (inv v)) =
      (∑ v ∈ P.filter (fun v => step v ∉ P), g v) -
      (∑ v ∈ P.filter (fun v => inv v ∉ P), g (inv v)) := by
  have hL : ∑ v ∈ P, g v =
      (∑ v ∈ P.filter (fun v => step v ∈ P), g v) +
      (∑ v ∈ P.filter (fun v => step v ∉ P), g v) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun v => step v ∈ P)]
  have hR : ∑ v ∈ P, g (inv v) =
      (∑ v ∈ P.filter (fun v => inv v ∈ P), g (inv v)) +
      (∑ v ∈ P.filter (fun v => inv v ∉ P), g (inv v)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun v => inv v ∈ P)]
  have hcancel :
      ∑ v ∈ P.filter (fun v => step v ∈ P), g v =
      ∑ v ∈ P.filter (fun v => inv v ∈ P), g (inv v) := by
    refine Finset.sum_bij (fun v _ => step v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.2, by rw [hsi]; exact hv.1⟩
    · intro a _ b _ h
      have := congrArg inv h
      rwa [hsi, hsi] at this
    · intro w hw
      simp only [Finset.mem_filter] at hw
      exact ⟨inv w, Finset.mem_filter.mpr ⟨hw.2, by rw [his]; exact hw.1⟩, his w⟩
    · intro v _
      rw [hsi]
  linarith

lemma exit_le_of_balance {u₁ u₂ : ℤ × ℤ → ℤ} {M : ℕ}
    (hlow : ∀ v : ℤ × ℤ, v.2 ≤ 0 → u₁ v = 0 ∧ u₂ v = 0)
    (hfin : ∀ v : ℤ × ℤ, (M : ℤ) < |v.1| ∨ (M : ℤ) < v.2 → u₁ v = 0 ∧ u₂ v = 0)
    (hbal : ∀ x y : ℤ, 1 ≤ y →
      u₁ (x, y) - u₂ (x, y) =
        (fS (u₁ (x, y + 1)) - fS (u₂ (x, y + 1))) +
        (fE (u₁ (x - 1, y)) - fE (u₂ (x - 1, y))) +
        (fN (u₁ (x, y - 1)) - fN (u₂ (x, y - 1))) +
        (fW (u₁ (x + 1, y)) - fW (u₂ (x + 1, y)))) :
    ∀ m : ℤ, fS (u₁ (m, 1)) ≤ fS (u₂ (m, 1)) := by
  let box : Finset (ℤ × ℤ) := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (1 : ℤ) M)
  let P : Finset (ℤ × ℤ) := box.filter (fun v => u₂ v < u₁ v)
  let dS : ℤ × ℤ → ℤ := fun v => fS (u₁ v) - fS (u₂ v)
  let dE : ℤ × ℤ → ℤ := fun v => fE (u₁ v) - fE (u₂ v)
  let dN : ℤ × ℤ → ℤ := fun v => fN (u₁ v) - fN (u₂ v)
  let dW : ℤ × ℤ → ℤ := fun v => fW (u₁ v) - fW (u₂ v)
  have hmem_gt : ∀ v ∈ P, u₂ v < u₁ v := fun v hv => (Finset.mem_filter.mp hv).2
  have hnotmem_le : ∀ v, v ∉ P → u₁ v ≤ u₂ v := by
    intro v hv
    by_cases hbox : v ∈ box
    · by_contra hgt
      push Not at hgt
      exact hv (Finset.mem_filter.mpr ⟨hbox, hgt⟩)
    · have hout : v.2 ≤ 0 ∨ (M : ℤ) < |v.1| ∨ (M : ℤ) < v.2 := by
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hbox
        rcases le_or_gt 0 v.1 with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      rcases hout with h1 | h2
      · have := hlow v h1; omega
      · have := hfin v h2; omega
  have hsum_eq :
      (∑ v ∈ P, (dS v + dE v + dN v + dW v)) =
      ∑ v ∈ P, (dS (v.1, v.2 + 1) + dE (v.1 - 1, v.2) + dN (v.1, v.2 - 1) + dW (v.1 + 1, v.2)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvbox := (Finset.mem_filter.mp hv).1
    have hy1 : 1 ≤ v.2 := ((Finset.mem_Icc.mp (Finset.mem_product.mp hvbox).2).1)
    have h1 := f_sum (u₁ v)
    have h2 := f_sum (u₂ v)
    have h3 := hbal v.1 v.2 hy1
    rcases v with ⟨x, y⟩
    dsimp only [dS, dE, dN, dW] at *
    linarith
  have hcS := cut_dir_identity P (fun v => (v.1, v.2 - 1)) (fun v => (v.1, v.2 + 1))
    (fun ⟨x, y⟩ => by ext <;> simp) (fun ⟨x, y⟩ => by ext <;> simp) dS
  have hcE := cut_dir_identity P (fun v => (v.1 + 1, v.2)) (fun v => (v.1 - 1, v.2))
    (fun ⟨x, y⟩ => by ext <;> simp) (fun ⟨x, y⟩ => by ext <;> simp) dE
  have hcN := cut_dir_identity P (fun v => (v.1, v.2 + 1)) (fun v => (v.1, v.2 - 1))
    (fun ⟨x, y⟩ => by ext <;> simp) (fun ⟨x, y⟩ => by ext <;> simp) dN
  have hcW := cut_dir_identity P (fun v => (v.1 - 1, v.2)) (fun v => (v.1 + 1, v.2))
    (fun ⟨x, y⟩ => by ext <;> simp) (fun ⟨x, y⟩ => by ext <;> simp) dW
  simp only [Finset.sum_add_distrib] at hsum_eq
  have hzero :
      (∑ v ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P), dS v) +
      (∑ v ∈ P.filter (fun v => (v.1, v.2 + 1) ∉ P), -dS (v.1, v.2 + 1)) +
      (∑ v ∈ P.filter (fun v => (v.1 + 1, v.2) ∉ P), dE v) +
      (∑ v ∈ P.filter (fun v => (v.1 - 1, v.2) ∉ P), -dE (v.1 - 1, v.2)) +
      (∑ v ∈ P.filter (fun v => (v.1, v.2 + 1) ∉ P), dN v) +
      (∑ v ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P), -dN (v.1, v.2 - 1)) +
      (∑ v ∈ P.filter (fun v => (v.1 - 1, v.2) ∉ P), dW v) +
      (∑ v ∈ P.filter (fun v => (v.1 + 1, v.2) ∉ P), -dW (v.1 + 1, v.2)) = 0 := by
    simp only [Finset.sum_neg_distrib]
    linarith
  have hn1 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P), dS v :=
    Finset.sum_nonneg fun v hv => by
      have := hmem_gt v (Finset.mem_filter.mp hv).1
      exact sub_nonneg.mpr (fS_mono this.le)
  have hn2 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1, v.2 + 1) ∉ P), -dS (v.1, v.2 + 1) :=
    Finset.sum_nonneg fun v hv => by
      have := hnotmem_le _ (Finset.mem_filter.mp hv).2
      have := fS_mono this
      dsimp only [dS]; linarith
  have hn3 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1 + 1, v.2) ∉ P), dE v :=
    Finset.sum_nonneg fun v hv => by
      have := hmem_gt v (Finset.mem_filter.mp hv).1
      exact sub_nonneg.mpr (fE_mono this.le)
  have hn4 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1 - 1, v.2) ∉ P), -dE (v.1 - 1, v.2) :=
    Finset.sum_nonneg fun v hv => by
      have := hnotmem_le _ (Finset.mem_filter.mp hv).2
      have := fE_mono this
      dsimp only [dE]; linarith
  have hn5 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1, v.2 + 1) ∉ P), dN v :=
    Finset.sum_nonneg fun v hv => by
      have := hmem_gt v (Finset.mem_filter.mp hv).1
      exact sub_nonneg.mpr (fN_mono this.le)
  have hn6 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P), -dN (v.1, v.2 - 1) :=
    Finset.sum_nonneg fun v hv => by
      have := hnotmem_le _ (Finset.mem_filter.mp hv).2
      have := fN_mono this
      dsimp only [dN]; linarith
  have hn7 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1 - 1, v.2) ∉ P), dW v :=
    Finset.sum_nonneg fun v hv => by
      have := hmem_gt v (Finset.mem_filter.mp hv).1
      exact sub_nonneg.mpr (fW_mono this.le)
  have hn8 : 0 ≤ ∑ v ∈ P.filter (fun v => (v.1 + 1, v.2) ∉ P), -dW (v.1 + 1, v.2) :=
    Finset.sum_nonneg fun v hv => by
      have := hnotmem_le _ (Finset.mem_filter.mp hv).2
      have := fW_mono this
      dsimp only [dW]; linarith
  have hS0 : ∑ v ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P), dS v = 0 := by linarith
  intro m
  by_cases hmP : (m, (1 : ℤ)) ∈ P
  · have hbot : (m, (1 : ℤ) - 1) ∉ P := by
      intro hmem
      have hbox := (Finset.mem_filter.mp hmem).1
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox).2).1
      omega
    have hmemF : (m, (1 : ℤ)) ∈ P.filter (fun v => (v.1, v.2 - 1) ∉ P) :=
      Finset.mem_filter.mpr ⟨hmP, hbot⟩
    have hterm0 : dS (m, 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        sub_nonneg.mpr (fS_mono (hmem_gt v (Finset.mem_filter.mp hv).1).le)).mp hS0 _ hmemF
    dsimp only [dS] at hterm0
    linarith
  · exact fS_mono (hnotmem_le _ hmP)

lemma exit_eq_of_balance {u₁ u₂ : ℤ × ℤ → ℤ} {M : ℕ}
    (hlow : ∀ v : ℤ × ℤ, v.2 ≤ 0 → u₁ v = 0 ∧ u₂ v = 0)
    (hfin : ∀ v : ℤ × ℤ, (M : ℤ) < |v.1| ∨ (M : ℤ) < v.2 → u₁ v = 0 ∧ u₂ v = 0)
    (hbal : ∀ x y : ℤ, 1 ≤ y →
      u₁ (x, y) - u₂ (x, y) =
        (fS (u₁ (x, y + 1)) - fS (u₂ (x, y + 1))) +
        (fE (u₁ (x - 1, y)) - fE (u₂ (x - 1, y))) +
        (fN (u₁ (x, y - 1)) - fN (u₂ (x, y - 1))) +
        (fW (u₁ (x + 1, y)) - fW (u₂ (x + 1, y)))) :
    ∀ m : ℤ, fS (u₁ (m, 1)) = fS (u₂ (m, 1)) := by
  have h12 := exit_le_of_balance hlow hfin hbal
  have h21 := exit_le_of_balance (u₁ := u₂) (u₂ := u₁) (M := M)
    (fun v hv => ⟨(hlow v hv).2, (hlow v hv).1⟩)
    (fun v hv => ⟨(hfin v hv).2, (hfin v hv).1⟩)
    (fun x y hy => by have := hbal x y hy; linarith)
  intro m
  exact le_antisymm (h12 m) (h21 m)

-- Part 3: Rotor process invariants and termination

def dep (t : ℕ) (v : ℤ × ℤ) : ℕ :=
  ((Finset.range t).filter (fun k => (st k).pos = v ∧ (st k).pos.2 ≠ 0)).card

def rel (t : ℕ) : ℕ :=
  1 + ((Finset.range t).filter (fun k => (st k).pos.2 = 0)).card

def arr0 (t : ℕ) (m : ℤ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun k => (st k).pos = (m, 0))).card

lemma st_succ (t : ℕ) : st (t + 1) = step (st t) := by
  unfold st
  rw [Function.iterate_succ_apply']

lemma pos_y_nonneg : ∀ t : ℕ, 0 ≤ (st t).pos.2 := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    rw [st_succ]
    unfold step
    split_ifs with h0
    · change (0 : ℤ) ≤ 1; omega
    · change 0 ≤ ((st t).pos + dir ((st t).rot (st t).pos)).2
      rw [Prod.snd_add]
      unfold dir
      split_ifs <;> omega

lemma pos_bound : ∀ t : ℕ, |(st t).pos.1| ≤ (t : ℤ) ∧ (st t).pos.2 ≤ (t : ℤ) + 1 := by
  intro t
  induction t with
  | zero =>
    constructor <;> decide
  | succ t ih =>
    rw [abs_le] at ih ⊢
    rw [st_succ]
    unfold step
    split_ifs with h0
    · constructor
      · change -((t + 1 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ); omega
      · change (1 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) + 1; omega
    · change (-(↑(t + 1) : ℤ) ≤ ((st t).pos + dir ((st t).rot (st t).pos)).1 ∧
          ((st t).pos + dir ((st t).rot (st t).pos)).1 ≤ ↑(t + 1)) ∧
        ((st t).pos + dir ((st t).rot (st t).pos)).2 ≤ ↑(t + 1) + 1
      rw [Prod.fst_add, Prod.snd_add]
      unfold dir
      split_ifs <;> (dsimp; omega)

lemma dep_succ (t : ℕ) (v : ℤ × ℤ) :
    dep (t + 1) v = dep t v + if (st t).pos = v ∧ (st t).pos.2 ≠ 0 then 1 else 0 := by
  unfold dep
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · omega

lemma rel_succ (t : ℕ) :
    rel (t + 1) = rel t + if (st t).pos.2 = 0 then 1 else 0 := by
  unfold rel
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    · omega
    · simp
  · omega

lemma arr0_succ (t : ℕ) (m : ℤ) :
    arr0 (t + 1) m = arr0 t m + if (st (t + 1)).pos = (m, 0) then 1 else 0 := by
  unfold arr0
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · omega

lemma dep_zero_of_y_le_zero (t : ℕ) (v : ℤ × ℤ) (hv : v.2 ≤ 0) : dep t v = 0 := by
  unfold dep
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  rintro ⟨rfl, hne⟩
  have := pos_y_nonneg k
  omega

lemma dep_zero_of_bound (t : ℕ) (v : ℤ × ℤ) (hv : (t : ℤ) < |v.1| ∨ (t : ℤ) + 1 < v.2) :
    dep t v = 0 := by
  unfold dep
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  have hkt : k < t := Finset.mem_range.mp hk
  rintro ⟨rfl, _⟩
  have hb := pos_bound k
  omega

lemma rot_eq_dep_mod : ∀ t : ℕ, ∀ v : ℤ × ℤ, (st t).rot v = dep t v % 4 := by
  intro t
  induction t with
  | zero =>
    intro v
    change (0 : ℕ) = dep 0 v % 4
    simp [dep]
  | succ t ih =>
    intro v
    rw [st_succ, dep_succ]
    unfold step
    by_cases h0 : (st t).pos.2 = 0
    · rw [if_pos h0, if_neg (fun h => h.2 h0), add_zero]
      exact ih v
    · rw [if_neg h0]
      by_cases hv : v = (st t).pos
      · subst hv
        rw [if_pos ⟨rfl, h0⟩]
        change Function.update (st t).rot (st t).pos (((st t).rot (st t).pos + 1) % 4) (st t).pos =
          (dep t (st t).pos + 1) % 4
        simp [Function.update, ih]
      · have hne : ¬ ((st t).pos = v ∧ (st t).pos.2 ≠ 0) := fun h => hv h.1.symm
        rw [if_neg hne, add_zero]
        change Function.update (st t).rot (st t).pos (((st t).rot (st t).pos + 1) % 4) v =
          dep t v % 4
        simp [Function.update, hv, ih]

lemma balance_and_arr0 : ∀ t : ℕ,
    (∀ x y : ℤ, 1 ≤ y →
      (dep t (x, y) : ℤ) + (if (st t).pos = (x, y) then 1 else 0) =
        (if (x, y) = ((0 : ℤ), (1 : ℤ)) then (rel t : ℤ) else 0) +
        fS (dep t (x, y + 1)) + fE (dep t (x - 1, y)) +
        fN (dep t (x, y - 1)) + fW (dep t (x + 1, y))) ∧
    (∀ m : ℤ, (arr0 t m : ℤ) = fS (dep t (m, 1))) := by
  intro t
  induction t with
  | zero =>
    constructor
    · intro x y hy
      have hd : ∀ v, dep 0 v = 0 := fun v => by simp [dep]
      simp only [hd, Nat.cast_zero, fS_zero, fE_zero, fN_zero, fW_zero, add_zero, zero_add]
      have hpos : (st 0).pos = ((0 : ℤ), (1 : ℤ)) := rfl
      have hrel : rel 0 = 1 := by simp [rel]
      rw [hpos, hrel]
      by_cases h : ((0 : ℤ), (1 : ℤ)) = (x, y)
      · rw [if_pos h, if_pos h.symm]; norm_num
      · rw [if_neg h, if_neg (Ne.symm h)]
    · intro m
      have h0 : arr0 0 m = 0 := by
        unfold arr0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk
        have hk0 : k = 0 := by simpa using Finset.mem_range.mp hk
        subst hk0
        change ¬ (((0 : ℤ), (1 : ℤ)) = (m, 0))
        intro h; have := congrArg Prod.snd h; omega
      simp [h0, dep, fS_zero]
  | succ t ih =>
    obtain ⟨ihb, iha⟩ := ih
    by_cases h0 : (st t).pos.2 = 0
    · have hst : st (t + 1) = ⟨(st t).rot, (0, 1)⟩ := by
        rw [st_succ]; unfold step; rw [if_pos h0]
      have hdep : ∀ v, dep (t + 1) v = dep t v := fun v => by
        rw [dep_succ, if_neg (fun h => h.2 h0), add_zero]
      have hrel : rel (t + 1) = rel t + 1 := by rw [rel_succ, if_pos h0]
      constructor
      · intro x y hy
        have hpos_ne : (st t).pos ≠ (x, y) := fun h => by
          have := congrArg Prod.snd h; omega
        have hprev := ihb x y hy
        rw [if_neg hpos_ne] at hprev
        simp only [hdep, hst, hrel, Nat.cast_add, Nat.cast_one]
        by_cases h01 : (x, y) = ((0 : ℤ), (1 : ℤ))
        · rw [if_pos h01.symm, if_pos h01]; rw [if_pos h01] at hprev; linarith
        · rw [if_neg (Ne.symm h01), if_neg h01]; rw [if_neg h01] at hprev; linarith
      · intro m
        rw [arr0_succ, hdep, hst]
        have hne : ((0 : ℤ), (1 : ℤ)) ≠ (m, 0) := fun h => by
          have := congrArg Prod.snd h; omega
        rw [if_neg hne, add_zero]
        exact iha m
    · let p := (st t).pos
      have hp_def : p = (st t).pos := rfl
      have hp2 : 1 ≤ p.2 := by rw [hp_def]; have := pos_y_nonneg t; omega
      have hrot : (st t).rot p = dep t p % 4 := rot_eq_dep_mod t p
      have hst_pos : (st (t + 1)).pos = p + dir (dep t p % 4) := by
        rw [st_succ]; unfold step; rw [if_neg h0, ← hp_def, hrot]
      have hrel : rel (t + 1) = rel t := by rw [rel_succ, if_neg h0, add_zero]
      have hdep_eq : ∀ v, dep (t + 1) v = dep t v + if p = v then 1 else 0 := fun v => by
        rw [dep_succ]
        by_cases hv : p = v
        · rw [if_pos ⟨by rwa [← hp_def], h0⟩, if_pos hv]
        · rw [if_neg (fun h => hv (hp_def.trans h.1)), if_neg hv]
      have hmod : dep t p % 4 = 0 ∨ dep t p % 4 = 1 ∨ dep t p % 4 = 2 ∨ dep t p % 4 = 3 := by omega
      constructor
      · intro x y hy
        have hprev := ihb x y hy
        change (dep t (x, y) : ℤ) + (if p = (x, y) then 1 else 0) = _ at hprev
        rw [hrel, hst_pos]
        -- Express each updated term cleanly
        have hd_xy : (dep (t + 1) (x, y) : ℤ) = (dep t (x, y) : ℤ) + if p = (x, y) then 1 else 0 := by
          rw [hdep_eq]; split_ifs <;> simp
        have hS_up : fS (dep (t + 1) (x, y + 1)) = fS (dep t (x, y + 1)) +
            if p = (x, y + 1) ∧ dep t p % 4 = 0 then 1 else 0 := by
          rw [hdep_eq]
          by_cases h : p = (x, y + 1)
          · rw [h, if_pos rfl, fS_succ_nat]; simp
          · simp [h]
        have hE_lt : fE (dep (t + 1) (x - 1, y)) = fE (dep t (x - 1, y)) +
            if p = (x - 1, y) ∧ dep t p % 4 = 1 then 1 else 0 := by
          rw [hdep_eq]
          by_cases h : p = (x - 1, y)
          · rw [h, if_pos rfl, fE_succ_nat]; simp
          · simp [h]
        have hN_dn : fN (dep (t + 1) (x, y - 1)) = fN (dep t (x, y - 1)) +
            if p = (x, y - 1) ∧ dep t p % 4 = 2 then 1 else 0 := by
          rw [hdep_eq]
          by_cases h : p = (x, y - 1)
          · rw [h, if_pos rfl, fN_succ_nat]; simp
          · simp [h]
        have hW_rt : fW (dep (t + 1) (x + 1, y)) = fW (dep t (x + 1, y)) +
            if p = (x + 1, y) ∧ dep t p % 4 = 3 then 1 else 0 := by
          rw [hdep_eq]
          by_cases h : p = (x + 1, y)
          · rw [h, if_pos rfl, fW_succ_nat]; simp
          · simp [h]
        rw [hd_xy, hS_up, hE_lt, hN_dn, hW_rt]
        rcases p with ⟨px, py⟩
        rcases hmod with hm | hm | hm | hm
        · have hdir : dir (dep t (px, py) % 4) = (0, -1) := by rw [hm]; decide
          rw [hdir]
          have hiff : ((px, py) + ((0 : ℤ), (-1 : ℤ)) = (x, y)) ↔ (px, py) = (x, y + 1) := by
            simp [Prod.ext_iff]; omega
          simp only [hm, and_true, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
            show (0 : ℕ) ≠ 3 by decide, and_false, ite_false, add_zero, hiff]
          linarith
        · have hdir : dir (dep t (px, py) % 4) = (1, 0) := by rw [hm]; decide
          rw [hdir]
          have hiff : ((px, py) + ((1 : ℤ), (0 : ℤ)) = (x, y)) ↔ (px, py) = (x - 1, y) := by
            simp [Prod.ext_iff]; omega
          simp only [hm, and_true, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
            show (1 : ℕ) ≠ 3 by decide, and_false, ite_false, add_zero, hiff]
          linarith
        · have hdir : dir (dep t (px, py) % 4) = (0, 1) := by rw [hm]; decide
          rw [hdir]
          have hiff : ((px, py) + ((0 : ℤ), (1 : ℤ)) = (x, y)) ↔ (px, py) = (x, y - 1) := by
            simp [Prod.ext_iff]; omega
          simp only [hm, and_true, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 3 by decide, and_false, ite_false, add_zero, hiff]
          linarith
        · have hdir : dir (dep t (px, py) % 4) = (-1, 0) := by rw [hm]; decide
          rw [hdir]
          have hiff : ((px, py) + ((-1 : ℤ), (0 : ℤ)) = (x, y)) ↔ (px, py) = (x + 1, y) := by
            simp [Prod.ext_iff]; omega
          simp only [hm, and_true, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, and_false, ite_false, add_zero, hiff]
          linarith
      · intro m
        rw [arr0_succ, hst_pos, hdep_eq]
        have hprev := iha m
        rcases p with ⟨px, py⟩
        have hS1 : fS ((dep t (m, 1) + if (px, py) = (m, 1) then 1 else 0 : ℕ) : ℤ) =
            fS (dep t (m, 1)) + if (px, py) = (m, 1) ∧ dep t (px, py) % 4 = 0 then 1 else 0 := by
          by_cases h : (px, py) = (m, 1)
          · rw [h, if_pos rfl, fS_succ_nat]; simp
          · simp [h]
        rw [hS1]
        have hiff : ((px, py) + dir (dep t (px, py) % 4) = (m, 0)) ↔
            (px, py) = (m, 1) ∧ dep t (px, py) % 4 = 0 := by
          rcases hmod with hm | hm | hm | hm
          · rw [hm]; change ((px, py) + ((0 : ℤ), (-1 : ℤ)) = (m, 0)) ↔ _; simp [Prod.ext_iff]; omega
          · rw [hm]; change ((px, py) + ((1 : ℤ), (0 : ℤ)) = (m, 0)) ↔ _; simp [Prod.ext_iff]; omega
          · rw [hm]; change ((px, py) + ((0 : ℤ), (1 : ℤ)) = (m, 0)) ↔ _; simp [Prod.ext_iff]; omega
          · rw [hm]; change ((px, py) + ((-1 : ℤ), (0 : ℤ)) = (m, 0)) ↔ _; simp [Prod.ext_iff]; omega
        rw [Nat.cast_add, hprev]
        simp only [hiff]
        split_ifs <;> simp

-- Termination: infinitely many hits on y = 0

noncomputable def rowS (t : ℕ) (y : ℤ) : ℤ :=
  ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), fS (dep t (x, y))

noncomputable def rowN (t : ℕ) (y : ℤ) : ℤ :=
  ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), fN (dep t (x, y))

lemma rowS_nonneg (t : ℕ) (y : ℤ) : 0 ≤ rowS t y :=
  Finset.sum_nonneg fun _ _ => by unfold fS; omega

lemma rowN_le_rowS (t : ℕ) (y : ℤ) : rowN t y ≤ rowS t y :=
  Finset.sum_le_sum fun _ _ => by unfold fN fS; omega

lemma rowS_zero_of_high (t : ℕ) (y : ℤ) (hy : (t : ℤ) + 1 < y) : rowS t y = 0 := by
  unfold rowS
  apply Finset.sum_eq_zero
  intro x _
  rw [dep_zero_of_bound t (x, y) (Or.inr hy)]
  simp [fS_zero]

lemma rowN_zero_of_y_le_zero (t : ℕ) (y : ℤ) (hy : y ≤ 0) : rowN t y = 0 := by
  unfold rowN
  apply Finset.sum_eq_zero
  intro x _
  rw [dep_zero_of_y_le_zero t (x, y) hy]
  simp [fN_zero]

lemma shift_sum_eq (t : ℕ) (y : ℤ) (f : ℤ → ℤ) (hf0 : f 0 = 0) :
    (∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x - 1, y))) =
      ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x, y)) ∧
    (∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x + 1, y))) =
      ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x, y)) := by
  have hzero : ∀ x : ℤ, (t : ℤ) < |x| → f (dep t (x, y)) = 0 := fun x hx => by
    rw [dep_zero_of_bound t (x, y) (Or.inl hx)]; simpa using hf0
  have hsub : Finset.Icc (-(t : ℤ)) (t : ℤ) ⊆ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  have hmain : ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x, y)) =
      ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), f (dep t (x, y)) := by
    symm
    refine Finset.sum_subset hsub fun x hx hx' => ?_
    simp only [Finset.mem_Icc] at hx hx'
    apply hzero
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  constructor
  · rw [hmain]
    have h1 : ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x - 1, y)) =
        ∑ x ∈ Finset.Icc (-(t : ℤ) + 1) ((t : ℤ) + 1), f (dep t (x - 1, y)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun x hx hx' => ?_
      simp only [Finset.mem_Icc] at hx hx'
      apply hzero
      rw [abs_of_neg (by omega)]; omega
    rw [h1]
    refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  · rw [hmain]
    have h2 : ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1), f (dep t (x + 1, y)) =
        ∑ x ∈ Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) - 1), f (dep t (x + 1, y)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun x hx hx' => ?_
      simp only [Finset.mem_Icc] at hx hx'
      apply hzero
      rw [abs_of_nonneg (by omega)]; omega
    rw [h2]
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl

lemma row_balance (t : ℕ) (y : ℤ) (hy : 1 ≤ y) :
    rowS t y + rowN t y + (if (st t).pos.2 = y then 1 else 0) =
      (if y = 1 then (rel t : ℤ) else 0) + rowS t (y + 1) + rowN t (y - 1) := by
  let I := Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1)
  have hsum :
      ∑ x ∈ I, ((dep t (x, y) : ℤ) + (if (st t).pos = (x, y) then 1 else 0)) =
      ∑ x ∈ I, ((if (x, y) = ((0 : ℤ), (1 : ℤ)) then (rel t : ℤ) else 0) +
        fS (dep t (x, y + 1)) + fE (dep t (x - 1, y)) +
        fN (dep t (x, y - 1)) + fW (dep t (x + 1, y))) :=
    Finset.sum_congr rfl fun x _ => (balance_and_arr0 t).1 x y hy
  have hpos_in : (st t).pos.1 ∈ I := by
    have hb := (pos_bound t).1
    simp only [I, Finset.mem_Icc]
    rcases le_or_gt 0 (st t).pos.1 with h | h
    · rw [abs_of_nonneg h] at hb; omega
    · rw [abs_of_neg h] at hb; omega
  have hind : ∑ x ∈ I, (if (st t).pos = (x, y) then (1 : ℤ) else 0) =
      if (st t).pos.2 = y then 1 else 0 := by
    by_cases hpy : (st t).pos.2 = y
    · rw [if_pos hpy, Finset.sum_eq_single (st t).pos.1]
      · rw [if_pos (by ext <;> simp [hpy])]
      · intro x _ hx; rw [if_neg (fun h => hx (congrArg Prod.fst h).symm)]
      · intro hnot; exact (hnot hpos_in).elim
    · rw [if_neg hpy]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (fun h => hpy (congrArg Prod.snd h))]
  have hinj : ∑ x ∈ I, (if (x, y) = ((0 : ℤ), (1 : ℤ)) then (rel t : ℤ) else 0) =
      if y = 1 then (rel t : ℤ) else 0 := by
    have h0I : (0 : ℤ) ∈ I := by simp only [I, Finset.mem_Icc]; omega
    by_cases hy1 : y = 1
    · subst hy1
      rw [if_pos rfl, Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro x _ hx; rw [if_neg (fun h => hx (congrArg Prod.fst h))]
      · intro hnot; exact (hnot h0I).elim
    · rw [if_neg hy1]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg (fun h => hy1 (congrArg Prod.snd h))]
  have hdec : ∑ x ∈ I, (dep t (x, y) : ℤ) =
      rowS t y + (∑ x ∈ I, fE (dep t (x, y))) + rowN t y + (∑ x ∈ I, fW (dep t (x, y))) := by
    have : ∑ x ∈ I, (dep t (x, y) : ℤ) =
        ∑ x ∈ I, (fS (dep t (x, y)) + fE (dep t (x, y)) + fN (dep t (x, y)) + fW (dep t (x, y))) :=
      Finset.sum_congr rfl fun x _ => (f_sum _).symm
    rw [this]
    simp only [Finset.sum_add_distrib]
    rfl
  have hshE := (shift_sum_eq t y fE fE_zero).1
  have hshW := (shift_sum_eq t y fW fW_zero).2
  simp only [Finset.sum_add_distrib] at hsum
  rw [hdec, hind, hinj, hshE, hshW] at hsum
  change rowS t y + (∑ x ∈ I, fE (dep t (x, y))) + rowN t y + (∑ x ∈ I, fW (dep t (x, y))) +
      (if (st t).pos.2 = y then 1 else 0) =
    (if y = 1 then (rel t : ℤ) else 0) + rowS t (y + 1) + (∑ x ∈ I, fE (dep t (x, y))) +
      rowN t (y - 1) + (∑ x ∈ I, fW (dep t (x, y))) at hsum
  linarith

lemma rowS_le_rowN_pred (t : ℕ) :
    ∀ h : ℕ, 1 ≤ h →
      rowS t (h : ℤ) - rowN t ((h : ℤ) - 1) ≤ if h = 1 then (rel t : ℤ) else 0 := by
  intro h hh
  -- Telescoping sum from y = h up to y = t + 1
  have htele : ∀ k : ℕ,
      (rowS t (h : ℤ) - rowN t ((h : ℤ) - 1)) -
      (rowS t ((h : ℤ) + k) - rowN t ((h : ℤ) + k - 1)) ≤
      if h = 1 then (rel t : ℤ) else 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, sub_self]
      split_ifs <;> omega
    | succ k ih =>
      have hrb := row_balance t ((h : ℤ) + k) (by omega)
      have hstep : (rowS t ((h : ℤ) + k) - rowN t ((h : ℤ) + k - 1)) -
          (rowS t ((h : ℤ) + ((k + 1 : ℕ) : ℤ)) - rowN t ((h : ℤ) + ((k + 1 : ℕ) : ℤ) - 1)) ≤
          if (h : ℤ) + k = 1 then (rel t : ℤ) else 0 := by
        have hpos_ind : (0 : ℤ) ≤ if (st t).pos.2 = (h : ℤ) + k then 1 else 0 := by
          split_ifs <;> omega
        have heq1 : (h : ℤ) + ((k + 1 : ℕ) : ℤ) = (h : ℤ) + k + 1 := by push_cast; ring
        rw [heq1, add_sub_cancel_right]
        linarith
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, add_zero] at hstep ⊢
        have h1 : ((h : ℤ) = 1) ↔ h = 1 := by omega
        simp only [h1] at hstep
        exact hstep
      · have hne : (h : ℤ) + k ≠ 1 := by omega
        rw [if_neg hne] at hstep
        linarith
  have hbig := htele (t + 2)
  have hSbig : rowS t ((h : ℤ) + (t + 2 : ℕ)) = 0 := rowS_zero_of_high t _ (by omega)
  have hNbig : rowN t ((h : ℤ) + (t + 2 : ℕ) - 1) = 0 := by
    have h0 : 0 ≤ rowN t ((h : ℤ) + (t + 2 : ℕ) - 1) :=
      Finset.sum_nonneg fun _ _ => by unfold fN; omega
    have h1 := rowN_le_rowS t ((h : ℤ) + (t + 2 : ℕ) - 1)
    have h2 := rowS_zero_of_high t ((h : ℤ) + (t + 2 : ℕ) - 1) (by omega)
    omega
  rw [hSbig, hNbig] at hbig
  linarith

lemma rowN_lt_rowS_of_ne (t : ℕ) (y : ℤ) (hy : 1 ≤ y) (hpos : 0 < rowS t y)
    (hne : (st t).pos.2 ≠ y) : rowN t y + 1 ≤ rowS t y := by
  let I := Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1)
  let Sx := I.filter (fun x => 0 < dep t (x, y))
  have hSne : Sx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : rowS t y = 0 := by
      unfold rowS
      apply Finset.sum_eq_zero
      intro x hx
      have h0 : dep t (x, y) = 0 := by
        by_contra hpos'
        have : x ∈ Sx := Finset.mem_filter.mpr ⟨hx, by omega⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      rw [h0]; simp [fS_zero]
    omega
  let xm := Sx.max' hSne
  have hxm_mem : xm ∈ Sx := Finset.max'_mem Sx hSne
  have hxm_I : xm ∈ I := (Finset.mem_filter.mp hxm_mem).1
  have hxm_pos : 0 < dep t (xm, y) := (Finset.mem_filter.mp hxm_mem).2
  have hnext0 : dep t (xm + 1, y) = 0 := by
    by_cases hIn : xm + 1 ∈ I
    · by_contra hne0
      have hmem : xm + 1 ∈ Sx := Finset.mem_filter.mpr ⟨hIn, by omega⟩
      have hle := Finset.le_max' Sx (xm + 1) hmem
      omega
    · apply dep_zero_of_bound t (xm + 1, y)
      left
      simp only [I, Finset.mem_Icc] at hxm_I hIn
      rw [abs_of_nonneg (by omega)]; omega
  have hbal := (balance_and_arr0 t).1 (xm + 1) y hy
  have hst_ne : (st t).pos ≠ (xm + 1, y) := fun h => hne (congrArg Prod.snd h)
  rw [hnext0, Nat.cast_zero, if_neg hst_ne] at hbal
  have h1 : (0 : ℤ) ≤ if (xm + 1, y) = ((0 : ℤ), (1 : ℤ)) then (rel t : ℤ) else 0 := by
    split_ifs <;> omega
  have h2 : (0 : ℤ) ≤ fS (dep t (xm + 1, y + 1)) := by unfold fS; omega
  have h3 : (0 : ℤ) ≤ fN (dep t (xm + 1, y - 1)) := by unfold fN; omega
  have h4 : (0 : ℤ) ≤ fW (dep t (xm + 1 + 1, y)) := by unfold fW; omega
  have h5 : (0 : ℤ) ≤ fE (dep t (xm + 1 - 1, y)) := by unfold fE; omega
  have hE0 : fE (dep t (xm, y)) = 0 := by
    have : xm + 1 - 1 = xm := by ring
    rw [this] at hbal h5
    linarith
  have hxm_eq1 : dep t (xm, y) = 1 := by unfold fE at hE0; omega
  have hgap : fN (dep t (xm, y)) + 1 = fS (dep t (xm, y)) := by
    rw [hxm_eq1]; decide
  have hsum_le :
      ∑ x ∈ I.erase xm, fN (dep t (x, y)) ≤ ∑ x ∈ I.erase xm, fS (dep t (x, y)) :=
    Finset.sum_le_sum fun _ _ => by unfold fN fS; omega
  unfold rowN rowS
  rw [← Finset.add_sum_erase I _ hxm_I, ← Finset.add_sum_erase I _ hxm_I]
  linarith

lemma rowS_zero_above_rel (t : ℕ) (h : ℕ) (hh : rel t + 2 ≤ h) : rowS t (h : ℤ) = 0 := by
  by_contra hne
  have hpos : 0 < rowS t (h : ℤ) := lt_of_le_of_ne (rowS_nonneg t h) (Ne.symm hne)
  -- Show for all 1 ≤ k ≤ h, 0 < rowS t k and rowS t h + h - (if pos.2 < h then 1 else 0) ≤ rowS t k + k - (if pos.2 < k then 1 else 0)
  have hdesc : ∀ d : ℕ, d < h →
      0 < rowS t ((h - d : ℕ) : ℤ) ∧
      rowS t (h : ℤ) + (h : ℤ) - (if (st t).pos.2 < (h : ℤ) then 1 else 0) ≤
        rowS t ((h - d : ℕ) : ℤ) + ((h - d : ℕ) : ℤ) -
          (if (st t).pos.2 < ((h - d : ℕ) : ℤ) then 1 else 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact ⟨hpos, le_rfl⟩
    | succ d ih =>
      intro hdh
      obtain ⟨hpos_prev, hineq_prev⟩ := ih (by omega)
      set k : ℕ := h - (d + 1) with hk_def
      have hk1 : 1 ≤ k := by omega
      have hsucc : h - d = k + 1 := by omega
      rw [hsucc] at hpos_prev hineq_prev
      have hSN := rowS_le_rowN_pred t (k + 1) (by omega)
      rw [if_neg (by omega)] at hSN
      have heq_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [heq_sub] at hSN
      have hN_le_S := rowN_le_rowS t (k : ℤ)
      have hk_pos : 0 < rowS t (k : ℤ) := by linarith
      refine ⟨hk_pos, ?_⟩
      by_cases hcur : (st t).pos.2 = (k : ℤ)
      · have h1 : (st t).pos.2 < ((k + 1 : ℕ) : ℤ) := by omega
        have h2 : ¬ ((st t).pos.2 < (k : ℤ)) := by omega
        rw [if_pos h1] at hineq_prev
        rw [if_neg h2]
        push_cast at hSN hineq_prev ⊢
        linarith
      · have hstrict := rowN_lt_rowS_of_ne t (k : ℤ) (by omega) hk_pos hcur
        have hiff : ((st t).pos.2 < ((k + 1 : ℕ) : ℤ)) ↔ ((st t).pos.2 < (k : ℤ)) := by omega
        simp only [hiff] at hineq_prev
        push_cast at hSN hineq_prev ⊢
        linarith
  obtain ⟨_, h1⟩ := hdesc (h - 1) (by omega)
  have hsub1 : h - (h - 1) = 1 := by omega
  rw [hsub1] at h1
  have hS1 := rowS_le_rowN_pred t 1 le_rfl
  rw [if_pos rfl, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl, rowN_zero_of_y_le_zero t 0 le_rfl, sub_zero] at hS1
  have hind1 : (if (st t).pos.2 < (1 : ℤ) then (1 : ℤ) else 0) ≥ 0 := by split_ifs <;> omega
  have hindh : (if (st t).pos.2 < (h : ℤ) then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
  have hhZ : (rel t : ℤ) + 2 ≤ (h : ℤ) := by exact_mod_cast hh
  push_cast at h1 hS1 ⊢
  linarith

lemma infinite_hits : Set.Infinite {t : ℕ | (st t).pos.2 = 0} := by
  rw [Set.infinite_iff_exists_gt]
  intro T₀
  by_contra hno
  push Not at hno
  have hnz : ∀ t, T₀ < t → (st t).pos.2 ≠ 0 := fun t ht heq => (hno t heq).not_gt ht
  let R := rel (T₀ + 1)
  have hrel_const : ∀ t, T₀ + 1 ≤ t → rel t = R := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [rel_succ, if_neg (hnz t (by omega)), add_zero, ih]
  let t := T₀ + 1 + 4 * R * (R + 1) + 1
  have ht_ge : T₀ + 1 ≤ t := by omega
  have hR : rel t = R := hrel_const t ht_ge
  let I := Finset.Icc (-(t : ℤ) - 1) ((t : ℤ) + 1)
  let Y := Finset.Icc (1 : ℤ) ((R : ℤ) + 1)
  let box := I ×ˢ Y
  -- Every departure time k in [T₀ + 1, t) lands inside box
  have hdep_count :
      t - (T₀ + 1) ≤ ∑ v ∈ box, dep t v := by
    let K := Finset.Ico (T₀ + 1) t
    have hKcard : K.card = t - (T₀ + 1) := by simp [K]
    rw [← hKcard]
    have hKsub : K ⊆ box.biUnion (fun v => (Finset.range t).filter (fun k => (st k).pos = v ∧ (st k).pos.2 ≠ 0)) := by
      intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      have hkne : (st k).pos.2 ≠ 0 := hnz k (by omega)
      have hky1 : 1 ≤ (st k).pos.2 := by have := pos_y_nonneg k; omega
      have hkx : (st k).pos.1 ∈ I := by
        have hb := (pos_bound k).1
        simp only [I, Finset.mem_Icc]
        rcases le_or_gt 0 (st k).pos.1 with h | h
        · rw [abs_of_nonneg h] at hb; omega
        · rw [abs_of_neg h] at hb; omega
      have hdep_pos : 0 < dep t (st k).pos := by
        unfold dep
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, rfl, hkne⟩⟩
      have hky_hi : (st k).pos.2 ≤ (R : ℤ) + 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨yN, hyN⟩ : ∃ yN : ℕ, (st k).pos.2 = (yN : ℤ) := ⟨(st k).pos.2.toNat, by omega⟩
        have hS0 := rowS_zero_above_rel t yN (by omega)
        rw [← hyN] at hS0
        have hle : fS (dep t (st k).pos) ≤ rowS t (st k).pos.2 :=
          Finset.single_le_sum (f := fun x => fS (dep t (x, (st k).pos.2)))
            (fun x _ => by unfold fS; omega) hkx
        have hfpos : 1 ≤ fS (dep t (st k).pos) := by unfold fS; omega
        omega
      refine Finset.mem_biUnion.mpr ⟨(st k).pos, ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hkx, Finset.mem_Icc.mpr ⟨hky1, hky_hi⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, rfl, hkne⟩
    calc K.card
      _ ≤ (box.biUnion (fun v => (Finset.range t).filter (fun k => (st k).pos = v ∧ (st k).pos.2 ≠ 0))).card :=
          Finset.card_le_card hKsub
      _ ≤ ∑ v ∈ box, dep t v := Finset.card_biUnion_le
  -- Upper bound on ∑ v ∈ box, dep t v
  have hdep_le : (∑ v ∈ box, (dep t v : ℤ)) ≤ 4 * (R : ℤ) * ((R : ℤ) + 1) := by
    have hprod : ∑ v ∈ box, (dep t v : ℤ) = ∑ y ∈ Y, ∑ x ∈ I, (dep t (x, y) : ℤ) := by
      rw [Finset.sum_product_right]
    rw [hprod]
    have hrow : ∀ y ∈ Y, ∑ x ∈ I, (dep t (x, y) : ℤ) ≤ 4 * (R : ℤ) := by
      intro y hy
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
      have h4 : ∑ x ∈ I, (dep t (x, y) : ℤ) ≤ 4 * rowS t y := by
        unfold rowS
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by unfold fS; omega
      have hSR : rowS t y ≤ (R : ℤ) := by
        obtain ⟨yN, rfl⟩ : ∃ yN : ℕ, y = (yN : ℤ) := ⟨y.toNat, by omega⟩
        -- By induction on yN, rowS t yN ≤ R
        have hall : ∀ m : ℕ, 1 ≤ m → rowS t (m : ℤ) ≤ (rel t : ℤ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base =>
            have h1 := rowS_le_rowN_pred t 1 le_rfl
            rw [if_pos rfl, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl,
                rowN_zero_of_y_le_zero t 0 le_rfl, sub_zero] at h1
            exact h1
          | succ m hm ih =>
            have h1 := rowS_le_rowN_pred t (m + 1) (by omega)
            rw [if_neg (by omega), show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring] at h1
            have h2 := rowN_le_rowS t (m : ℤ)
            linarith
        have := hall yN (by omega)
        rwa [hR] at this
      linarith
    calc ∑ y ∈ Y, ∑ x ∈ I, (dep t (x, y) : ℤ)
      _ ≤ ∑ _y ∈ Y, (4 * (R : ℤ)) := Finset.sum_le_sum hrow
      _ = (Y.card : ℤ) * (4 * (R : ℤ)) := by simp
      _ = 4 * (R : ℤ) * ((R : ℤ) + 1) := by
        have hYc : (Y.card : ℤ) = (R : ℤ) + 1 := by
          simp only [Y, Int.card_Icc]; omega
        rw [hYc]; ring
  have hdep_cast : ((t - (T₀ + 1) : ℕ) : ℤ) ≤ ∑ v ∈ box, (dep t v : ℤ) := by
    exact_mod_cast hdep_count
  have hcontra : ((t - (T₀ + 1) : ℕ) : ℤ) ≤ 4 * (R : ℤ) * ((R : ℤ) + 1) :=
    hdep_cast.trans hdep_le
  have ht_sub : t - (T₀ + 1) = 4 * R * (R + 1) + 1 := by omega
  rw [ht_sub] at hcontra
  push_cast at hcontra
  linarith

-- Part 4: Build an exact balance table for c n (both n = 0 and n ≥ 1)

lemma exists_bal_for_c (n : ℕ) :
    ∃ (H : ℕ) (d : ℤ × ℤ → ℤ), accept n H d ∧ (fun m => (c n m : ℤ)) = X H d := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun _ => 0, ⟨⟨fun _ => by dsimp; omega, fun v hv => (hv rfl).elim⟩, ?_⟩, ?_⟩
    · intro x
      have hz : B 0 (fun _ => 0) (x, 0) = 0 := by
        unfold B; simp only [zero_add, Function.iterate_one, F, A]; decide
      rw [hz]; split_ifs <;> rfl
    · funext m
      have hz : B 0 (fun _ => 0) (m, 1) = 0 := by
        unfold B; simp only [zero_add, Function.iterate_one, F, A]; decide
      have hc0 : c 0 m = 0 := by simp [c]
      simp [X, hz, hc0]
  · let P : ℕ → Prop := fun t => (st t).pos.2 = 0
    have hinf : Set.Infinite {t : ℕ | P t} := infinite_hits
    let T := Nat.nth P (n - 1)
    have hPT : P T := Nat.nth_mem_of_infinite hinf (n - 1)
    have hrelT : rel T = n := by
      unfold rel
      have hcard : ((Finset.range T).filter P).card = Nat.count P T :=
        (Nat.count_eq_card_filter_range P T).symm
      have hcnt : Nat.count P T = n - 1 := Nat.count_nth_of_infinite hinf (n - 1)
      change 1 + ((Finset.range T).filter P).card = n
      rw [hcard, hcnt]
      omega
    have harrT : ∀ m : ℤ, arr0 T m = c n m := by
      intro m
      unfold arr0 c
      refine Finset.card_bij (fun k _ => Nat.count P k + 1) ?_ ?_ ?_
      · intro k hk
        have hklt : k < T + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hkpos : (st k).pos = (m, 0) := (Finset.mem_filter.mp hk).2
        have hPk : P k := congrArg Prod.snd hkpos
        have hcnt_le : Nat.count P k ≤ n - 1 := by
          have := Nat.count_monotone P (by omega : k ≤ T)
          rwa [Nat.count_nth_of_infinite hinf (n - 1)] at this
        have hnth : Nat.nth P (Nat.count P k) = k := Nat.nth_count hPk
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        unfold a
        change (st (Nat.nth P (Nat.count P k + 1 - 1))).pos.1 = m
        rw [Nat.add_sub_cancel, hnth, hkpos]
      · intro k₁ hk₁ k₂ hk₂ heq
        have hPk₁ : P k₁ := congrArg Prod.snd (Finset.mem_filter.mp hk₁).2
        have hPk₂ : P k₂ := congrArg Prod.snd (Finset.mem_filter.mp hk₂).2
        have hc : Nat.count P k₁ = Nat.count P k₂ := by omega
        rw [← Nat.nth_count hPk₁, ← Nat.nth_count hPk₂, hc]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        have hin : i ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        have hai : a i = m := (Finset.mem_filter.mp hi).2
        let k := Nat.nth P (i - 1)
        have hPk : P k := Nat.nth_mem_of_infinite hinf (i - 1)
        have hkT : k ≤ T := (Nat.nth_strictMono hinf).monotone (by omega)
        have hkpos : (st k).pos = (m, 0) := Prod.ext hai hPk
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkpos⟩, ?_⟩
        rw [Nat.count_nth_of_infinite hinf (i - 1)]
        omega
    let H := T + 1
    let d : ℤ × ℤ → ℤ := fun v => (dep T v : ℤ) % 4
    let b : ℤ × ℤ → ℤ := fun v =>
      if v.2 = 0 then (if v.1 = 0 then (n : ℤ) else 0) else (dep T v : ℤ) / 4
    have hd_rng : ∀ v, 0 ≤ d v ∧ d v < 4 := fun v => by dsimp only [d]; omega
    have hd_supp : ∀ v, d v ≠ 0 → -(H : ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H := by
      intro v hv
      have hdep_ne : dep T v ≠ 0 := by intro h; apply hv; simp [d, h]
      have hy1 : 1 ≤ v.2 := by
        by_contra h; push Not at h; exact hdep_ne (dep_zero_of_y_le_zero T v (by omega))
      have hbd : ¬ ((T : ℤ) < |v.1| ∨ (T : ℤ) + 1 < v.2) := fun h =>
        hdep_ne (dep_zero_of_bound T v h)
      push Not at hbd
      rcases le_or_gt 0 v.1 with hx | hx
      · rw [abs_of_nonneg hx] at hbd; omega
      · rw [abs_of_neg hx] at hbd; omega
    have hb_high : ∀ x y : ℤ, (H : ℤ) + 1 ≤ y → b (x, y) = 0 := by
      intro x y hy
      dsimp only [b]
      rw [if_neg (by omega), dep_zero_of_bound T (x, y) (Or.inr (by omega))]
      rfl
    have hbfix : ∀ x y : ℤ, 0 ≤ y → b (x, y) = F d b (x, y) := by
      intro x y hy
      have hbal := (balance_and_arr0 T).1 x (y + 1) (by omega)
      have hneT : (st T).pos ≠ (x, y + 1) := fun h => by
        have := congrArg Prod.snd h; change (st T).pos.2 = 0 at hPT; omega
      rw [if_neg hneT, add_zero, hrelT] at hbal
      have hdecomp : ∀ v : ℤ × ℤ, (dep T v : ℤ) = 4 * ((dep T v : ℤ) / 4) + d v :=
        fun v => by dsimp only [d]; omega
      have hS : fS (dep T (x, y + 1 + 1)) = b (x, y + 1 + 1) + (d (x, y + 1 + 1) + 3) / 4 := by
        rw [hdecomp, fS_decomp]; dsimp only [b]; rw [if_neg (by omega)]
      have hE : fE (dep T (x - 1, y + 1)) = b (x - 1, y + 1) + (d (x - 1, y + 1) + 2) / 4 := by
        rw [hdecomp, fE_decomp]; dsimp only [b]; rw [if_neg (by omega)]
      have hW : fW (dep T (x + 1, y + 1)) = b (x + 1, y + 1) + d (x + 1, y + 1) / 4 := by
        rw [hdecomp, fW_decomp]; dsimp only [b]; rw [if_neg (by omega)]
      have hL : (dep T (x, y + 1) : ℤ) = 4 * b (x, y + 1) + d (x, y + 1) := by
        dsimp only [b]; rw [if_neg (by omega)]; exact hdecomp (x, y + 1)
      have hN : (if (x, y + 1) = ((0 : ℤ), (1 : ℤ)) then (n : ℤ) else 0) +
          fN (dep T (x, y + 1 - 1)) = b (x, y) + (d (x, y) + 1) / 4 := by
        rw [show y + 1 - 1 = y by ring]
        by_cases hy0 : y = 0
        · subst hy0
          have hd0 : dep T (x, 0) = 0 := dep_zero_of_y_le_zero T (x, 0) le_rfl
          dsimp only [b, d]
          rw [if_pos rfl, hd0]
          simp [fN_zero]
        · have hne01 : (x, y + 1) ≠ ((0 : ℤ), (1 : ℤ)) := fun h => by
            have := congrArg Prod.snd h; omega
          rw [if_neg hne01, zero_add, hdecomp, fN_decomp]
          dsimp only [b]
          rw [if_neg hy0]
      unfold F A
      dsimp only
      rw [show y + 1 - 1 = y by ring]
      linarith
    have hB_eq : ∀ x y : ℤ, 0 ≤ y → B H d (x, y) = b (x, y) := fun x y hy =>
      iter_recover hb_high hbfix (H + 1) x y hy (by omega)
    refine ⟨H, d, ⟨⟨hd_rng, hd_supp⟩, fun x => ?_⟩, ?_⟩
    · rw [hB_eq x 0 le_rfl]
      simp [b]
    · funext m
      unfold X
      rw [hB_eq m 1 (by omega)]
      have h1 := (balance_and_arr0 T).2 m
      rw [harrT m] at h1
      dsimp only [b, d]
      rw [if_neg (by decide : (1 : ℤ) ≠ 0), h1]
      unfold fS; omega

lemma bal_of_accept {n H : ℕ} {d : ℤ × ℤ → ℤ} (ha : accept n H d) :
    let u : ℤ × ℤ → ℤ := fun v => if 1 ≤ v.2 then 4 * B H d v + d v else 0
    (∀ v, v.2 ≤ 0 → u v = 0) ∧
    (∀ v, ((2 * H + 2 : ℕ) : ℤ) < |v.1| ∨ ((2 * H + 2 : ℕ) : ℤ) < v.2 → u v = 0) ∧
    (∀ x y : ℤ, 1 ≤ y →
      u (x, y) = (if (x, y) = ((0 : ℤ), (1 : ℤ)) then (n : ℤ) else 0) +
        fS (u (x, y + 1)) + fE (u (x - 1, y)) + fN (u (x, y - 1)) + fW (u (x + 1, y))) ∧
    (∀ m : ℤ, fS (u (m, 1)) = X H d m) := by
  obtain ⟨⟨hdr, hds⟩, hbot⟩ := ha
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u]; rw [if_neg (by omega)]
  · intro v hv
    dsimp only [u]
    by_cases hy1 : 1 ≤ v.2
    · rw [if_pos hy1]
      rcases hv with hx | hy
      · have hB0 : B H d v = 0 := iter_zero_of_wide hds (H + 1) v.1 v.2 (by push_cast at hx ⊢; omega)
        have hd0 : d v = 0 := by
          by_contra h
          have hs := hds v h
          rcases le_or_gt 0 v.1 with h0 | h0
          · rw [abs_of_nonneg h0] at hx; push_cast at hx; omega
          · rw [abs_of_neg h0] at hx; push_cast at hx; omega
        rw [hB0, hd0]; ring
      · have hB0 : B H d v = 0 := iter_zero_of_high hds (H + 1) v.1 v.2 (by push_cast at hy ⊢; omega)
        have hd0 : d v = 0 := by
          by_contra h; have hs := hds v h; push_cast at hy; omega
        rw [hB0, hd0]; ring
    · rw [if_neg hy1]
  · intro x y hy
    have hfix := B_fixed hds x (y - 1) (by omega)
    unfold F A at hfix
    dsimp only at hfix
    rw [show y - 1 + 1 = y by ring] at hfix
    have hu_xy : u (x, y) = 4 * B H d (x, y) + d (x, y) := by dsimp only [u]; rw [if_pos hy]
    have hS : fS (u (x, y + 1)) = B H d (x, y + 1) + (d (x, y + 1) + 3) / 4 := by
      dsimp only [u]; rw [if_pos (by omega), fS_decomp]
    have hE : fE (u (x - 1, y)) = B H d (x - 1, y) + (d (x - 1, y) + 2) / 4 := by
      dsimp only [u]; rw [if_pos hy, fE_decomp]
    have hW : fW (u (x + 1, y)) = B H d (x + 1, y) + d (x + 1, y) / 4 := by
      dsimp only [u]; rw [if_pos hy, fW_decomp]
    have hN : (if (x, y) = ((0 : ℤ), (1 : ℤ)) then (n : ℤ) else 0) + fN (u (x, y - 1)) =
        B H d (x, y - 1) + (d (x, y - 1) + 1) / 4 := by
      by_cases hy1 : y = 1
      · subst hy1
        have hd0 : d (x, 0) = 0 := by by_contra h; have := hds (x, 0) h; omega
        have h01 : ((x, (1 : ℤ)) = ((0 : ℤ), (1 : ℤ))) ↔ x = 0 := by simp
        have hu0 : u (x, 0) = 0 := by dsimp only [u]; rw [if_neg (by omega)]
        rw [show (1 : ℤ) - 1 = 0 by rfl, hu0, fN_zero, add_zero, hbot x, hd0]
        simp only [h01]
        norm_num
      · have hne01 : (x, y) ≠ ((0 : ℤ), (1 : ℤ)) := fun h => hy1 (congrArg Prod.snd h)
        dsimp only [u]
        rw [if_neg hne01, zero_add, if_pos (by omega), fN_decomp]
    linarith
  · intro m
    dsimp only [u, X]
    rw [if_pos le_rfl, fS_decomp]

end A402155H2

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R2.H2 := by
  intro n v
  constructor
  · intro hv
    obtain ⟨H, d, ha, hX⟩ := A402155H2.exists_bal_for_c n
    refine ⟨H, d, ha, ?_⟩
    funext m
    rw [hv m]
    exact congrFun hX m
  · rintro ⟨H₂, d₂, ha₂, rfl⟩
    obtain ⟨H₁, d₁, ha₁, hX₁⟩ := A402155H2.exists_bal_for_c n
    obtain ⟨hlow₁, hfin₁, hbal₁, hex₁⟩ := A402155H2.bal_of_accept ha₁
    obtain ⟨hlow₂, hfin₂, hbal₂, hex₂⟩ := A402155H2.bal_of_accept ha₂
    let u₁ : ℤ × ℤ → ℤ := fun v => if 1 ≤ v.2 then 4 * A402155H2.B H₁ d₁ v + d₁ v else 0
    let u₂ : ℤ × ℤ → ℤ := fun v => if 1 ≤ v.2 then 4 * A402155H2.B H₂ d₂ v + d₂ v else 0
    let M := max (2 * H₁ + 2) (2 * H₂ + 2)
    have heq := A402155H2.exit_eq_of_balance (u₁ := u₁) (u₂ := u₂) (M := M)
      (fun w hw => ⟨hlow₁ w hw, hlow₂ w hw⟩)
      (fun w hw => by
        have hM1 : (2 * H₁ + 2 : ℤ) ≤ M := by exact_mod_cast le_max_left (2 * H₁ + 2) (2 * H₂ + 2)
        have hM2 : (2 * H₂ + 2 : ℤ) ≤ M := by exact_mod_cast le_max_right (2 * H₁ + 2) (2 * H₂ + 2)
        rcases hw with hx | hy
        · exact ⟨hfin₁ w (Or.inl (by push_cast; omega)), hfin₂ w (Or.inl (by push_cast; omega))⟩
        · exact ⟨hfin₁ w (Or.inr (by push_cast; omega)), hfin₂ w (Or.inr (by push_cast; omega))⟩)
      (fun x y hy => by
        have b1 := hbal₁ x y hy
        have b2 := hbal₂ x y hy
        linarith)
    intro m
    have h1 : A402155H2.X H₁ d₁ m = (c n m : ℤ) := (congrFun hX₁ m).symm
    have h2 : A402155H2.fS (u₁ (m, 1)) = A402155H2.X H₁ d₁ m := hex₁ m
    have h3 : A402155H2.fS (u₂ (m, 1)) = A402155H2.X H₂ d₂ m := hex₂ m
    change A402155H2.X H₂ d₂ m = (c n m : ℤ)
    linarith [heq m]
