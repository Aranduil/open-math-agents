import OMAReductions.R_finance_two_unit_fixed_price_trade_R1_H2_R1_H2_R1

/-!
# Two-unit fixed-price trade: the separated case of the finite inequality

What is proved: H1 of the imported split. Sellers `F1 ≥ F2` and buyers `G1 ≥ G2` live on `n` cells
of equal width, every load is at most 2, and for some `s` the first buyer has `G1 = 1` before `s`,
the second has `G2 = 0` from `s` on, and `F2` is constant before `s`. Then the welfare inequality
holds with the ratio `rFam` of the curve family (`rFam` is about 0.72908, defined as an infimum).
Inside the file the buyers are written `H1` and `H2`, and the cells may have any widths
(`TUT.Z.separated`).

Scope. This is a special case. It does not settle the conjecture that `rFam` is the exact guarantee
for two units; the data that are not separated (H2 of the split) stay open here.

Outline. The first seller's area before `s` is bounded (`H`), the second seller is made constant
after `s` (`L3`), and the first seller is described by a concave polygon (`PG`). Clipping the
polygon (`L6`) and scalar inequalities (`L7`, `UP`) reduce the claim to members of the curve family
(`F`) and to a weaker form of the one-unit bound (`U`).

Credit. The model, the curve family and the change of variables behind the polygon are from T. Lin,
Y. Shi, K. Dong, J. Li, S. Yu and H. Zhang, The Exact Welfare Guarantee of Fixed-Price Bilateral
Trade (arXiv 2609.35888v2). The exact one-unit constant 0.738024... is due to them (Theorem A) and
to Jiang, Gao and Cai (arXiv 2609.27878); only a weaker bound is needed and it is proved here. The
plan of the proof is that of JasonZhu314, who gave an informal argument for this same case in public
notes on the problem on 28 December 2026: 3282387 (the separated case), 3282420 (level `N`,
flattening, the reciprocal variables), 3282444 (normalization and clipping), 3282456 (interpolation
to the one-unit problem), 3282483 (the reduction of the separated case to a deterministic second
buyer) and 3282522 (scalar inequality). The parent reductions are by bigdegenenergy (R1) and
JasonZhu314 (R1.H2.R1). No priority is claimed.
-/

open Finset
open OMA.S_finance_two_unit_fixed_price_trade
noncomputable section

namespace TUT

/-! # The finite problem. Cells are `Fin n`, `w` = widths. -/

/-- `A_k = ∑_{j<k} w_j F_j` -/
def cA {n : ℕ} (w F : Fin n → ℝ) (k : Fin n) : ℝ := ∑ j, if j < k then w j * F j else 0
/-- `L_k = 1 + ∑_{j≥k} w_j H_j` -/
def cL {n : ℕ} (w H : Fin n → ℝ) (k : Fin n) : ℝ := 1 + ∑ j, if k ≤ j then w j * H j else 0
/-- the load at cell `k` -/
def load {n : ℕ} (w F1 F2 H1 H2 : Fin n → ℝ) (k : Fin n) : ℝ :=
  (F1 k * cL w H1 k + H1 k * cA w F1 k) + (F2 k * cL w H2 k + H2 k * cA w F2 k)
/-- the functional `K` -/
def KK {n : ℕ} (r : ℝ) (w F1 F2 H1 H2 : Fin n → ℝ) : ℝ :=
  (1 - r) * (2 + (∑ j, w j * (1 - F1 j) + ∑ j, w j * (1 - F2 j))) -
    r * (∑ j, w j * (F1 j * H1 j) + ∑ j, w j * (F2 j * H2 j))
/-- the admissible data -/
def Adm {n : ℕ} (w F1 F2 H1 H2 : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ Monotone F1 ∧ Monotone F2 ∧ Antitone H1 ∧ Antitone H2 ∧
  ∀ j, (0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) ∧ (0 ≤ H2 j ∧ H2 j ≤ H1 j ∧ H1 j ≤ 1)
/-! # The same with functions on `ℕ`, cells `j < n` -/

def nA (w F : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, w j * F j
def nL (n : ℕ) (w H : ℕ → ℝ) (k : ℕ) : ℝ := 1 + ∑ j ∈ Ico k n, w j * H j
def nload (n : ℕ) (w F1 F2 H1 H2 : ℕ → ℝ) (k : ℕ) : ℝ :=
  (F1 k * nL n w H1 k + H1 k * nA w F1 k) + (F2 k * nL n w H2 k + H2 k * nA w F2 k)
/-- `W`, one cell -/
def nW (d : ℝ) (w F1 F2 H1 H2 : ℕ → ℝ) (j : ℕ) : ℝ :=
  w j * (F1 j * H1 j + F2 j * H2 j) - d * (w j * (2 - F1 j - F2 j))
def NAdm (n : ℕ) (w F1 F2 H1 H2 : ℕ → ℝ) : Prop :=
  (∀ i j, i ≤ j → j < n → F1 i ≤ F1 j ∧ F2 i ≤ F2 j ∧ H1 j ≤ H1 i ∧ H2 j ≤ H2 i) ∧
  ∀ j, j < n → 0 ≤ w j ∧ (0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) ∧
    (0 ≤ H2 j ∧ H2 j ≤ H1 j ∧ H1 j ≤ 1)

/-! # Head cells `(w, F1, H2)` as a list; state `x` = left end, `A` = `A_1`, `G` = rest of `∑ w H2` -/

def HOK (C m : ℝ) : ℝ → ℝ → ℝ → List (ℝ × ℝ × ℝ) → Prop
  | _, _, G, [] => G = 0
  | x, A, G, c :: l => 0 ≤ c.1 ∧ m ≤ c.2.1 ∧ 0 ≤ c.2.2 ∧ c.2.2 ≤ 1 ∧
      c.2.1 * (C - x) + A + m * (1 + G) + c.2.2 * (m * x) ≤ 2 ∧
      HOK C m (x + c.1) (A + c.1 * c.2.1) (G - c.1 * c.2.2) l
/-- `s`, `X` and `a` of a head -/
def hS (l : List (ℝ × ℝ × ℝ)) : ℝ := (l.map fun c => c.1).sum
def hX (l : List (ℝ × ℝ × ℝ)) : ℝ := (l.map fun c => c.1 * c.2.1).sum
def ha (l : List (ℝ × ℝ × ℝ)) : ℝ := (l.map fun c => c.1 * c.2.2).sum
/-- `ψ x = x²/(C(C-x))` and `∑ H2_j (ψ(x_{j+1}) - ψ(x_j))` -/
def psi (C x : ℝ) : ℝ := x ^ 2 / (C * (C - x))
def hP (C : ℝ) : ℝ → List (ℝ × ℝ × ℝ) → ℝ
  | _, [] => 0
  | x, c :: l => c.2.2 * (psi C (x + c.1) - psi C x) + hP C (x + c.1) l

/-! # Tail cells of an instance: `q, k, v, n` -/

structure TC where
  q : ℝ
  k : ℝ
  v : ℝ
  n : ℝ

/-- previous `k, v, n`, then the state `V, A` at the left end of the first cell. Zero widths are allowed. -/
def TOK : ℝ → ℝ → ℝ → ℝ → ℝ → List TC → Prop
  | _, _, _, V, _, [] => V = 1
  | kp, vp, np, V, A, c :: l => 0 ≤ c.q ∧ kp ≤ c.k ∧ vp ≤ c.v ∧ c.n ≤ np ∧ c.k ≤ c.v ∧ 1 ≤ c.n ∧
      A + c.k * V ≤ c.n * c.v ∧ TOK c.k c.v c.n (V - c.q) (A + c.k * c.q) l
/-- the sum over the tail -/
def Jt (d : ℝ) : List TC → ℝ
  | [] => 0
  | c :: l => c.q * (c.k / c.v + d * (c.k - c.n * c.v)) + Jt d l
/-- the head part -/
def Hv (d s a m X : ℝ) : ℝ := (1 + d) * X + m * (a + d * s) - 2 * d * (1 + s)

/-! # Curves in normal form: cells `(q, v)`, state `V, ξ` at the left end, `P = 1/V` -/

/-- the next `ξ` -/
def nx (V ξ : ℝ) (c : ℝ × ℝ) : ℝ := ξ + c.2 * (1 / (V - c.1) - 1 / V)
/-- widths `≥ 0`, slopes `v` nondecreasing from `w` on, `V` ends at 1 -/
def Ch : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, V, [] => V = 1
  | w, V, c :: l => 0 ≤ c.1 ∧ w ≤ c.2 ∧ Ch c.2 (V - c.1) l
/-- all intercepts `1/V - ξ/v` are at most `e` -/
def Cap (e : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, _, [] => True
  | V, ξ, c :: l => 1 / V - ξ / c.2 ≤ e ∧ Cap e (V - c.1) (nx V ξ c) l
/-- the payoff `J` -/
def J (d : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → ℝ
  | _, _, [] => 0
  | V, ξ, c :: l => c.1 * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) +
      J d (V - c.1) (nx V ξ c) l
/-- the last `ξ` -/
def Xe : ℝ → ℝ → List (ℝ × ℝ) → ℝ
  | _, ξ, [] => ξ
  | V, ξ, c :: l => Xe (V - c.1) (nx V ξ c) l
/-- `∑ q v` (this is `T`) and `∑ q / v` -/
def Tq (l : List (ℝ × ℝ)) : ℝ := (l.map fun c => c.1 * c.2).sum
def Sq (l : List (ℝ × ℝ)) : ℝ := (l.map fun c => c.1 / c.2).sum
/-- payoff of one cell of slope parameter `w` from `(V, ξ)` to the end -/
def Ln (d V ξ w : ℝ) : ℝ := (V - 1) * ((1 / V - ξ / w) + d * w * ((1 / V - ξ / w) - 1))
/-- `φ(x) = x - 2 d x²/(1-x)`, the loss in clipping -/
def phi (d x : ℝ) : ℝ := x - 2 * d * x ^ 2 / (1 - x)
/-- the polygon as a function on `ℝ`: the least of the lines through its cells, and 1 -/
def Pg : ℝ → ℝ → List (ℝ × ℝ) → ℝ → ℝ
  | _, _, [], _ => 1
  | V, ξ, c :: l, x => min (1 / V + (x - ξ) / c.2) (Pg (V - c.1) (nx V ξ c) l x)

/-! # Scalars -/

/-- `X_0(m)`; a bound for the area of the first seller, with `C = z + s` -/
def X0 (z s a m : ℝ) : ℝ := (2 - m) * s / (z + s) - z * m * a ^ 2 / ((z + s) * (z + s - a))
/-- `Y(m)`, the bound used when `z + X_0(m) + m < 2` -/
def Yb (d z s a m : ℝ) : ℝ := Hv d s a m (X0 z s a m) + (z - 1) * (1 - d * (X0 z s a m + (z - 1)))
/-- `S`, the scalar expression -/
def SS (d z s a m M : ℝ) : ℝ := 2 * d * (1 + s) - (1 + d / z) * X0 z s a m - m * (a + d * s) - M +
  2 * d * (1 + X0 z s a m / z) * M ^ 2 / (1 - M)
/-- `d = 37/100`; `D`, `R`, `w`, used in the scalar inequality -/
def dd : ℝ := 37 / 100
def sD (M : ℝ) : ℝ := dd * M ^ 2 / (1 - M)
def sR (M : ℝ) : ℝ := dd - M / 2 + sD M
def sw (M z : ℝ) : ℝ := 1 + (dd - 2 * sD M) / z
/-- `S(z+s)/2` at `m = 0`, and `S(1+z+l+2a)/2` at `m = m0`, `s = a + l` -/
def E0 (M z s : ℝ) : ℝ := (sR M + dd * s) * (z + s) - sw M z * s
def E1 (M z a l : ℝ) : ℝ := (sR M + dd * (a + l)) * (1 + z + l + 2 * a) -
  sw M z * ((a + l) + a * l / (z + l)) - a - dd * (a + l)
/-- `w(a,t)`, the interpolated value, for the curve `l` starting at `V = z` -/
def ut (z a t : ℝ) : ℝ := a * (1 - t * a) / (z + a)
def wA (d z a t : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  (1 + d) * (ut z a t + t * a) - d * (1 + t) * (1 + a) + J d z (ut z a t / z) l

/-- the constant `d = (1-r)/r` at `r = rFam` -/
def dr : ℝ := (1 - OMA.S_finance_two_unit_fixed_price_trade.rFam) /
  OMA.S_finance_two_unit_fixed_price_trade.rFam

/-! # The one-unit lemma -/

/-- the class of curves, continued by 1 -/
def OU (p b : ℝ) (P : ℝ → ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ 0 ≤ b ∧ P 0 = p ∧ (∀ x, b ≤ x → P x = 1) ∧ Monotone P ∧ LipschitzWith 1 P ∧
  ∃ S : Finset ℝ, ∀ x, x ∉ S → DifferentiableAt ℝ P x
/-- the integrand of `E` -/
def ig (d : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ := x * (deriv P x / P x) ^ 2 + d * ((P x ^ 2)⁻¹ - 1)
def mu : ℝ := 11 / 25
def kap : ℝ := mu * Real.log (mu / dd) - mu + dd
/-- `Φ(y)`, with `w1 = (1-y)/y` -/
def Phi (y : ℝ) : ℝ := -(1 - 2 * ((1 - y) / y)) * Real.log y + 1 - dd - (2 * y - 1) / y -
  dd * (1 / (2 * y - 1) - 1 / y) + dd * (1 - y) + (1 - y) / y / mu * kap +
  ((1 - y) / y + mu * (1 - y)) ^ 2 * Real.log (1 + 1 / (mu * y)) - 3 / 2 * ((1 - y) / y) ^ 2 -
  mu * (1 - y) * ((1 - y) / y)


namespace C

theorem ch_weak {w w' V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : w' ≤ w) : Ch w' V l := by
  cases l with
  | nil => exact h
  | cons c l => exact ⟨h.1, hw.trans h.2.1, h.2.2⟩

theorem one_le {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) : 1 ≤ V := by
  induction l generalizing w V with
  | nil => exact le_of_eq (Eq.symm h)
  | cons c l ih => linarith [h.1, ih h.2.2]

theorem p1_nx_sub (V ξ η : ℝ) (c : ℝ × ℝ) : nx V (ξ - η) c = nx V ξ c - η := by
  unfold nx; ring

theorem p1_inv_le {V q : ℝ} (hq : 0 ≤ q) (hV : 1 ≤ V - q) : 0 ≤ 1 / (V - q) - 1 / V :=
  sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem p1_cell {V q v : ℝ} (ξ : ℝ) (hV : V ≠ 0) (hV' : V - q ≠ 0) (hv : v ≠ 0) :
    q * v * (1 / V - ξ / v) = (V - q) * nx V ξ (q, v) - V * ξ := by
  have h1 : (V - q) * (1 / (V - q)) = 1 := mul_one_div_cancel hV'
  have h2 : V * (1 / V) = 1 := mul_one_div_cancel hV
  have h3 : v * (ξ / v) = ξ := mul_div_cancel₀ ξ hv
  unfold nx
  linear_combination (-v) * h1 + v * h2 - q * h3

/-- slopes `v ≥ 1`: `0 ≤ ∑ q/v ≤ ∑ q = V - 1` -/
theorem Sq_le {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) :
    0 ≤ Sq l ∧ Sq l ≤ V - 1 := by
  induction l generalizing w V with
  | nil =>
    have hV : V = 1 := h
    have h0 : Sq [] = 0 := rfl
    rw [h0, hV]; norm_num
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    have hi := ih h.2.2 hv
    have e : Sq (c :: l) = c.1 / c.2 + Sq l := by
      simp only [Sq, List.map_cons, List.sum_cons]
    have h1 : 0 ≤ c.1 / c.2 := div_nonneg h.1 (by linarith)
    have h2 : c.1 / c.2 ≤ c.1 := div_le_self h.1 hv
    rw [e]
    constructor <;> linarith [hi.1, hi.2]

/-- `J` is affine in `ξ` -/
theorem J_shift {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (d ξ η : ℝ) :
    J d V (ξ - η) l = J d V ξ l + η * (Sq l + d * (V - 1)) := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    have h0 : Sq [] = 0 := rfl
    rw [h0, hV]; simp only [J]; ring
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    have e : Sq (c :: l) = c.1 / c.2 + Sq l := by
      simp only [Sq, List.map_cons, List.sum_cons]
    simp only [J]
    rw [p1_nx_sub, ih h.2.2 hv, e]
    have h3 : c.2 * (1 / c.2) = 1 := mul_one_div_cancel hv.ne'
    linear_combination (c.1 * d * η) * h3

/-- `J` is affine in `d`; the sum of `q v I` telescopes -/
theorem J_split {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (d ξ : ℝ) :
    J d V ξ l = J 0 V ξ l + d * (Xe V ξ l - V * ξ - Tq l) := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    have h0 : Tq [] = 0 := rfl
    rw [h0, hV]; simp only [J, Xe]; ring
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    have hV' := one_le h.2.2
    have hV : 0 < V := by linarith [h.1]
    have e : Tq (c :: l) = c.1 * c.2 + Tq l := by
      simp only [Tq, List.map_cons, List.sum_cons]
    have hc := p1_cell (q := c.1) ξ hV.ne' (by linarith : V - c.1 ≠ 0) hv.ne'
    simp only [J, Xe]
    rw [ih h.2.2 hv, e]
    linear_combination d * hc

theorem J_one {w : ℝ} {l : List (ℝ × ℝ)} (h : Ch w 1 l) (d ξ : ℝ) : J d 1 ξ l = 0 := by
  induction l generalizing w ξ with
  | nil => rfl
  | cons c l ih =>
    have hq : c.1 = 0 := le_antisymm (by linarith [one_le h.2.2]) h.1
    have h2 := h.2.2
    simp only [J]
    rw [hq, sub_zero] at h2 ⊢
    rw [ih h2, zero_mul, add_zero]

theorem J_cap {V e ξ d : ℝ} {l : List (ℝ × ℝ)} (h : Ch 1 V l) (hc : Cap e V ξ l) (he : e ≤ 1)
    (hd : 0 ≤ d) : J d V ξ l ≤ (V - 1) * (e + d * (e - 1)) := by
  induction l generalizing V ξ with
  | nil =>
    have hV : V = 1 := h
    rw [hV]; simp only [J]; linarith
  | cons c l ih =>
    have hi := ih (ch_weak h.2.2 h.2.1) hc.2
    have hv : 1 ≤ c.2 := h.2.1
    have hI := hc.1
    simp only [J]
    generalize 1 / V - ξ / c.2 = I at hI ⊢
    have h1 : d * c.2 * (I - 1) ≤ d * c.2 * (e - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd (by linarith))
    have h2 : 0 ≤ d * ((c.2 - 1) * (1 - e)) :=
      mul_nonneg hd (mul_nonneg (by linarith) (by linarith))
    have h3 : I + d * c.2 * (I - 1) ≤ e + d * (e - 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 h.1
    linarith

theorem J_ones {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (h1 : ∀ c ∈ l, c.2 = 1) (d ξ : ℝ) :
    J d V ξ l = (V - 1) * ((1 / V - ξ) + d * ((1 / V - ξ) - 1)) := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    rw [hV]; simp only [J]; ring
  | cons c l ih =>
    have hv : c.2 = 1 := h1 c List.mem_cons_self
    simp only [J]
    rw [ih h.2.2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))]
    simp only [nx, hv]
    ring

theorem cap_mono {e e' V ξ : ℝ} {l : List (ℝ × ℝ)} (h : Cap e V ξ l) (he : e ≤ e') :
    Cap e' V ξ l := by
  induction l generalizing V ξ with
  | nil => trivial
  | cons c l ih => exact ⟨h.1.trans he, ih h.2⟩

/-- lowering `ξ` by `η` raises every intercept by `η/v ≤ η` -/
theorem cap_shift {w e V ξ η : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w)
    (hc : Cap e V ξ l) (hη : 0 ≤ η) : Cap (e + η) V (ξ - η) l := by
  induction l generalizing w V ξ with
  | nil => trivial
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    have h1 : η / c.2 ≤ η := div_le_self hη hv
    have h2 := hc.1
    refine ⟨?_, ?_⟩
    · rw [sub_div]; linarith
    · rw [p1_nx_sub]; exact ih h.2.2 hv hc.2

theorem cap_xi {w e V ξ ξ' : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w)
    (hc : Cap e V ξ l) (hx : ξ ≤ ξ') : Cap e V ξ' l := by
  induction l generalizing w V ξ ξ' with
  | nil => trivial
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    have h1 : ξ / c.2 ≤ ξ' / c.2 := div_le_div_of_nonneg_right hx hv.le
    have h2 := hc.1
    refine ⟨by linarith, ih h.2.2 hv hc.2 ?_⟩
    unfold nx; linarith

theorem cap_ones {e V ξ : ℝ} {l : List (ℝ × ℝ)} (h1 : ∀ c ∈ l, c.2 = 1) (h : 1 / V - ξ ≤ e) :
    Cap e V ξ l := by
  induction l generalizing V ξ with
  | nil => trivial
  | cons c l ih =>
    have hv : c.2 = 1 := h1 c List.mem_cons_self
    refine ⟨by rw [hv, div_one]; exact h,
      ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) ?_⟩
    simp only [nx, hv]; linarith

theorem cap_first {e V ξ : ℝ} {l : List (ℝ × ℝ)} (h : Ch 1 V l) (hc : Cap e V ξ l) (hV : 1 < V)
    (hξ : 0 ≤ ξ) : 1 / V - ξ ≤ e := by
  cases l with
  | nil => exact absurd (show V = 1 from h) hV.ne'
  | cons c l =>
    have h1 : ξ / c.2 ≤ ξ := div_le_self hξ h.2.1
    linarith [hc.1]

theorem Xe_ge {V : ℝ} {l : List (ℝ × ℝ)} (h : Ch 1 V l) (ξ : ℝ) : ξ + (1 - 1 / V) ≤ Xe V ξ l := by
  induction l generalizing V ξ with
  | nil =>
    have hV : V = 1 := h
    rw [hV]; simp only [Xe]; norm_num
  | cons c l ih =>
    have hi := ih (ch_weak h.2.2 h.2.1) (nx V ξ c)
    have h1 := p1_inv_le h.1 (one_le h.2.2)
    have h2 : 0 ≤ (c.2 - 1) * (1 / (V - c.1) - 1 / V) := mul_nonneg (by linarith [h.2.1]) h1
    simp only [Xe]
    refine le_trans ?_ hi
    unfold nx; linarith

end C

namespace L3

theorem one_le {l : List TC} {kp vp np V A : ℝ} (h : TOK kp vp np V A l) : 1 ≤ V := by
  induction l generalizing kp vp np V A with
  | nil => exact le_of_eq (Eq.symm h)
  | cons c l ih => linarith [h.1, ih h.2.2.2.2.2.2.2]

theorem p2_step {V V' A k q : ℝ} (hV : 0 < V) (hV' : 0 < V') (h : V' = V - q) :
    (A + k * q) / V' = A / V + (A + k * V) * (1 / V' - 1 / V) := by
  have hq : q = V - V' := by linarith
  subst hq
  field_simp
  ring

theorem p2_div_le {A k : ℝ} (hA : 0 ≤ A) : A / max 1 k ≤ A :=
  div_le_self hA (le_max_left _ _)

/-- `V + A / max 1 k ≤ A + k V` when `1 ≤ k` -/
theorem p2_ge {V A k : ℝ} (hV : 0 ≤ V) (hA : 0 ≤ A) (hk : 1 ≤ k) :
    V + A / max 1 k ≤ A + k * V := by
  have := p2_div_le (k := k) hA
  nlinarith

/-- the per-cell payoff before the crossing -/
theorem p2_cell {d q k v n N : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hk : 0 ≤ k) (hv : 1 ≤ v)
    (hn : 1 ≤ n) (hN : N ≤ n) :
    q * (k / v + d * (k - n * v)) ≤ (1 + d) * (k * q) - d * N * q := by
  have h1 : k / v ≤ k := div_le_self hk hv
  have h2 : N ≤ n * v := by nlinarith
  have h3 : d * (k - n * v) ≤ d * (k - N) := mul_le_mul_of_nonneg_left (by linarith) hd
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hq
  linarith

theorem before {d : ℝ} (hd : 0 ≤ d) {l : List TC} {kp vp np V A t : ℝ} (h : TOK kp vp np V A l)
    (hk : 0 ≤ kp) (hv : 1 ≤ vp) (hn : 1 ≤ np) (hA : 0 ≤ A) (htn : t ≤ np) (htA : t ≤ V + A)
    (htk : t ≤ A + kp * V) :
    ∃ (N Vs As kp' vp' np' : ℝ) (l2 : List TC), TOK kp' vp' np' Vs As l2 ∧ 0 ≤ kp' ∧ 1 ≤ vp' ∧
      1 ≤ N ∧ t ≤ N ∧ N ≤ np ∧ N ≤ V + A ∧ N ≤ Vs + As ∧ A ≤ As ∧ 1 ≤ Vs ∧ Vs ≤ V ∧
      As / Vs ≤ A / V + N * (1 / Vs - 1 / V) ∧
      Jt d l ≤ (1 + d) * (As - A) - d * N * (V - Vs) + Jt d l2 ∧
      (∀ c ∈ l2.head?, N ≤ As + c.k * Vs ∧ min c.n (Vs + As / max 1 c.k) ≤ N) := by
  induction l generalizing kp vp np V A t with
  | nil =>
    have hV : V = 1 := h
    refine ⟨max t 1, V, A, kp, vp, np, [], h, hk, hv, le_max_right _ _, le_max_left _ _,
      max_le htn hn, max_le htA (by linarith), max_le htA (by linarith), le_rfl, hV.ge, le_rfl,
      ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro c hc
      simp at hc
  | cons c l ih =>
    have hV := one_le h
    obtain ⟨hq, hkk, hvv, hnn, hkv, hn1, hload, hl⟩ := h
    have hV' := one_le hl
    have hk0 : 0 ≤ c.k := hk.trans hkk
    have hv1 : 1 ≤ c.v := hv.trans hvv
    have htT : t ≤ A + c.k * V := by nlinarith
    have hdiv := p2_div_le (k := c.k) hA
    have hdiv0 : 0 ≤ A / max 1 c.k := div_nonneg hA (le_trans zero_le_one (le_max_left _ _))
    by_cases hTD : min c.n (V + A / max 1 c.k) ≤ A + c.k * V
    · refine ⟨max t (min c.n (V + A / max 1 c.k)), V, A, kp, vp, np, c :: l,
        ⟨hq, hkk, hvv, hnn, hkv, hn1, hload, hl⟩, hk, hv, ?_, le_max_left _ _, ?_, ?_, ?_,
        le_rfl, hV, le_rfl, ?_, ?_, ?_⟩
      · exact le_trans (le_min hn1 (by linarith)) (le_max_right _ _)
      · exact max_le htn ((min_le_left _ _).trans hnn)
      · exact max_le htA ((min_le_right _ _).trans (by linarith))
      · exact max_le htA ((min_le_right _ _).trans (by linarith))
      · linarith
      · linarith
      · intro b hb
        have hb' : c = b := by simpa using hb
        subst hb'
        exact ⟨max_le htT hTD, le_max_right _ _⟩
    · have hTD' := lt_of_not_ge hTD
      have hTn : A + c.k * V < c.n := hTD'.trans_le (min_le_left _ _)
      have hTV : A + c.k * V < V + A / max 1 c.k := hTD'.trans_le (min_le_right _ _)
      have hk1 : c.k < 1 := by
        by_contra hcon
        have := p2_ge (by linarith : (0:ℝ) ≤ V) hA (le_of_not_gt hcon)
        linarith
      have hkq : 0 ≤ c.k * c.q := mul_nonneg hk0 hq
      have hkq' : c.k * c.q ≤ c.q := by nlinarith
      by_cases hr : A + c.k * V ≤ (V - c.q) + (A + c.k * c.q)
      · obtain ⟨N, Vs, As, kp', vp', np', l2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13, h14⟩ := ih hl hk0 hv1 hn1 (by linarith) hTn.le hr (le_of_eq (by ring))
        have hstep := p2_step (A := A) (k := c.k) (by linarith : 0 < V)
          (by linarith : 0 < V - c.q) rfl
        have hinv : 0 ≤ 1 / (V - c.q) - 1 / V :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
        have hmul := mul_le_mul_of_nonneg_right h5 hinv
        have hcell := p2_cell hd hq hk0 hv1 hn1 h6
        refine ⟨N, Vs, As, kp', vp', np', l2, h1, h2, h3, h4, htT.trans h5, h6.trans hnn,
          by linarith, h8, by linarith, h10, by linarith, ?_, ?_, h14⟩
        · linarith
        · simp only [Jt]
          linarith
      · have hr' := lt_of_not_ge hr
        have hk1' : 0 < 1 - c.k := by linarith
        obtain ⟨q1, hq1⟩ : ∃ q1, q1 = (V + A - (A + c.k * V)) / (1 - c.k) := ⟨_, rfl⟩
        have hq1m : q1 * (1 - c.k) = V + A - (A + c.k * V) := by
          rw [hq1]; exact div_mul_cancel₀ _ hk1'.ne'
        have hq10 : 0 ≤ q1 := by
          rw [hq1]; exact div_nonneg (by linarith) hk1'.le
        have hq1q : q1 ≤ c.q := by
          by_contra hcon
          have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) hk1'
          linarith
        have hkq1 : 0 ≤ c.k * q1 := mul_nonneg hk0 hq10
        have hTs : (V - q1) + (A + c.k * q1) = A + c.k * V := by linarith
        have hstep := p2_step (A := A) (k := c.k) (by linarith : 0 < V)
          (by linarith : 0 < V - q1) rfl
        have hcell := p2_cell hd hq10 hk0 hv1 hn1 hTn.le
        have hmx : max 1 c.k = 1 := max_eq_left hk1.le
        refine ⟨A + c.k * V, V - q1, A + c.k * q1, kp, vp, np, ⟨c.q - q1, c.k, c.v, c.n⟩ :: l,
          ⟨by linarith, hkk, hvv, hnn, hkv, hn1, ?_, ?_⟩, hk, hv, by linarith, htT,
          hTn.le.trans hnn, by linarith, hTs.ge, by linarith, by linarith, by linarith,
          hstep.le, ?_, ?_⟩
        · show A + c.k * q1 + c.k * (V - q1) ≤ c.n * c.v
          linarith
        · show TOK c.k c.v c.n (V - q1 - (c.q - q1)) (A + c.k * q1 + c.k * (c.q - q1)) l
          have e1 : V - q1 - (c.q - q1) = V - c.q := by ring
          have e2 : A + c.k * q1 + c.k * (c.q - q1) = A + c.k * c.q := by ring
          rw [e1, e2]
          exact hl
        · simp only [Jt]
          linarith
        · intro b hb
          have hb' : (⟨c.q - q1, c.k, c.v, c.n⟩ : TC) = b := by simpa using hb
          subst hb'
          refine ⟨?_, ?_⟩
          · show A + c.k * V ≤ A + c.k * q1 + c.k * (V - q1)
            linarith
          · show min c.n (V - q1 + (A + c.k * q1) / max 1 c.k) ≤ A + c.k * V
            rw [hmx, div_one]
            exact (min_le_right _ _).trans hTs.le

/-- payoff of a tail of type II is at most that of the single cell with `v = k0`. -/
theorem tailII {d : ℝ} (hd : 0 ≤ d) {l : List TC} {kp vp np V A k0 A0 V0 : ℝ}
    (h : TOK kp vp np V A l) (hk0 : 0 ≤ k0) (hk : ∀ c ∈ l, k0 ≤ c.k) (hv : 1 ≤ vp)
    (hA : A0 + k0 * (V0 - V) ≤ A) :
    Jt d l ≤ (V - 1) * (1 + d * (k0 - A0 - k0 * V0)) := by
  induction l generalizing kp vp np V A with
  | nil =>
    have hV : V = 1 := h
    subst hV
    simp only [Jt]
    linarith
  | cons c l ih =>
    have hV := one_le h
    obtain ⟨hq, hkk, hvv, hnn, hkv, hn1, hload, hl⟩ := h
    have hv1 : 1 ≤ c.v := hv.trans hvv
    have hkc : k0 ≤ c.k := hk c (List.mem_cons_self ..)
    have hq1 := mul_le_mul_of_nonneg_right hkc hq
    have hrec := ih hl (fun b hb => hk b (List.mem_cons_of_mem _ hb)) hv1 (by linarith)
    have h1 : c.k / c.v ≤ 1 := div_le_one_of_le₀ hkv (by linarith)
    have h2 : c.k - c.n * c.v ≤ k0 - A0 - k0 * V0 := by
      have := mul_le_mul_of_nonneg_right hkc (by linarith : 0 ≤ V - 1)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)) hq
    simp only [Jt]
    linarith

theorem p2_mem {l : List TC} {kp vp np V A : ℝ} (h : TOK kp vp np V A l) :
    ∀ c ∈ l, kp ≤ c.k := by
  induction l generalizing kp vp np V A with
  | nil => intro c hc; simp at hc
  | cons b l ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.2.1
    · exact h.2.1.trans (ih h.2.2.2.2.2.2.2 c hc)

/-- the slope of the last cell for type II -/
theorem p2_k0 {V A N K k : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hKk : K ≤ k) (hNA : N ≤ V + A / K)
    (hT : A + k * V ≤ N * k) :
    ∃ k0, K ≤ k0 ∧ k0 ≤ k ∧ A = k0 * (N - V) := by
  have hK0 : 0 < K := by linarith
  have h1 : (N - V) * K ≤ A := (le_div_iff₀ hK0).mp (by linarith)
  have h2 : 0 ≤ N - V := by
    by_contra hcon
    have := mul_neg_of_pos_of_neg (by linarith : 0 < k) (lt_of_not_ge hcon)
    linarith
  rcases h2.eq_or_lt with h0 | h0
  · refine ⟨K, le_rfl, hKk, ?_⟩
    rw [← h0]
    have : k * (N - V) = 0 := by rw [← h0]; ring
    linarith
  · refine ⟨A / (N - V), (le_div_iff₀ h0).mpr (by linarith), (div_le_iff₀ h0).mpr (by linarith),
      (div_mul_cancel₀ _ h0.ne').symm⟩

/-- type II: one cell to the end -/
theorem p2_two {d : ℝ} (hd : 0 ≤ d) {l : List TC} {kp vp np V A N w k0 : ℝ}
    (h : TOK kp vp np V A l) (hv : 1 ≤ vp) (hN : 1 ≤ N) (hk0 : 1 ≤ k0)
    (hk : ∀ c ∈ l, k0 ≤ c.k) (hAk : A = k0 * (N - V)) (hw : w ≤ k0) :
    Ch w V [(V - 1, k0)] ∧ Cap (1 / N) V (A / (N * V)) [(V - 1, k0)] ∧
      Jt d l ≤ N * J d V (A / (N * V)) [(V - 1, k0)] := by
  have hV := one_le h
  have hV0 : V ≠ 0 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hk00 : k0 ≠ 0 := by linarith
  have hI : 1 / V - A / (N * V) / k0 = 1 / N := by
    rw [hAk]; field_simp; ring
  have ht := tailII (A0 := A) (V0 := V) hd h (by linarith) hk hv (by linarith)
  refine ⟨⟨by linarith, hw, ?_⟩, ⟨hI.le, trivial⟩, ?_⟩
  · show V - (V - 1) = 1
    ring
  · simp only [J]
    rw [hI]
    have e : N * ((V - 1) * (1 / N + d * k0 * (1 / N - 1)) + 0) =
        (V - 1) * (1 + d * (k0 - A - k0 * V)) := by
      rw [hAk]; field_simp; ring
    rw [e]
    exact ht

/-- type I: `T ≤ N v` -/
theorem p2_Tv {V A N k v n : ℝ} (hv : 1 ≤ v) (hkv : k ≤ v) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (hload : A + k * V ≤ n * v) (hm : min n (V + A / max 1 k) ≤ N) : A + k * V ≤ N * v := by
  rcases min_le_iff.mp hm with h | h
  · exact hload.trans (mul_le_mul_of_nonneg_right h (by linarith))
  · rcases le_total k 1 with hk | hk
    · rw [max_eq_left hk, div_one] at h
      nlinarith
    · rw [max_eq_right hk] at h
      have hk0 : 0 < k := by linarith
      have h1 : A ≤ (N - V) * k := (div_le_iff₀ hk0).mp (by linarith)
      nlinarith

/-- type I: payoff of one cell -/
theorem p2_one {d q k v n T N : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hk : 0 ≤ k) (hv : 1 ≤ v)
    (hN : 0 < N) (hT : 0 < T) (h1 : T ≤ n * v) (h2 : T ≤ N * v) :
    q * (k / v + d * (k - n * v)) ≤ N * (q * (k / T + d * (T / N) * (k / T - 1))) := by
  have hv0 : 0 < v := by linarith
  have e : N * (q * (k / T + d * (T / N) * (k / T - 1))) = q * (k * N / T + d * (k - T)) := by
    field_simp
  rw [e]
  have h3 : k / v ≤ k * N / T := by
    rw [div_le_div_iff₀ hv0 hT]
    have := mul_le_mul_of_nonneg_left h2 hk
    linarith
  have h4 : d * (k - n * v) ≤ d * (k - T) := mul_le_mul_of_nonneg_left (by linarith) hd
  exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) hq

/-- after the crossing point, before the shift by `ε` -/
theorem after {d : ℝ} (hd : 0 ≤ d) {l : List TC} {kp vp np V A N w : ℝ} (h : TOK kp vp np V A l)
    (hk : 0 ≤ kp) (hv : 1 ≤ vp) (hA : 0 ≤ A) (hN : 1 ≤ N) (hw : 1 ≤ w)
    (hNA : N ≤ V + A / max 1 kp) (hwN : w * N ≤ A + max 1 kp * V)
    (hc : ∀ c ∈ l.head?, w * N ≤ A + c.k * V ∧ min c.n (V + A / max 1 c.k) ≤ N) :
    ∃ l' : List (ℝ × ℝ), Ch w V l' ∧ Cap (1 / N) V (A / (N * V)) l' ∧
      Jt d l ≤ N * J d V (A / (N * V)) l' := by
  induction l generalizing kp vp np V A w with
  | nil =>
    refine ⟨[], h, trivial, ?_⟩
    simp only [Jt, J]
    linarith
  | cons c l ih =>
    have hV := one_le h
    have hall := h
    obtain ⟨hq, hkk, hvv, hnn, hkv, hn1, hload, hl⟩ := h
    have hV' := one_le hl
    have hk0 : 0 ≤ c.k := hk.trans hkk
    have hv1 : 1 ≤ c.v := hv.trans hvv
    obtain ⟨hwT, hm⟩ := hc c rfl
    have hN0 : 0 < N := by linarith
    by_cases hII : 1 < c.k ∧ A + c.k * V ≤ N * c.k
    · obtain ⟨k0, h1, h2, h3⟩ := p2_k0 (le_max_left 1 kp) hA (max_le hII.1.le hkk) hNA hII.2
      have h10 : 1 ≤ k0 := (le_max_left _ _).trans h1
      have hwk : w ≤ k0 := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ V)
        have h4 : w * N ≤ k0 * N := by linarith
        exact le_of_mul_le_mul_right h4 hN0
      have hmem : ∀ b ∈ c :: l, k0 ≤ b.k := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h2
        · exact h2.trans (p2_mem hl b hb)
      exact ⟨_, p2_two hd hall hv hN h10 hmem h3 hwk⟩
    · obtain ⟨T, hTdef⟩ : ∃ T, T = A + c.k * V := ⟨_, rfl⟩
      rw [← hTdef] at hwT hII
      have hNT : N ≤ T := by nlinarith
      have hT0 : 0 < T := by linarith
      have hkT : c.k * N ≤ T := by
        by_cases h1 : 1 < c.k
        · have := lt_of_not_ge (fun h => hII ⟨h1, h⟩)
          linarith
        · have := mul_le_mul_of_nonneg_right (le_of_not_gt h1) hN0.le
          linarith
      have hTv := p2_Tv hv1 hkv hN hV hload hm
      rw [← hTdef] at hTv hload
      have hwT' : w ≤ T / N := (le_div_iff₀ hN0).mpr hwT
      have hV0 : V ≠ 0 := by linarith
      have hV0' : V - c.q ≠ 0 := by linarith
      have hI : 1 / V - A / (N * V) / (T / N) = c.k / T := by
        have hAT : A = T - c.k * V := by linarith
        rw [hAT]; field_simp; ring
      have hnx : nx V (A / (N * V)) (c.q, T / N) = (A + c.k * c.q) / (N * (V - c.q)) := by
        simp only [nx]
        rw [hTdef]; field_simp; ring
      have hkq : 0 ≤ c.k * c.q := mul_nonneg hk0 hq
      have hmx0 : (0:ℝ) < max 1 c.k := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hmxV := mul_le_mul_of_nonneg_right (le_max_right 1 c.k) (by linarith : 0 ≤ V - c.q)
      have hA' : 0 ≤ A + c.k * c.q := by linarith
      obtain ⟨l', g1, g2, g3⟩ := ih (w := T / N) hl hk0 hv1 hA' (hw.trans hwT')
        (by
          rcases le_total c.k 1 with h1 | h1
          · rw [max_eq_left h1, div_one]
            nlinarith
          · rw [max_eq_right h1]
            have hc0 : 0 < c.k := by linarith
            have : N - (V - c.q) ≤ (A + c.k * c.q) / c.k := (le_div_iff₀ hc0).mpr (by linarith)
            linarith)
        (by rw [div_mul_cancel₀ _ hN0.ne']; linarith)
        (by
          intro b hb
          have hb' : b ∈ l := List.mem_of_mem_head? hb
          have hkb := p2_mem hl b hb'
          have hnb : b.n ≤ c.n := by
            cases l with
            | nil => simp at hb'
            | cons b' l =>
              have : b' = b := by simpa using hb
              subst this
              exact hl.2.2.2.1
          refine ⟨?_, ?_⟩
          · rw [div_mul_cancel₀ _ hN0.ne']
            have := mul_le_mul_of_nonneg_right hkb (by linarith : 0 ≤ V - c.q)
            linarith
          · refine (min_le_min hnb ?_).trans hm
            have s1 : (A + c.k * c.q) / max 1 b.k ≤ (A + c.k * c.q) / max 1 c.k :=
              div_le_div_of_nonneg_left hA' hmx0 (max_le_max le_rfl hkb)
            have s2 : (A + c.k * c.q) / max 1 c.k ≤ A / max 1 c.k + c.q := by
              rw [div_le_iff₀ hmx0, add_mul, div_mul_cancel₀ _ hmx0.ne']
              have := mul_le_mul_of_nonneg_left (le_max_right 1 c.k) hq
              linarith
            linarith)
      refine ⟨(c.q, T / N) :: l', ⟨hq, hwT', g1⟩, ⟨?_, ?_⟩, ?_⟩
      · show 1 / V - A / (N * V) / (T / N) ≤ 1 / N
        rw [hI, div_le_div_iff₀ hT0 hN0]
        linarith
      · rw [hnx]; exact g2
      · simp only [Jt, J]
        rw [hnx, hI]
        have h9 := add_le_add (p2_one hd hq hk0 hv1 hN0 hT0 hload hTv) g3
        rw [← mul_add] at h9
        exact h9

/-- the shift by `ε`, scalar part; `x = As/(N Vs)`, `y` = the new `ξ` at `Vs` -/
theorem p2_shift {d z X N V A S : ℝ} (hd : 0 ≤ d) (hz : 1 ≤ z) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (hr : A / V ≤ X / z + N * (1 / V - 1 / z)) (hS : S ≤ V - 1) :
    0 ≤ X / (N * z) + 1 * (1 / V - 1 / z) - A / (N * V) ∧
    (1 + d) * (A - X) - d * N * (z - V) +
      N * ((X / (N * z) + 1 * (1 / V - 1 / z) - A / (N * V)) * (S + d * (V - 1))) ≤
      N * ((z - V) * ((1 / z - X / (N * z) / 1) + d * 1 * ((1 / z - X / (N * z) / 1) - 1))) := by
  have hz0 : z ≠ 0 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have hV0 : V ≠ 0 := by linarith
  have hNp : 0 < N := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = X / z + N * (1 / V - 1 / z) - A / V := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have e1 : X / (N * z) + 1 * (1 / V - 1 / z) - A / (N * V) = y / N := by
    rw [hy]; field_simp
  rw [e1]
  refine ⟨div_nonneg hy0 hNp.le, ?_⟩
  have e2 : N * (y / N * (S + d * (V - 1))) = y * (S + d * (V - 1)) := by
    field_simp
  have e3 : N * ((z - V) * ((1 / z - X / (N * z) / 1) + d * 1 * ((1 / z - X / (N * z) / 1) - 1))) =
      (1 + d) * (A - X) - d * N * (z - V) + y * ((1 + d) * V) := by
    rw [hy]; field_simp; ring
  rw [e2, e3]
  have h1 : S + d * (V - 1) ≤ (1 + d) * V := by linarith
  have := mul_le_mul_of_nonneg_left h1 hy0
  linarith

/-- reduction to a constant second seller after `s`, in normal form -/
theorem normal {d : ℝ} (hd : 0 ≤ d) {l : List TC} {z X n0 : ℝ} (h : TOK 0 1 n0 z X l)
    (hX : 0 ≤ X) (hn : 1 ≤ n0) :
    ∃ (N : ℝ) (l' : List (ℝ × ℝ)), 1 ≤ N ∧ N ≤ n0 ∧ Ch 1 z l' ∧ Cap (1 / N) z (X / (N * z)) l' ∧
      Jt d l ≤ N * J d z (X / (N * z)) l' := by
  have hz := one_le h
  obtain ⟨N, Vs, As, kp', vp', np', l2, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13,
    h14⟩ := before (t := 0) hd h le_rfl le_rfl hn hX (by linarith) (by linarith) (by linarith)
  have hN0 : 0 < N := by linarith
  have hz0 : 0 < z := by linarith
  have h1' : TOK 0 vp' np' Vs As l2 := by
    cases l2 with
    | nil => exact h1
    | cons c l2 => exact ⟨h1.1, h2.trans h1.2.1, h1.2.2⟩
  have hm0 : max (1:ℝ) 0 = 1 := max_eq_left zero_le_one
  obtain ⟨l', g1, g2, g3⟩ := after (w := 1) hd h1' le_rfl h3 (hX.trans h9) h4 le_rfl
    (by rw [hm0, div_one]; exact h8) (by rw [hm0]; linarith)
    (fun c hc => ⟨by rw [one_mul]; exact (h14 c hc).1, (h14 c hc).2⟩)
  have hS := (C.Sq_le g1 le_rfl).2
  obtain ⟨s1, s2⟩ := p2_shift hd hz h4 h10 h12 hS
  have hnx : nx z (X / (N * z)) (z - Vs, 1) = X / (N * z) + 1 * (1 / Vs - 1 / z) := by
    simp only [nx, sub_sub_cancel]
  have hsh := C.J_shift g1 one_pos d (X / (N * z) + 1 * (1 / Vs - 1 / z))
    (X / (N * z) + 1 * (1 / Vs - 1 / z) - As / (N * Vs))
  rw [sub_sub_cancel] at hsh
  rw [hsh, mul_add] at g3
  refine ⟨N, (z - Vs, 1) :: l', h4, h6, ⟨by linarith, le_rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show Ch 1 (z - (z - Vs)) l'
    rw [sub_sub_cancel]; exact g1
  · show 1 / z - X / (N * z) / 1 ≤ 1 / N
    have e : 1 / N - (1 / z - X / (N * z) / 1) = (z + X - N) / (N * z) := by
      field_simp; ring
    have := div_nonneg (by linarith : 0 ≤ z + X - N) (mul_pos hN0 hz0).le
    linarith
  · show Cap (1 / N) (z - (z - Vs)) (nx z (X / (N * z)) (z - Vs, 1)) l'
    rw [sub_sub_cancel, hnx]
    exact C.cap_xi g1 one_pos g2 (by linarith)
  · simp only [J]
    rw [hnx, sub_sub_cancel, mul_add]
    linarith

end L3

namespace L6

theorem p3_inv {V ξ : ℝ} {c : ℝ × ℝ} (hv : c.2 ≠ 0) :
    1 / (V - c.1) - nx V ξ c / c.2 = 1 / V - ξ / c.2 := by
  unfold nx
  rw [add_div, mul_div_cancel_left₀ _ hv]
  ring

theorem p3_diff {d V ξ w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) :
    Ln d V ξ w - Ln d V ξ v =
      -((V - 1) * (ξ / w - ξ / v)) + d * ((V - 1) * (1 - 1 / V) * (v - w)) := by
  have h1 : w * (ξ / w) = ξ := mul_div_cancel₀ ξ hw
  have h2 : v * (ξ / v) = ξ := mul_div_cancel₀ ξ hv
  unfold Ln
  linear_combination (-(V - 1) * d) * h1 + (V - 1) * d * h2

theorem p3_step {d V ξ w : ℝ} {c : ℝ × ℝ} (l : List (ℝ × ℝ)) (hw : w ≠ 0) (hv : c.2 ≠ 0) :
    Ln d V ξ w - J d V ξ (c :: l) =
      -((V - 1) * (ξ / w - ξ / c.2)) + d * ((V - 1) * (1 - 1 / V) * (c.2 - w)) +
        (Ln d (V - c.1) (nx V ξ c) c.2 - J d (V - c.1) (nx V ξ c) l) := by
  have h1 := p3_diff (d := d) (V := V) (ξ := ξ) hw hv
  have h2 : Ln d (V - c.1) (nx V ξ c) c.2 =
      (V - c.1 - 1) * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) := by
    unfold Ln
    rw [p3_inv hv]
  rw [h2]
  have h3 : Ln d V ξ c.2 =
      (V - 1) * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) := rfl
  rw [h3] at h1
  have h4 : J d V ξ (c :: l) =
      c.1 * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) +
      J d (V - c.1) (nx V ξ c) l := rfl
  rw [h4]
  linear_combination h1

theorem p3_inv_le {V q : ℝ} (hq : 0 ≤ q) (h : 1 ≤ V - q) : 1 / V ≤ 1 / (V - q) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem p3_nx_nonneg {V ξ : ℝ} {c : ℝ × ℝ} (hq : 0 ≤ c.1) (h : 1 ≤ V - c.1) (hv : 0 ≤ c.2)
    (hξ : 0 ≤ ξ) : 0 ≤ nx V ξ c :=
  add_nonneg hξ (mul_nonneg hv (sub_nonneg.2 (p3_inv_le hq h)))

theorem p3_one_sub {V : ℝ} (hV : 1 ≤ V) : 0 ≤ 1 - 1 / V := by
  have h : 1 / V ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hV
  linarith

theorem p3_gain {d V w v : ℝ} (hd : 0 ≤ d) (hV : 1 ≤ V) (hwv : w ≤ v) :
    0 ≤ d * ((V - 1) * (1 - 1 / V) * (v - w)) :=
  mul_nonneg hd (mul_nonneg (mul_nonneg (by linarith) (p3_one_sub hV)) (by linarith))

theorem p3_phi_zero (d : ℝ) : phi d 0 = 0 := by
  unfold phi
  norm_num

/-- the increments after the crossing -/
theorem p3_late_step {d V ξ w v : ℝ} (hd : 0 ≤ d) (hV : 1 ≤ V) (hV2 : V < 2) (hw : 1 ≤ w)
    (hwv : w ≤ v) (hI : 1 / 2 ≤ 1 / V - ξ / w) :
    -((ξ / w - ξ / v) * phi d (V - 1)) ≤
      -((V - 1) * (ξ / w - ξ / v)) + d * ((V - 1) * (1 - 1 / V) * (v - w)) := by
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < v := by linarith
  have hV0 : 0 < V := by linarith
  have h2 : 0 < 2 - V := by linarith
  have hr : ξ / w ≤ 1 / V - 1 / 2 := by linarith
  have hr0 : 0 ≤ 1 / V - 1 / 2 := by
    have := one_div_le_one_div_of_le hV0 hV2.le
    linarith
  have e1 : ξ / w - ξ / v = ξ / w * ((v - w) / v) := by
    field_simp
  have hf0 : 0 ≤ (v - w) / v := div_nonneg (by linarith) hv0.le
  have hf : (v - w) / v ≤ v - w := div_le_self (by linarith) (by linarith)
  have hD : ξ / w - ξ / v ≤ (1 / V - 1 / 2) * (v - w) := by
    rw [e1]
    exact (mul_le_mul_of_nonneg_right hr hf0).trans (mul_le_mul_of_nonneg_left hf hr0)
  have hc : 0 ≤ 2 * (V - 1) ^ 2 / (2 - V) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hD hc
  have e2 : 2 * (V - 1) ^ 2 / (2 - V) * ((1 / V - 1 / 2) * (v - w)) =
      (V - 1) * (1 - 1 / V) * (v - w) := by
    have h2' : 2 - V ≠ 0 := h2.ne'
    have hV0' : V ≠ 0 := hV0.ne'
    field_simp
  rw [e2] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have e3 : phi d (V - 1) = (V - 1) - d * (2 * (V - 1) ^ 2 / (2 - V)) := by
    unfold phi
    rw [show 1 - (V - 1) = 2 - V by ring]
    ring
  rw [e3]
  linarith

/-- after the old curve has crossed the cap `e'` -/
theorem late {d e e' w V ξ : ℝ} {l : List (ℝ × ℝ)} (hd : 0 ≤ d) (h : Ch w V l) (hw : 1 ≤ w)
    (hξ : 0 ≤ ξ) (he' : 1 / 2 ≤ e') (hI : e' ≤ 1 / V - ξ / w) (hIe : 1 / V - ξ / w ≤ e)
    (hc : Cap e V ξ l) :
    ∃ M, 0 ≤ M ∧ M ≤ V - 1 ∧ M < 1 ∧ 0 ≤ phi d M ∧
      -(e - (1 / V - ξ / w)) * phi d M ≤ Ln d V ξ w - J d V ξ l := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    refine ⟨0, le_refl _, by linarith, by norm_num, (p3_phi_zero d).ge, ?_⟩
    rw [p3_phi_zero, hV]
    unfold Ln J
    linarith
  | cons c l ih =>
    have hV := C.one_le h
    obtain ⟨hq, hwv, h'⟩ := h
    obtain ⟨hc1, hc2⟩ := hc
    have hV' := C.one_le h'
    have hw0 : 0 < w := by linarith
    have hv0 : 0 < c.2 := by linarith
    have hle : ξ / c.2 ≤ ξ / w := div_le_div_of_nonneg_left hξ hw0 hwv
    have hinv := p3_inv (V := V) (ξ := ξ) (c := c) hv0.ne'
    obtain ⟨M, hM0, hM1, hM2, hp, hM⟩ := ih h' (hw.trans hwv)
      (p3_nx_nonneg hq hV' hv0.le hξ) (by rw [hinv]; linarith) (by rw [hinv]; exact hc1) hc2
    rw [hinv] at hM
    rw [p3_step l hw0.ne' hv0.ne']
    rcases hξ.eq_or_lt with h0 | hpos
    · refine ⟨M, hM0, by linarith, hM2, hp, ?_⟩
      have hg := p3_gain hd hV hwv
      subst h0
      rw [zero_div, zero_div] at *
      linarith
    · have hx : 0 < ξ / w := div_pos hpos hw0
      have hV2 : V < 2 := by
        by_contra hn
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (not_lt.1 hn)
        linarith
      have hs := p3_late_step (ξ := ξ) hd hV hV2 hw hwv (he'.trans hI)
      have hD : 0 ≤ ξ / w - ξ / c.2 := by linarith
      have hE : 0 ≤ e - (1 / V - ξ / c.2) := by linarith
      rcases le_total (phi d (V - 1)) (phi d M) with hle2 | hle2
      · refine ⟨M, hM0, by linarith, hM2, hp, ?_⟩
        have := mul_le_mul_of_nonneg_left hle2 hD
        linarith
      · refine ⟨V - 1, by linarith, le_refl _, by linarith, hp.trans hle2, ?_⟩
        have := mul_le_mul_of_nonneg_left hle2 hE
        linarith

/-- `x²/(1+x)` is increasing -/
theorem p3_mono {V Mb : ℝ} (h0 : 0 ≤ Mb) (h : Mb ≤ V - 1) :
    Mb ^ 2 / (1 + Mb) ≤ (V - 1) * (1 - 1 / V) := by
  have hV : 0 < V := by linarith
  have e1 : (V - 1) * (1 - 1 / V) = (V - 1) ^ 2 / V := by
    field_simp
  rw [e1, div_le_div_iff₀ (by linarith) hV]
  have h1 : 0 ≤ (V - 1 - Mb) * (V - 1 + Mb + (V - 1) * Mb) :=
    mul_nonneg (by linarith)
      (by linarith [mul_nonneg (h0.trans h) h0])
  linarith

/-- where the line from `(V, ξ)` with intercept `e'` lies -/
theorem p3_wb {V ξ e' w v : ℝ} (hw : 0 < w) (hv : 0 < v) (hξ : 0 ≤ ξ) (hI : 1 / V - ξ / w ≤ e')
    (hbad : e' < 1 / V - ξ / v) :
    0 < ξ ∧ 0 < 1 / V - e' ∧ w ≤ ξ / (1 / V - e') ∧ ξ / (1 / V - e') ≤ v ∧
      1 / V - ξ / (ξ / (1 / V - e')) = e' := by
  have hpos : 0 < ξ := by
    rcases hξ.eq_or_lt with h0 | h0
    · subst h0
      rw [zero_div] at hI hbad
      linarith
    · exact h0
  have hk : 0 < 1 / V - e' := by linarith [div_nonneg hξ hv.le]
  refine ⟨hpos, hk, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hk]
    have h1 : 1 / V - e' ≤ ξ / w := by linarith
    rw [le_div_iff₀ hw] at h1
    linarith
  · rw [div_le_iff₀ hk]
    have h1 : ξ / v ≤ 1 / V - e' := by linarith
    rw [div_le_iff₀ hv] at h1
    linarith
  · rw [div_div_cancel₀ hpos.ne']
    ring

/-- before the crossing; `vs` is `v*`. -/
theorem early {d e e' w vs η V ξ : ℝ} {l : List (ℝ × ℝ)} (hd : 0 ≤ d) (h : Ch w V l) (hs : 1 ≤ vs)
    (hw : vs ≤ w) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (he' : 1 / 2 ≤ e') (hee : e' ≤ e)
    (hI : 1 / V - ξ / w ≤ e') (hx : vs * (1 / V - e') + η ≤ ξ) (hc : Cap e V ξ l) :
    -((V - 1) * (e' - (1 / V - ξ / w))) ≤ Ln d V ξ w - J d V ξ l ∨
    ∃ Mb M, 0 ≤ M ∧ M ≤ Mb ∧ Mb ≤ V - 1 ∧ e' * (1 + Mb) < 1 ∧ 0 ≤ phi d M ∧
      -((V - 1) * (e' - (1 / V - ξ / w))) +
        d * (Mb ^ 2 / (1 + Mb)) * (η * (1 + Mb) / (1 - e' * (1 + Mb)) - (w - vs)) -
        (e - e') * phi d M ≤ Ln d V ξ w - J d V ξ l := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    left
    rw [hV]
    unfold Ln J
    linarith
  | cons c l ih =>
    have hV := C.one_le h
    have hch := h
    have hcap := hc
    obtain ⟨hq, hwv, h'⟩ := h
    obtain ⟨hc1, hc2⟩ := hc
    have hV' := C.one_le h'
    have hw0 : 0 < w := by linarith
    have hv0 : 0 < c.2 := by linarith
    have hinv := p3_inv (V := V) (ξ := ξ) (c := c) hv0.ne'
    rcases le_or_gt (1 / V - ξ / c.2) e' with hIv | hIv
    · have hx' : vs * (1 / (V - c.1) - e') + η ≤ nx V ξ c := by
        have h1 := mul_le_mul_of_nonneg_right (hw.trans hwv)
          (sub_nonneg.2 (p3_inv_le hq hV'))
        unfold nx
        linarith
      have hr := ih h' (hw.trans hwv) (p3_nx_nonneg hq hV' hv0.le hξ) (by rw [hinv]; exact hIv)
        hx' hc2
      rw [hinv] at hr
      rw [p3_step l hw0.ne' hv0.ne']
      have hE : 0 ≤ c.1 * (e' - (1 / V - ξ / c.2)) := mul_nonneg hq (by linarith)
      rcases hr with hr | ⟨Mb, M, hM0, hMb, hMb1, heM, hp, hr⟩
      · left
        have hg := p3_gain hd hV hwv
        linarith
      · right
        refine ⟨Mb, M, hM0, hMb, by linarith, heM, hp, ?_⟩
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (p3_mono (V := V) (hM0.trans hMb) (by linarith)) (sub_nonneg.2 hwv)) hd
        linarith
    · right
      obtain ⟨hpos, hk, hb1, hb2, hb3⟩ := p3_wb hw0 hv0 hξ hI hIv
      have hwb : ξ / (1 / V - e') - vs ≥ η / (1 / V - e') := by
        have h1 := div_le_div_of_nonneg_right hx hk.le
        rw [add_div, mul_div_assoc, div_self hk.ne'] at h1
        linarith
      generalize ξ / (1 / V - e') = wb at hb1 hb2 hb3 hwb
      have hwb0 : 0 < wb := by linarith
      obtain ⟨M, hM0, hM1, hM2, hp, hM⟩ := late (e := e) (e' := e') hd
        (show Ch wb V (c :: l) from ⟨hq, hb2, h'⟩) (by linarith) hξ he' hb3.ge
        (hb3.le.trans hee) hcap
      rw [hb3] at hM
      have hV0 : 0 < V := by linarith
      have heV : e' * V < 1 := by
        have h1 : e' < 1 / V := by linarith
        rwa [lt_div_iff₀ hV0] at h1
      refine ⟨V - 1, M, hM0, hM1, le_refl _, by linarith, hp, ?_⟩
      have hdf := p3_diff (d := d) (V := V) (ξ := ξ) hw0.ne' hwb0.ne'
      have e1 : ξ / w - ξ / wb = e' - (1 / V - ξ / w) := by linarith
      rw [e1] at hdf
      have e2 : η * (1 + (V - 1)) / (1 - e' * (1 + (V - 1))) = η / (1 / V - e') := by
        rw [show 1 + (V - 1) = V by ring]
        have h1 : 1 - e' * V ≠ 0 := by linarith
        rw [div_eq_div_iff h1 hk.ne']
        field_simp
      have e3 : (V - 1) ^ 2 / (1 + (V - 1)) = (V - 1) * (1 - 1 / V) := by
        rw [show 1 + (V - 1) = V by ring]
        field_simp
      rw [e2, e3]
      have hm : d * ((V - 1) * (1 - 1 / V)) * (η / (1 / V - e') - (w - vs)) ≤
          d * ((V - 1) * (1 - 1 / V)) * (wb - w) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hd (mul_nonneg (by linarith) (p3_one_sub hV)))
      linarith

/-- the gain at the crossing pays for `M` -/
theorem p3_quot {e' M Mb : ℝ} (he' : 1 / 2 ≤ e') (h0 : 0 ≤ M) (h : M ≤ Mb)
    (h1 : e' * (1 + Mb) < 1) :
    M < 1 ∧ 2 * (M ^ 2 / (1 - M)) ≤ Mb ^ 2 / (1 + Mb) * ((1 + Mb) / (1 - e' * (1 + Mb))) := by
  have hb : 0 < 1 + Mb := by linarith
  have h2 : 1 / 2 * (1 + Mb) ≤ e' * (1 + Mb) := mul_le_mul_of_nonneg_right he' hb.le
  refine ⟨by linarith, ?_⟩
  have e1 : Mb ^ 2 / (1 + Mb) * ((1 + Mb) / (1 - e' * (1 + Mb))) =
      Mb ^ 2 / (1 - e' * (1 + Mb)) := div_mul_div_cancel₀ hb.ne'
  have e2 : 2 * (M ^ 2 / (1 - M)) = M ^ 2 / ((1 - M) / 2) := by
    have : 1 - M ≠ 0 := by linarith
    field_simp
  rw [e1, e2]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h0 h 2) (by linarith) (by linarith)

/-- the clip at the first cell -/
theorem start {d e e' w η V ξ : ℝ} {c : ℝ × ℝ} {l : List (ℝ × ℝ)} (hd : 0 ≤ d)
    (h : Ch w V (c :: l)) (hw : 1 ≤ w) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (he' : 1 / 2 ≤ e') (hee : e' ≤ e)
    (hI : 1 / V - ξ / w ≤ e') (hbad : e' < 1 / V - ξ / c.2) (hc : Cap e V (ξ + η) (c :: l)) :
    ∃ v M, w ≤ v ∧ 1 / V - ξ / v = e' ∧ 0 ≤ M ∧ M ≤ V - 1 ∧ M < 1 ∧
      d * η * (V - 1) + 2 * d * η * M ^ 2 / (1 - M) - (e - e') * phi d M ≤
        Ln d V ξ v - J d V (ξ + η) (c :: l) := by
  have hV := C.one_le h
  obtain ⟨hq, hwv, h'⟩ := h
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < c.2 := by linarith
  obtain ⟨hpos, hk, hb1, hb2, hb3⟩ := p3_wb hw0 hv0 hξ hI hbad
  have hx : ξ / (1 / V - e') * (1 / V - e') = ξ := div_mul_cancel₀ ξ hk.ne'
  generalize ξ / (1 / V - e') = v at hb1 hb2 hb3 hx
  have hvp : 0 < v := by linarith
  have hsum : (ξ + η) / v = ξ / v + η / v := add_div ξ η v
  have hdv : 0 ≤ η / v := div_nonneg hη hvp.le
  have hr := early (e := e) (e' := e') (w := v) (vs := v) (η := η) (ξ := ξ + η) hd
    (show Ch v V (c :: l) from ⟨hq, hb2, h'⟩) (hw.trans hb1) (le_refl _) hη
    (add_nonneg hξ hη) he' hee (by linarith) (by linarith) hc
  have e1 : e' - (1 / V - (ξ + η) / v) = η / v := by linarith
  have e2 : Ln d V ξ v = Ln d V (ξ + η) v + (V - 1) * (η / v) + d * η * (V - 1) := by
    have h1 : v * (η / v) = η := mul_div_cancel₀ η hvp.ne'
    unfold Ln
    rw [hsum]
    linear_combination (V - 1) * d * h1
  rw [e1] at hr
  rcases hr with hr | ⟨Mb, M, hM0, hMb, hMb1, heM, hp, hr⟩
  · refine ⟨v, 0, hb1, hb3, le_refl _, by linarith, by norm_num, ?_⟩
    rw [e2, p3_phi_zero, show 2 * d * η * (0:ℝ) ^ 2 / (1 - 0) = 0 by norm_num]
    linarith
  · obtain ⟨hM1, hquot⟩ := p3_quot he' hM0 hMb heM
    refine ⟨v, M, hb1, hb3, hM0, hMb.trans hMb1, hM1, ?_⟩
    have hm := mul_le_mul_of_nonneg_left hquot (mul_nonneg hd hη)
    have e3 : 2 * d * η * M ^ 2 / (1 - M) = d * η * (2 * (M ^ 2 / (1 - M))) := by ring
    have e4 : d * (Mb ^ 2 / (1 + Mb)) * (η * (1 + Mb) / (1 - e' * (1 + Mb)) - (v - v)) =
        d * η * (Mb ^ 2 / (1 + Mb) * ((1 + Mb) / (1 - e' * (1 + Mb)))) := by ring
    rw [e4] at hr
    rw [e2, e3]
    linarith

/-- the clipping lemma -/
theorem clip {d e e' w η V ξ : ℝ} {l : List (ℝ × ℝ)} (hd : 0 ≤ d) (h : Ch w V l) (hw : 1 ≤ w)
    (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (he' : 1 / 2 ≤ e') (hee : e' ≤ e) (hI : 1 / V - ξ / w ≤ e')
    (hc : Cap e V (ξ + η) l) :
    ∃ (l' : List (ℝ × ℝ)) (M : ℝ), Ch w V l' ∧ Cap e' V ξ l' ∧ 0 ≤ M ∧ M ≤ V - 1 ∧ M < 1 ∧
      d * η * (V - 1) + 2 * d * η * M ^ 2 / (1 - M) - (e - e') * phi d M ≤
        J d V ξ l' - J d V (ξ + η) l := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    refine ⟨[], 0, h, trivial, le_refl _, by linarith, by norm_num, ?_⟩
    rw [p3_phi_zero, show 2 * d * η * (0:ℝ) ^ 2 / (1 - 0) = 0 by norm_num, hV]
    unfold J
    linarith
  | cons c l ih =>
    have hV := C.one_le h
    rcases le_or_gt (1 / V - ξ / c.2) e' with hIv | hIv
    · obtain ⟨hq, hwv, h'⟩ := h
      obtain ⟨hc1, hc2⟩ := hc
      have hV' := C.one_le h'
      have hv0 : 0 < c.2 := by linarith
      have hinv := p3_inv (V := V) (ξ := ξ) (c := c) hv0.ne'
      have hnx : nx V (ξ + η) c = nx V ξ c + η := by
        unfold nx
        ring
      rw [hnx] at hc2
      obtain ⟨l', M, h1, h2, hM0, hM1, hM2, hM⟩ := ih h' (hw.trans hwv)
        (p3_nx_nonneg hq hV' hv0.le hξ) (by rw [hinv]; exact hIv) hc2
      refine ⟨c :: l', M, ⟨hq, hwv, h1⟩, ⟨hIv, h2⟩, hM0, by linarith, hM2, ?_⟩
      have e1 : J d V ξ (c :: l') = c.1 * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) +
        J d (V - c.1) (nx V ξ c) l' := rfl
      have e2 : J d V (ξ + η) (c :: l) =
        c.1 * ((1 / V - (ξ + η) / c.2) + d * c.2 * ((1 / V - (ξ + η) / c.2) - 1)) +
        J d (V - c.1) (nx V (ξ + η) c) l := rfl
      have h3 : c.2 * (η / c.2) = η := mul_div_cancel₀ η hv0.ne'
      have h4 : 0 ≤ c.1 * (η / c.2) := mul_nonneg hq (div_nonneg hη hv0.le)
      have e3 : c.1 * ((1 / V - ξ / c.2) + d * c.2 * ((1 / V - ξ / c.2) - 1)) -
          c.1 * ((1 / V - (ξ + η) / c.2) + d * c.2 * ((1 / V - (ξ + η) / c.2) - 1)) =
          c.1 * (η / c.2) + d * η * c.1 := by
        rw [add_div]
        linear_combination c.1 * d * h3
      rw [e1, e2, hnx]
      linarith
    · obtain ⟨v, M, hv1, hv2, hM0, hM1, hM2, hM⟩ := start hd h hw hη hξ he' hee hI hIv hc
      refine ⟨[(V - 1, v)], M, ⟨sub_nonneg.2 hV, hv1, sub_sub_cancel V 1⟩, ⟨hv2.le, trivial⟩,
        hM0, hM1, hM2, ?_⟩
      have e1 : J d V ξ [(V - 1, v)] = Ln d V ξ v := add_zero _
      rw [e1]
      exact hM

end L6

namespace L7

theorem p4_pos6 {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (h : t + y = 1) {a b c d e f g : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 < g) :
    0 < a * t ^ 6 + b * (y * t ^ 5) + c * (y ^ 2 * t ^ 4) + d * (y ^ 3 * t ^ 3) +
      e * (y ^ 4 * t ^ 2) + f * (y ^ 5 * t) + g * y ^ 6 := by
  rcases ht.lt_or_eq with h1 | h1
  · positivity
  · have : 0 < y := by linarith
    positivity

theorem p4_pos9 {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (h : t + y = 1)
    {a b c d e f g i j k : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 < k) :
    0 < a * t ^ 9 + b * (y * t ^ 8) + c * (y ^ 2 * t ^ 7) + d * (y ^ 3 * t ^ 6) +
      e * (y ^ 4 * t ^ 5) + f * (y ^ 5 * t ^ 4) + g * (y ^ 6 * t ^ 3) + i * (y ^ 7 * t ^ 2) +
      j * (y ^ 8 * t) + k * y ^ 9 := by
  rcases ht.lt_or_eq with h1 | h1
  · positivity
  · have : 0 < y := by linarith
    positivity

theorem cert1 {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) :
    0 < 4 * dd * (1 + M) * sR M - (dd * (1 + M) + sR M - sw M (1 + M)) ^ 2 := by
  have hm : 0 < 1 - M := by linarith
  have hp : 0 < 1 + M := by linarith
  have key := p4_pos6 (t := 1 - 2 * M) (y := 2 * M) (by linarith) (by linarith) (by ring)
    (a := 96448) (b := 613888) (c := 1683680) (d := 2640992) (e := 2509484) (f := 1286808)
    (g := 236700) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hD : 0 < 640000 * (1 - M) ^ 2 * (1 + M) ^ 2 := by positivity
  refine lt_of_lt_of_eq (div_pos key hD) ?_
  unfold sR sw sD dd
  field_simp
  ring

theorem cert2 {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) :
    0 < 8 * dd ^ 2 - (3 * dd - 9 * sw M (1 + M) / (16 * (1 + M))) ^ 2 := by
  have hm : 0 < 1 - M := by linarith
  have hp : 0 < 1 + M := by linarith
  have key := p4_pos6 (t := 1 - 2 * M) (y := 2 * M) (by linarith) (by linarith) (by ring)
    (a := 10035452) (b := 66846812) (c := 176678747) (d := 234755742) (e := 163291923)
    (f := 55617948) (g := 7192476) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hD : 0 < 10240000 * (1 - M) ^ 2 * (1 + M) ^ 4 := by positivity
  refine lt_of_lt_of_eq (div_pos key hD) ?_
  unfold sw sD dd
  field_simp
  ring

theorem cert3 {M u v b : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2)
    (hu : u = dd * (1 + M) + 2 * sR M - 17 / 16 * sw M (1 + M) - 1)
    (hv : v = dd * (1 + M) + sR M - sw M (1 + M))
    (hb : b = 3 * dd - 9 * sw M (1 + M) / (16 * (1 + M))) :
    0 < (8 * dd ^ 2 - b ^ 2) * (sR M * (2 + M)) - dd * (u ^ 2 + 2 * v ^ 2) + b * u * v := by
  have hm : 0 < 1 - M := by linarith
  have hp : 0 < 1 + M := by linarith
  have key := p4_pos9 (t := 1 - 2 * M) (y := 2 * M) (by linarith) (by linarith) (by ring)
    (a := 403487040) (b := 2398138304) (c := 4999353032) (d := 5668217136) (e := 12115456558)
    (f := 31174443922) (g := 42167528754) (i := 28345271166) (j := 8952492816) (k := 1052247672)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD : 0 < 8192000000 * (1 - M) ^ 3 * (1 + M) ^ 4 := by positivity
  refine lt_of_lt_of_eq (div_pos key hD) ?_
  subst hu hv hb
  unfold sR sw sD dd
  field_simp
  ring

theorem p4_R_pos {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) : 0 < sR M := by
  have h := cert1 h0 h1
  have hp : 0 < 4 * dd * (1 + M) := by unfold dd; linarith
  have : 0 < 4 * dd * (1 + M) * sR M := by
    linarith [sq_nonneg (dd * (1 + M) + sR M - sw M (1 + M))]
  exact pos_of_mul_pos_right this hp.le

/-- `2D ≤ d` for `M ≤ 1/2` -/
theorem p4_D_le {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) : 0 ≤ dd - 2 * sD M := by
  have hm : 0 < 1 - M := by linarith
  have e : dd - 2 * sD M = dd * ((1 + M) * (1 - 2 * M)) / (1 - M) := by
    unfold sD; field_simp; ring
  rw [e]
  have : 0 ≤ 1 - 2 * M := by linarith
  unfold dd
  positivity

/-- `2D ≥ d` for `M ≥ 1/2` -/
theorem p4_D_ge {M : ℝ} (h0 : 1 / 2 ≤ M) (h1 : M < 1) : dd - 2 * sD M ≤ 0 := by
  have hm : 0 < 1 - M := by linarith
  have e : 2 * sD M - dd = dd * ((1 + M) * (2 * M - 1)) / (1 - M) := by
    unfold sD; field_simp; ring
  have h2 : 0 ≤ 2 * M - 1 := by linarith
  have h3 : 0 ≤ 1 + M := by linarith
  have : 0 ≤ dd * ((1 + M) * (2 * M - 1)) / (1 - M) := by unfold dd; positivity
  linarith

theorem p4_R_ge {M : ℝ} (h0 : 1 / 2 ≤ M) (h1 : M < 1) : sR (1 / 2) ≤ sR M := by
  have hm : 0 < 1 - M := by linarith
  have e : sR M - sR (1 / 2) = (2 * M - 1) * (87 * M - 13) / (200 * (1 - M)) := by
    unfold sR sD dd; field_simp; ring
  have h2 : 0 ≤ 2 * M - 1 := by linarith
  have h3 : 0 ≤ 87 * M - 13 := by linarith
  have : 0 ≤ (2 * M - 1) * (87 * M - 13) / (200 * (1 - M)) := by positivity
  linarith

theorem p4_quad {d b u v K a l : ℝ} (hd : 0 < d) (hP : 0 < 8 * d ^ 2 - b ^ 2)
    (hc : 0 < (8 * d ^ 2 - b ^ 2) * K - d * (u ^ 2 + 2 * v ^ 2) + b * u * v) :
    0 < K + u * a + v * l + 2 * d * a ^ 2 + d * l ^ 2 + b * a * l := by
  have h8 : 0 < 8 * d * (8 * d ^ 2 - b ^ 2) := by positivity
  have h1 : 0 ≤ (8 * d ^ 2 - b ^ 2) * (4 * d * a + u + b * l) ^ 2 := by positivity
  have h2 : 0 ≤ ((8 * d ^ 2 - b ^ 2) * l + 4 * d * v - u * b) ^ 2 := sq_nonneg _
  have h3 : 0 < 8 * d * ((8 * d ^ 2 - b ^ 2) * K - d * (u ^ 2 + 2 * v ^ 2) + b * u * v) := by
    positivity
  have : 0 < 8 * d * (8 * d ^ 2 - b ^ 2) *
      (K + u * a + v * l + 2 * d * a ^ 2 + d * l ^ 2 + b * a * l) := by
    linarith [show 8 * d * (8 * d ^ 2 - b ^ 2) *
      (K + u * a + v * l + 2 * d * a ^ 2 + d * l ^ 2 + b * a * l) =
      (8 * d ^ 2 - b ^ 2) * (4 * d * a + u + b * l) ^ 2 +
      ((8 * d ^ 2 - b ^ 2) * l + 4 * d * v - u * b) ^ 2 +
      8 * d * ((8 * d ^ 2 - b ^ 2) * K - d * (u ^ 2 + 2 * v ^ 2) + b * u * v) by ring]
  exact pos_of_mul_pos_right this h8.le

theorem E0_base {M s : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) (hs : 0 ≤ s) : 0 ≤ E0 M (1 + M) s := by
  have h := cert1 h0 h1
  have hd : (0 : ℝ) < 4 * dd := by unfold dd; norm_num
  have e : 4 * dd * E0 M (1 + M) s =
      (2 * dd * s + (dd * (1 + M) + sR M - sw M (1 + M))) ^ 2 +
      (4 * dd * (1 + M) * sR M - (dd * (1 + M) + sR M - sw M (1 + M)) ^ 2) := by
    unfold E0; ring
  have : 0 < 4 * dd * E0 M (1 + M) s := by
    rw [e]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) h
  exact (pos_of_mul_pos_right this hd.le).le

theorem p4_frac {z l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) : l / (z + l) ≤ (1 + 9 * l / z) / 16 := by
  have h : 0 < z + l := by linarith
  have e : (1 + 9 * l / z) / 16 - l / (z + l) = (z - 3 * l) ^ 2 / (16 * z * (z + l)) := by
    field_simp; ring
  have : 0 ≤ (z - 3 * l) ^ 2 / (16 * z * (z + l)) := by positivity
  linarith

theorem E1_base {M a l : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1 / 2) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    0 ≤ E1 M (1 + M) a l := by
  have hz : 0 < 1 + M := by linarith
  have hW : 0 ≤ sw M (1 + M) := by
    have := div_nonneg (p4_D_le h0 h1) hz.le
    unfold sw; linarith
  have hq := p4_quad (a := a) (l := l) (d := dd) (by unfold dd; norm_num) (cert2 h0 h1)
    (cert3 h0 h1 rfl rfl rfl)
  have hf := mul_le_mul_of_nonneg_left (p4_frac hz hl) (mul_nonneg hW ha)
  have e : E1 M (1 + M) a l - (sR M * (2 + M) +
      (dd * (1 + M) + 2 * sR M - 17 / 16 * sw M (1 + M) - 1) * a +
      (dd * (1 + M) + sR M - sw M (1 + M)) * l + 2 * dd * a ^ 2 + dd * l ^ 2 +
      (3 * dd - 9 * sw M (1 + M) / (16 * (1 + M))) * a * l) =
      sw M (1 + M) * a * ((1 + 9 * l / (1 + M)) / 16) - sw M (1 + M) * a * (l / (1 + M + l)) := by
    unfold E1; rw [mul_div_mul_comm]; ring
  linarith

/-- raising `R`, lowering `W`, raising `z` -/
theorem p4_E0up {M M' z z' s : ℝ} (hR : 0 ≤ sR M) (hR' : sR M ≤ sR M') (hz : 0 < z) (hz' : z ≤ z')
    (hW : sw M' z' ≤ sw M z) (hs : 0 ≤ s) : E0 M z s ≤ E0 M' z' s := by
  have hd : (0 : ℝ) ≤ dd * s := by unfold dd; positivity
  have h1 : (sR M + dd * s) * (z + s) ≤ (sR M' + dd * s) * (z' + s) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hW hs
  unfold E0
  linarith

theorem p4_E1up {M M' z z' a l : ℝ} (hR : 0 ≤ sR M) (hR' : sR M ≤ sR M') (hz : 0 < z)
    (hz' : z ≤ z') (hW0 : 0 ≤ sw M z) (hW : sw M' z' ≤ sw M z) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    E1 M z a l ≤ E1 M' z' a l := by
  have hd : (0 : ℝ) ≤ dd * (a + l) := by unfold dd; positivity
  have hz2 : 0 < z' := by linarith
  have h1 : (sR M + dd * (a + l)) * (1 + z + l + 2 * a) ≤
      (sR M' + dd * (a + l)) * (1 + z' + l + 2 * a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hT : a * l / (z' + l) ≤ a * l / (z + l) :=
    div_le_div_of_nonneg_left (mul_nonneg ha hl) (by linarith) (by linarith)
  have hT0 : 0 ≤ (a + l) + a * l / (z' + l) := by positivity
  have h2 := mul_le_mul_of_nonneg_right hW hT0
  have h3 : sw M z * ((a + l) + a * l / (z' + l)) ≤ sw M z * ((a + l) + a * l / (z + l)) :=
    mul_le_mul_of_nonneg_left (by linarith) hW0
  unfold E1
  linarith

/-- the starting point of the two cases `M ≤ 1/2`, `M ≥ 1/2` -/
theorem p4_start {M z : ℝ} (h0 : 0 ≤ M) (h1 : M < 1) (hz : 1 + M ≤ z) :
    ∃ N, 0 ≤ N ∧ N ≤ 1 / 2 ∧ 1 + N ≤ z ∧ sR N ≤ sR M ∧ sw M z ≤ sw N (1 + N) := by
  have hz0 : 0 < z := by linarith
  rcases le_total M (1 / 2) with h | h
  · refine ⟨M, h0, h, hz, le_rfl, ?_⟩
    have := div_le_div_of_nonneg_left (p4_D_le h0 h) (by linarith) hz
    unfold sw
    linarith
  · refine ⟨1 / 2, by norm_num, le_rfl, by linarith, p4_R_ge h h1, ?_⟩
    have h2 := div_nonpos_of_nonpos_of_nonneg (p4_D_ge h h1) hz0.le
    have h3 : sw (1 / 2) (1 + 1 / 2) = 1 := by unfold sw sD dd; norm_num
    rw [h3]
    unfold sw
    linarith

theorem E0_nonneg {M z s : ℝ} (h0 : 0 ≤ M) (h1 : M < 1) (hz : 1 + M ≤ z) (hs : 0 ≤ s) :
    0 ≤ E0 M z s := by
  obtain ⟨N, n0, n1, nz, nR, nW⟩ := p4_start h0 h1 hz
  exact (E0_base n0 n1 hs).trans (p4_E0up (p4_R_pos n0 n1).le nR (by linarith) nz nW hs)

theorem E1_nonneg {M z a l : ℝ} (h0 : 0 ≤ M) (h1 : M < 1) (hz : 1 + M ≤ z) (ha : 0 ≤ a)
    (hl : 0 ≤ l) : 0 ≤ E1 M z a l := by
  obtain ⟨N, n0, n1, nz, nR, nW⟩ := p4_start h0 h1 hz
  have hW : 0 ≤ sw N (1 + N) := by
    have := div_nonneg (p4_D_le n0 n1) (show 0 ≤ 1 + N by linarith)
    unfold sw; linarith
  exact (E1_base n0 n1 ha hl).trans
    (p4_E1up (p4_R_pos n0 n1).le nR (by linarith) nz hW nW ha hl)

theorem ends {M z a l : ℝ} (h1 : M < 1) (hz : 1 ≤ z) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    SS dd z (a + l) a 0 M * ((z + (a + l)) / 2) = E0 M z (a + l) ∧
    SS dd z (a + l) a (2 / (1 + a + (z + (a + l)))) M * ((1 + z + l + 2 * a) / 2) = E1 M z a l := by
  have hm : 1 - M ≠ 0 := by linarith
  have hz0 : z ≠ 0 := by linarith
  have hC : z + (a + l) ≠ 0 := by linarith
  have hy : z + l ≠ 0 := by linarith
  have hQ : 1 + z + l + 2 * a ≠ 0 := by linarith
  have e1 : z + (a + l) - a = z + l := by ring
  have e2 : 1 + a + (z + (a + l)) = 1 + z + l + 2 * a := by ring
  constructor
  · unfold SS X0 E0 sR sw sD
    rw [e1]
    field_simp
    ring
  · unfold SS X0 E1 sR sw sD
    rw [e1, e2]
    field_simp
    ring

theorem p4_X0 {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm : 0 ≤ m)
    (hm0 : m * (1 + a + (z + s)) ≤ 2) :
    m ≤ 1 ∧ 0 ≤ X0 z s a m ∧ X0 z s a m ≤ z * ((2 - m) * s) := by
  have hs : 0 ≤ s := ha.trans has
  have hC : 0 < z + s := by linarith
  have hy : 0 < z + s - a := by linarith
  have h1 : m * (2 + 2 * a) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hm).trans hm0
  have hma : 0 ≤ m * a := mul_nonneg hm ha
  have hm1 : m ≤ 1 := by linarith
  have hma1 : m * a ≤ 1 := by linarith
  have hs2 : s ≤ (2 - m) * s := by
    linarith [mul_nonneg (show 0 ≤ 1 - m by linarith) hs]
  have h2 : m * a ^ 2 ≤ (2 - m) * s := by
    have := mul_le_mul_of_nonneg_right hma1 ha
    linarith [show m * a ^ 2 = m * a * a by ring]
  have e : X0 z s a m = ((2 - m) * s * (z + s - a) - z * (m * a ^ 2)) / ((z + s) * (z + s - a)) := by
    unfold X0; field_simp
  refine ⟨hm1, ?_, ?_⟩
  · rw [e]
    refine div_nonneg ?_ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ z by linarith)
    have h4 := mul_le_mul_of_nonneg_left (show z ≤ z + s - a by linarith)
      (show 0 ≤ (2 - m) * s by linarith)
    linarith
  · have h5 : 0 ≤ z * m * a ^ 2 / ((z + s) * (z + s - a)) := by positivity
    have h6 : (2 - m) * s / (z + s) ≤ (2 - m) * s := div_le_self (by linarith) (by linarith)
    have h7 := mul_nonneg (show 0 ≤ z - 1 by linarith) (show 0 ≤ (2 - m) * s by linarith)
    unfold X0
    linarith

theorem mono_d {d M z s a m : ℝ} (hd : dd ≤ d) (h0 : 0 ≤ M) (h1 : M < 1) (hz : 1 ≤ z) (ha : 0 ≤ a)
    (has : a ≤ s) (hm : 0 ≤ m) (hm0 : m * (1 + a + (z + s)) ≤ 2) :
    SS dd z s a m M ≤ SS d z s a m M := by
  obtain ⟨hm1, hX0, hX1⟩ := p4_X0 hz ha has hm hm0
  have hz0 : 0 < z := by linarith
  have h2 : X0 z s a m / z ≤ (2 - m) * s := by
    rw [div_le_iff₀ hz0]; linarith
  have h3 : 0 ≤ X0 z s a m / z := div_nonneg hX0 hz0.le
  have hM : 0 < 1 - M := by linarith
  have h4 : 0 ≤ 2 * (1 + X0 z s a m / z) * M ^ 2 / (1 - M) := by positivity
  have h5 : 0 ≤ (d - dd) * (2 * (1 + s) - X0 z s a m / z - m * s +
      2 * (1 + X0 z s a m / z) * M ^ 2 / (1 - M)) :=
    mul_nonneg (by linarith) (by linarith)
  have e : SS d z s a m M - SS dd z s a m M = (d - dd) * (2 * (1 + s) - X0 z s a m / z - m * s +
      2 * (1 + X0 z s a m / z) * M ^ 2 / (1 - M)) := by
    unfold SS; ring
  linarith

/-- `SS` is affine in `m` -/
theorem p4_aff (d z s a m n M : ℝ) :
    n * (SS d z s a m M - SS d z s a 0 M) = m * (SS d z s a n M - SS d z s a 0 M) := by
  unfold SS X0; ring

theorem scalar {d M z s a m : ℝ} (hd : dd ≤ d) (h0 : 0 ≤ M) (h1 : M < 1) (hz : 1 + M ≤ z)
    (ha : 0 ≤ a) (has : a ≤ s) (hm : 0 ≤ m) (hm0 : m * (1 + a + (z + s)) ≤ 2) :
    0 ≤ SS d z s a m M := by
  refine le_trans ?_ (mono_d hd h0 h1 (by linarith) ha has hm hm0)
  obtain ⟨l, rfl⟩ : ∃ l, s = a + l := ⟨s - a, by ring⟩
  have hl : 0 ≤ l := by linarith
  obtain ⟨e0, e1⟩ := ends (M := M) (z := z) h1 (by linarith) ha hl
  have hQ : 0 < 1 + a + (z + (a + l)) := by linarith
  have p0 : 0 ≤ SS dd z (a + l) a 0 M := by
    refine nonneg_of_mul_nonneg_left (b := (z + (a + l)) / 2) ?_ (by linarith)
    rw [e0]; exact E0_nonneg h0 h1 hz (by linarith)
  have p1 : 0 ≤ SS dd z (a + l) a (2 / (1 + a + (z + (a + l)))) M := by
    refine nonneg_of_mul_nonneg_left (b := (1 + z + l + 2 * a) / 2) ?_ (by linarith)
    rw [e1]; exact E1_nonneg h0 h1 hz ha hl
  have hn : 0 < 2 / (1 + a + (z + (a + l))) := by positivity
  have hmn : m ≤ 2 / (1 + a + (z + (a + l))) := by rw [le_div_iff₀ hQ]; exact hm0
  have key := p4_aff dd z (a + l) a m (2 / (1 + a + (z + (a + l)))) M
  have q1 := mul_nonneg hm p1
  have q2 := mul_nonneg (sub_nonneg.2 hmn) p0
  refine nonneg_of_mul_nonneg_right (a := 2 / (1 + a + (z + (a + l)))) ?_ hn
  linarith

end L7

namespace PG

/-- the end of the first cell lies on the first line -/
theorem p5_line {V ξ : ℝ} {c : ℝ × ℝ} (hv : 0 < c.2) (x : ℝ) :
    1 / (V - c.1) + (x - nx V ξ c) / c.2 = 1 / V + (x - ξ) / c.2 := by
  have h : c.2 ≠ 0 := hv.ne'
  unfold nx
  generalize 1 / (V - c.1) = a
  generalize 1 / V = b
  field_simp
  ring

theorem p5_nx_ge {w V ξ : ℝ} {c : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Ch w V (c :: l)) (hw : 0 < w) :
    ξ ≤ nx V ξ c := by
  have h1 := C.one_le h.2.2
  have h2 : 1 / V ≤ 1 / (V - c.1) := one_div_le_one_div_of_le (by linarith) (by linarith [h.1])
  have h3 : 0 ≤ c.2 * (1 / (V - c.1) - 1 / V) :=
    mul_nonneg (hw.le.trans h.2.1) (by linarith)
  unfold nx
  linarith

theorem p5_low {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) {ξ x : ℝ} (hx : x ≤ ξ) :
    1 / V + (x - ξ) / w ≤ Pg V ξ l x := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    have h1 : (x - ξ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    simp only [Pg, hV]
    linarith
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    have h1 : (x - ξ) / w ≤ (x - ξ) / c.2 := by
      rw [div_le_div_iff₀ hw hv]
      nlinarith [h.2.1]
    have h2 := ih h.2.2 hv (hx.trans (p5_nx_ge h hw))
    rw [p5_line hv] at h2
    simp only [Pg]
    exact le_min (by linarith) (by linarith)

theorem p5_up {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) {ξ x : ℝ} (hx : ξ ≤ x) :
    Pg V ξ l x ≤ 1 / V + (x - ξ) / w := by
  cases l with
  | nil =>
    have hV : V = 1 := h
    have h1 : 0 ≤ (x - ξ) / w := div_nonneg (by linarith) hw.le
    simp only [Pg, hV]
    linarith
  | cons c l =>
    have h1 : (x - ξ) / c.2 ≤ (x - ξ) / w :=
      div_le_div_of_nonneg_left (by linarith) hw h.2.1
    simp only [Pg]
    exact (min_le_left _ _).trans (by linarith)

/-- left of the end of the first cell `Pg` is the first line, right of it the rest. -/
theorem cons_eq {w V ξ : ℝ} {c : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Ch w V (c :: l)) (hw : 0 < w) :
    ξ ≤ nx V ξ c ∧ (∀ x, x ≤ nx V ξ c → Pg V ξ (c :: l) x = 1 / V + (x - ξ) / c.2) ∧
      ∀ x, nx V ξ c ≤ x → Pg V ξ (c :: l) x = Pg (V - c.1) (nx V ξ c) l x := by
  have hv : 0 < c.2 := hw.trans_le h.2.1
  refine ⟨p5_nx_ge h hw, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := p5_low h.2.2 hv hx
    rw [p5_line hv] at h1
    simp only [Pg]
    exact min_eq_left h1
  · have h1 := p5_up h.2.2 hv hx
    rw [p5_line hv] at h1
    simp only [Pg]
    exact min_eq_right h1

theorem p5_Xe_ge {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (ξ : ℝ) :
    ξ ≤ Xe V ξ l := by
  induction l generalizing w V ξ with
  | nil => exact le_refl ξ
  | cons c l ih => exact (p5_nx_ge h hw).trans (ih h.2.2 (hw.trans_le h.2.1) _)

theorem p5_at {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (ξ : ℝ) :
    Pg V ξ l ξ = 1 / V := by
  have h1 := p5_low h hw (le_refl ξ)
  have h2 := p5_up h hw (le_refl ξ)
  rw [sub_self, zero_div, add_zero] at h1 h2
  exact le_antisymm h2 h1

theorem p5_concave {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (ξ : ℝ) :
    ConcaveOn ℝ Set.univ (Pg V ξ l) := by
  induction l generalizing w V ξ with
  | nil => exact concaveOn_const 1 convex_univ
  | cons c l ih =>
    refine ConcaveOn.inf (f := fun x => 1 / V + (x - ξ) / c.2) ⟨convex_univ, ?_⟩ (ih h.2.2 _)
    intro x _ y _ a b _ _ hab
    refine le_of_eq ?_
    have hb : b = 1 - a := by linarith
    simp only [smul_eq_mul, hb]
    ring

theorem p5_mono {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (ξ : ℝ) :
    Monotone (Pg V ξ l) := by
  induction l generalizing w V ξ with
  | nil => exact monotone_const
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    intro x y hxy
    have h1 : (x - ξ) / c.2 ≤ (y - ξ) / c.2 := div_le_div_of_nonneg_right (by linarith) hv.le
    simp only [Pg]
    exact min_le_min (by linarith) (ih h.2.2 hv _ hxy)

theorem p5_lip {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) (ξ : ℝ) :
    LipschitzWith 1 (Pg V ξ l) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  induction l generalizing w V ξ with
  | nil =>
    simp only [Pg]
    linarith [dist_nonneg (x := x) (y := y)]
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    have h1 := ih h.2.2 hv (nx V ξ c)
    have h2 : (x - ξ) / c.2 - (y - ξ) / c.2 ≤ dist x y := by
      rw [← sub_div, Real.dist_eq, div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self (x - y), abs_nonneg (x - y)]
    simp only [Pg]
    rw [← min_add_add_right]
    exact min_le_min (by linarith) h1

theorem p5_le_one (V ξ : ℝ) (l : List (ℝ × ℝ)) (x : ℝ) : Pg V ξ l x ≤ 1 := by
  induction l generalizing V ξ with
  | nil => exact le_refl _
  | cons c l ih => exact (min_le_right _ _).trans (ih _ _)

theorem p5_right {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (ξ : ℝ) {x : ℝ}
    (hx : Xe V ξ l ≤ x) : Pg V ξ l x = 1 := by
  induction l generalizing w V ξ with
  | nil => rfl
  | cons c l ih =>
    have hv : 0 < c.2 := hw.trans_le h.2.1
    rw [(cons_eq h hw).2.2 x ((p5_Xe_ge h.2.2 hv _).trans hx)]
    exact ih h.2.2 hv _ hx

theorem p5_ev_left {w V ξ : ℝ} {c : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Ch w V (c :: l)) (hw : 0 < w)
    {x : ℝ} (hx : x < nx V ξ c) :
    Pg V ξ (c :: l) =ᶠ[nhds x] fun x => 1 / V + (x - ξ) / c.2 := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (cons_eq h hw).2.1 y (le_of_lt hy)

theorem p5_ev_right {w V ξ : ℝ} {c : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Ch w V (c :: l)) (hw : 0 < w)
    {x : ℝ} (hx : nx V ξ c < x) :
    Pg V ξ (c :: l) =ᶠ[nhds x] Pg (V - c.1) (nx V ξ c) l := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (cons_eq h hw).2.2 y (le_of_lt hy)

theorem p5_line_deriv (V ξ v x : ℝ) :
    HasDerivAt (fun x => 1 / V + (x - ξ) / v) (1 / v) x :=
  (((hasDerivAt_id' x).sub_const ξ).div_const v).const_add (1 / V)

theorem p5_diff {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (ξ : ℝ) :
    ∃ S : Finset ℝ, ∀ x, x ∉ S → DifferentiableAt ℝ (Pg V ξ l) x := by
  induction l generalizing w V ξ with
  | nil => exact ⟨∅, fun x _ => differentiableAt_const 1⟩
  | cons c l ih =>
    obtain ⟨S, hS⟩ := ih h.2.2 (hw.trans_le h.2.1) (nx V ξ c)
    refine ⟨insert (nx V ξ c) S, fun x hx => ?_⟩
    rw [Finset.mem_insert, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · exact (p5_ev_left h hw hlt).differentiableAt_iff.mpr
        (p5_line_deriv V ξ c.2 x).differentiableAt
    · exact (p5_ev_right h hw hgt).differentiableAt_iff.mpr (hS x hx.2)

theorem basic {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) (ξ : ℝ) :
    Pg V ξ l ξ = 1 / V ∧ ConcaveOn ℝ Set.univ (Pg V ξ l) ∧ Monotone (Pg V ξ l) ∧
      LipschitzWith 1 (Pg V ξ l) ∧ (∀ x, Pg V ξ l x ≤ 1) ∧ (∀ x, Xe V ξ l ≤ x → Pg V ξ l x = 1) ∧
      ∃ S : Finset ℝ, ∀ x, x ∉ S → DifferentiableAt ℝ (Pg V ξ l) x := by
  have hw0 : 0 < w := by linarith
  exact ⟨p5_at h hw0 ξ, p5_concave h ξ, p5_mono h hw0 ξ, p5_lip h hw ξ, p5_le_one V ξ l,
    fun x hx => p5_right h hw0 ξ hx, p5_diff h hw0 ξ⟩

/-- the cap gives the bound `h x + e` -/
theorem cap_line {w e V ξ x : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) (hl : l ≠ [])
    (hc : Cap e V ξ l) (hx0 : 0 < Xe V ξ l) (hx : x ≤ Xe V ξ l) :
    Pg V ξ l x ≤ (1 - e) / Xe V ξ l * x + e := by
  induction l generalizing w V ξ with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    cases l with
    | cons c' l => exact (min_le_right _ _).trans (ih h.2.2 hv (List.cons_ne_nil _ _) hc.2 hx0 hx)
    | nil =>
      refine (min_le_left _ _).trans ?_
      have hv0 : 0 < c.2 := by linarith
      have hV : V - c.1 = 1 := h.2.2
      have hi : 1 / V - ξ / c.2 ≤ e := hc.1
      have hX := p5_line (V := V) (ξ := ξ) hv0 0
      change 0 < nx V ξ c at hx0
      change x ≤ nx V ξ c at hx
      change _ ≤ (1 - e) / nx V ξ c * x + e
      rw [← p5_line hv0 x]
      rw [hV] at hX ⊢
      generalize nx V ξ c = X at *
      have h1 : 1 - X / c.2 ≤ e := by
        have h2 : (0 - X) / c.2 = -(X / c.2) := by ring
        have h3 : (0 - ξ) / c.2 = -(ξ / c.2) := by ring
        rw [h2, h3] at hX
        linarith
      have h2 : (1 - e) / X * x + e - (1 / 1 + (x - X) / c.2) =
          (e - (1 - X / c.2)) * ((X - x) / X) := by
        field_simp
        ring
      have h3 : 0 ≤ (e - (1 - X / c.2)) * ((X - x) / X) :=
        mul_nonneg (by linarith) (div_nonneg (by linarith) hx0.le)
      linarith

/-- one cell -/
theorem cell {V v q ξ : ℝ} (hv : 0 < v) (hq : 0 ≤ q) (hV : 0 < V - q) :
    IntervalIntegrable (fun x => ((1 / V + (x - ξ) / v) ^ 2)⁻¹) MeasureTheory.volume ξ
      (nx V ξ (q, v)) ∧
    ∫ x in ξ..nx V ξ (q, v), ((1 / V + (x - ξ) / v) ^ 2)⁻¹ = q * v ∧
    IntervalIntegrable (fun x => x * (1 / v / (1 / V + (x - ξ) / v)) ^ 2) MeasureTheory.volume ξ
      (nx V ξ (q, v)) ∧
    ∫ x in ξ..nx V ξ (q, v), x * (1 / v / (1 / V + (x - ξ) / v)) ^ 2 =
      Real.log V - Real.log (V - q) - q * (1 / V - ξ / v) := by
  have hV0 : 0 < V := by linarith
  have hle : ξ ≤ nx V ξ (q, v) := by
    have h2 : 1 / V ≤ 1 / (V - q) := one_div_le_one_div_of_le hV (by linarith)
    have h3 : 0 ≤ v * (1 / (V - q) - 1 / V) := mul_nonneg hv.le (by linarith)
    change ξ ≤ ξ + v * (1 / (V - q) - 1 / V)
    linarith
  have hpos : ∀ x ∈ Set.uIcc ξ (nx V ξ (q, v)), 0 < 1 / V + (x - ξ) / v := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have h1 : 0 < 1 / V := one_div_pos.mpr hV0
    have h2 : 0 ≤ (x - ξ) / v := div_nonneg (by linarith [hx.1]) hv.le
    linarith
  have hd : ∀ x, HasDerivAt (fun x => 1 / V + (x - ξ) / v) (1 / v) x := p5_line_deriv V ξ v
  have hcont : Continuous (fun x => 1 / V + (x - ξ) / v) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have e0 : 1 / V + (ξ - ξ) / v = 1 / V := by rw [sub_self, zero_div, add_zero]
  have e1 : 1 / V + (nx V ξ (q, v) - ξ) / v = 1 / (V - q) := by
    have h := p5_line (V := V) (ξ := ξ) (c := (q, v)) hv (nx V ξ (q, v))
    rw [sub_self, zero_div, add_zero] at h
    exact h.symm
  have i1 : IntervalIntegrable (fun x => ((1 / V + (x - ξ) / v) ^ 2)⁻¹) MeasureTheory.volume ξ
      (nx V ξ (q, v)) :=
    ((hcont.pow 2).continuousOn.inv₀ fun x hx => (pow_pos (hpos x hx) 2).ne').intervalIntegrable
  have i2 : IntervalIntegrable (fun x => x * (1 / v / (1 / V + (x - ξ) / v)) ^ 2)
      MeasureTheory.volume ξ (nx V ξ (q, v)) :=
    (continuousOn_id.mul ((continuousOn_const.div hcont.continuousOn
      fun x hx => (hpos x hx).ne').pow 2)).intervalIntegrable
  refine ⟨i1, ?_, i2, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -v * (1 / V + (x - ξ) / v)⁻¹) (fun x hx => ?_) i1]
    · beta_reduce
      rw [e1, e0]
      simp only [one_div, inv_inv]
      ring
    · have h1 := (hpos x hx).ne'
      refine (((hd x).inv h1).const_mul (-v)).congr_deriv ?_
      generalize 1 / V + (x - ξ) / v = L at *
      field_simp
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log (1 / V + (x - ξ) / v) +
        (1 / V - ξ / v) * (1 / V + (x - ξ) / v)⁻¹) (fun x hx => ?_) i2]
    · beta_reduce
      rw [e1, e0]
      simp only [one_div, inv_inv, Real.log_inv]
      ring
    · have h1 := (hpos x hx).ne'
      refine (((hd x).log h1).add (((hd x).inv h1).const_mul (1 / V - ξ / v))).congr_deriv ?_
      have h2 : x = v * ((1 / V + (x - ξ) / v) - (1 / V - ξ / v)) := by
        generalize 1 / V = a
        field_simp
        ring
      have h3 : ∀ L I : ℝ, L ≠ 0 → 1 / v / L + I * (-(1 / v) / L ^ 2) =
          v * (L - I) * (1 / v / L) ^ 2 := by
        intro L I hL
        field_simp
        ring
      rw [h3 _ _ h1, ← h2]

/-- the integral over the polygon: first cell, then the rest -/
theorem p5_join {f g h : ℝ → ℝ} {a b c A B : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (hgA : ∫ x in a..b, g x = A)
    (hh : IntervalIntegrable h MeasureTheory.volume b c) (hhB : ∫ x in b..c, h x = B)
    (h1 : ∀ x ∈ Set.Ioo a b, f x = g x) (h2 : ∀ x ∈ Set.Ioo b c, f x = h x) :
    IntervalIntegrable f MeasureTheory.volume a c ∧ ∫ x in a..c, f x = A + B := by
  have i1 : IntervalIntegrable f MeasureTheory.volume a b :=
    hg.congr_uIoo (by rw [Set.uIoo_of_le hab]; exact fun x hx => (h1 x hx).symm)
  have i2 : IntervalIntegrable f MeasureTheory.volume b c :=
    hh.congr_uIoo (by rw [Set.uIoo_of_le hbc]; exact fun x hx => (h2 x hx).symm)
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le hab h1,
    intervalIntegral.integral_congr_Ioo_of_le hbc h2, hgA, hhB]

theorem T_int {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) (ξ : ℝ) :
    IntervalIntegrable (fun x => (Pg V ξ l x ^ 2)⁻¹) MeasureTheory.volume ξ (Xe V ξ l) ∧
    ∫ x in ξ..Xe V ξ l, (Pg V ξ l x ^ 2)⁻¹ = Tq l := by
  induction l generalizing w V ξ with
  | nil => exact ⟨IntervalIntegrable.refl, intervalIntegral.integral_same⟩
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    have hw0 : 0 < w := by linarith
    have hv0 : 0 < c.2 := by linarith
    have hV : 0 < V - c.1 := by linarith [C.one_le h.2.2]
    obtain ⟨g1, g2, -, -⟩ := cell (ξ := ξ) hv0 h.1 hV
    obtain ⟨r1, r2⟩ := ih h.2.2 hv (nx V ξ c)
    obtain ⟨a1, a2, a3⟩ := cons_eq (ξ := ξ) h hw0
    have hT : Tq (c :: l) = c.1 * c.2 + Tq l := by
      simp only [Tq, List.map_cons, List.sum_cons]
    rw [hT]
    refine p5_join a1 (p5_Xe_ge h.2.2 hv0 _) g1 g2 r1 r2 (fun x hx => ?_) (fun x hx => ?_)
    · change (Pg V ξ (c :: l) x ^ 2)⁻¹ = _
      rw [a2 x hx.2.le]
    · change (Pg V ξ (c :: l) x ^ 2)⁻¹ = _
      rw [a3 x hx.1.le]

theorem Q_int {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 1 ≤ w) (ξ : ℝ) :
    IntervalIntegrable (fun x => x * (deriv (Pg V ξ l) x / Pg V ξ l x) ^ 2) MeasureTheory.volume ξ
      (Xe V ξ l) ∧
    ∫ x in ξ..Xe V ξ l, x * (deriv (Pg V ξ l) x / Pg V ξ l x) ^ 2 = Real.log V - J 0 V ξ l := by
  induction l generalizing w V ξ with
  | nil =>
    have hV : V = 1 := h
    refine ⟨IntervalIntegrable.refl, intervalIntegral.integral_same.trans ?_⟩
    rw [hV, Real.log_one]
    exact (sub_zero 0).symm
  | cons c l ih =>
    have hv : 1 ≤ c.2 := hw.trans h.2.1
    have hw0 : 0 < w := by linarith
    have hv0 : 0 < c.2 := by linarith
    have hV : 0 < V - c.1 := by linarith [C.one_le h.2.2]
    obtain ⟨-, -, g1, g2⟩ := cell (ξ := ξ) hv0 h.1 hV
    obtain ⟨r1, r2⟩ := ih h.2.2 hv (nx V ξ c)
    obtain ⟨a1, a2, a3⟩ := cons_eq (ξ := ξ) h hw0
    have hT : Real.log V - J 0 V ξ (c :: l) =
        (Real.log V - Real.log (V - c.1) - c.1 * (1 / V - ξ / c.2)) +
          (Real.log (V - c.1) - J 0 (V - c.1) (nx V ξ c) l) := by
      simp only [J]
      ring
    rw [hT]
    refine p5_join a1 (p5_Xe_ge h.2.2 hv0 _) g1 g2 r1 r2 (fun x hx => ?_) (fun x hx => ?_)
    · change x * (deriv (Pg V ξ (c :: l)) x / Pg V ξ (c :: l) x) ^ 2 = _
      rw [a2 x hx.2.le, (p5_ev_left h hw0 hx.2).deriv_eq, (p5_line_deriv V ξ c.2 x).deriv]
    · change x * (deriv (Pg V ξ (c :: l)) x / Pg V ξ (c :: l) x) ^ 2 = _
      rw [a3 x hx.1.le, (p5_ev_right h hw0 hx.1).deriv_eq]

end PG

namespace F

/-- the elementary facts about the parameters -/
theorem p6_par {θ : Params} (h : θ.Admissible) :
    0 ≤ θ.c ∧ 0 < θ.δ ∧ θ.p = θ.c + θ.δ ∧ θ.e < 1 ∧ 0 < θ.h ∧ θ.h * θ.x0 + θ.e = 1 ∧
      θ.c ≤ θ.a ∧ 0 < θ.p ∧ 0 < θ.N ∧ 0 ≤ θ.m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hp : 0 < θ.p := lt_of_lt_of_le h1 h3
  have hc : 0 ≤ θ.c := by unfold Params.c; linarith
  have he : θ.e < 1 := by unfold Params.e; linarith
  refine ⟨hc, by unfold Params.δ; linarith, by unfold Params.c Params.δ; ring, he, ?_, ?_, ?_, hp,
    ?_, ?_⟩
  · unfold Params.h; exact div_pos (by linarith) h5
  · unfold Params.h; rw [div_mul_cancel₀ _ h5.ne']; ring
  · unfold Params.a
    rw [le_div_iff₀ (mul_pos h1 hp)]
    have : θ.t * θ.p ≤ 1 := by nlinarith
    nlinarith
  · unfold Params.N; exact div_pos (by norm_num) (by linarith)
  · unfold Params.m; exact div_nonneg (by linarith) (by linarith)

theorem p6_le_one {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) {x : ℝ}
    (hx : x ∈ Set.Icc θ.c θ.x0) : P x ≤ 1 := by
  obtain ⟨-, -, -, -, hh, hh1, -⟩ := p6_par h.1
  have h1 := (h.2.2.2.2.2.2 x hx).trans (min_le_right _ _)
  have h2 : θ.h * x ≤ θ.h * θ.x0 := mul_le_mul_of_nonneg_left hx.2 hh.le
  linarith

theorem p6_mono {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) :
    MonotoneOn P (Set.Icc θ.c θ.x0) := by
  intro x hx y hy hxy
  have h0 : θ.x0 ∈ Set.Icc θ.c θ.x0 := ⟨h.1.2.2.2.2.2, le_refl _⟩
  have hP0 : P θ.x0 = 1 := h.2.2.2.2.2.1
  rcases eq_or_lt_of_le hxy with rfl | h1
  · exact le_refl _
  rcases eq_or_lt_of_le hy.2 with h2 | h2
  · rw [h2, hP0]; exact p6_le_one h hx
  · have h3 := h.2.2.1.slope_anti_adjacent hx h0 h1 h2
    have h4 : 0 ≤ (P θ.x0 - P y) / (θ.x0 - y) := by
      rw [hP0]
      exact div_nonneg (sub_nonneg.2 (p6_le_one h hy)) (by linarith)
    have h5 : 0 ≤ (P y - P x) / (y - x) := h4.trans h3
    have h6 := mul_nonneg h5 (sub_pos.2 h1).le
    rw [div_mul_cancel₀ _ (sub_pos.2 h1).ne'] at h6
    linarith

/-- pointwise bounds behind `T_ge` and `Q_le` -/
theorem slope {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) {x : ℝ} (hx : x ∈ Set.Ioo θ.c θ.x0) :
    0 ≤ deriv P x ∧ x * (deriv P x / P x) ^ 2 ≤ deriv P x / P x := by
  by_cases hd : DifferentiableAt ℝ P x
  swap
  · rw [deriv_zero_of_not_differentiableAt hd]
    norm_num
  obtain ⟨hc, hδ, hp, -⟩ := p6_par h.1
  have hxI : x ∈ Set.Icc θ.c θ.x0 := ⟨hx.1.le, hx.2.le⟩
  have h0 : θ.x0 ∈ Set.Icc θ.c θ.x0 := ⟨h.1.2.2.2.2.2, le_refl _⟩
  have hcI : θ.c ∈ Set.Icc θ.c θ.x0 := ⟨le_refl _, h.1.2.2.2.2.2⟩
  have hPx : 0 < P x := h.2.1 x hxI
  have hPc : P θ.c = θ.p := h.2.2.2.2.1
  have hxc : 0 < x - θ.c := sub_pos.2 hx.1
  have h1 : 0 ≤ deriv P x := by
    have h2 := h.2.2.1.slope_le_deriv hxI h0 hx.2 hd
    rw [slope_def_field] at h2
    exact (div_nonneg (sub_nonneg.2 (p6_mono h hxI h0 hx.2.le)) (sub_nonneg.2 hx.2.le)).trans h2
  have h3 : deriv P x * (x - θ.c) ≤ P x - θ.p := by
    have h2 := h.2.2.1.deriv_le_slope hcI hxI hx.1 hd
    rw [slope_def_field, le_div_iff₀ hxc, hPc] at h2
    exact h2
  have h4 : P x ≤ x + θ.δ := (h.2.2.2.2.2.2 x hxI).trans (min_le_left _ _)
  have h5 : deriv P x ≤ 1 := by
    refine not_lt.1 fun hcon => ?_
    nlinarith
  have h6 : x * deriv P x ≤ P x := by nlinarith
  refine ⟨h1, ?_⟩
  have h7 : 0 ≤ deriv P x / P x := div_nonneg h1 hPx.le
  have h8 : x * (deriv P x / P x) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hPx]; exact h6
  calc x * (deriv P x / P x) ^ 2 = (x * (deriv P x / P x)) * (deriv P x / P x) := by ring
    _ ≤ 1 * (deriv P x / P x) := mul_le_mul_of_nonneg_right h8 h7
    _ = deriv P x / P x := one_mul _

theorem p6_cont {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) :
    ContinuousOn P (Set.Icc θ.c θ.x0) := by
  obtain ⟨K, hK⟩ := h.2.2.2.1
  exact hK.continuousOn

theorem T_ge {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) : θ.x0 - θ.c ≤ θ.T P := by
  have hcx : θ.c ≤ θ.x0 := h.1.2.2.2.2.2
  have hi : IntervalIntegrable (fun x => (P x ^ 2)⁻¹) MeasureTheory.volume θ.c θ.x0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcx]
    exact ((p6_cont h).pow 2).inv₀ fun x hx => (pow_pos (h.2.1 x hx) 2).ne'
  have h1 : ∫ _x in θ.c..θ.x0, (1 : ℝ) = θ.x0 - θ.c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [← h1]
  unfold Params.T
  refine intervalIntegral.integral_mono_on hcx intervalIntegrable_const hi fun x hx => ?_
  have h2 := h.2.1 x hx
  exact (one_le_inv₀ (pow_pos h2 2)).2 (pow_le_one₀ h2.le (p6_le_one h hx))

theorem Q_le {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) : θ.Q P ≤ -Real.log θ.p := by
  have hcx : θ.c ≤ θ.x0 := h.1.2.2.2.2.2
  have hc0 : 0 ≤ θ.c := (p6_par h.1).1
  have h0 : θ.x0 ∈ Set.Icc θ.c θ.x0 := ⟨hcx, le_refl _⟩
  have hcI : θ.c ∈ Set.Icc θ.c θ.x0 := ⟨le_refl _, hcx⟩
  have hm : MonotoneOn (fun x => Real.log (P x)) (Set.uIcc θ.c θ.x0) := by
    rw [Set.uIcc_of_le hcx]
    intro x hx y hy hxy
    exact Real.log_le_log (h.2.1 x hx) (p6_mono h hx hy hxy)
  have hi := hm.intervalIntegrable_deriv
  have hv := hm.intervalIntegral_deriv_mem_uIcc
  have hle : Real.log (P θ.c) ≤ Real.log (P θ.x0) :=
    Real.log_le_log (h.2.1 _ hcI) (p6_mono h hcI h0 hcx)
  rw [Set.uIcc_of_le (sub_nonneg.2 hle), h.2.2.2.2.1, h.2.2.2.2.2.1, Real.log_one, zero_sub] at hv
  refine le_trans ?_ hv.2
  -- off the right end point the derivative of `log ∘ P` is at least the integrand
  have hpt : ∀ x ∈ Set.Ioo θ.c θ.x0, 0 ≤ x * (deriv P x / P x) ^ 2 ∧
      x * (deriv P x / P x) ^ 2 ≤ deriv (fun x => Real.log (P x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hc0.trans hx.1.le
    refine ⟨mul_nonneg hx0 (sq_nonneg _), ?_⟩
    have hPx : 0 < P x := h.2.1 x ⟨hx.1.le, hx.2.le⟩
    by_cases hd : DifferentiableAt ℝ P x
    · rw [deriv.log hd hPx.ne']
      exact (slope h hx).2
    · rw [deriv_zero_of_not_differentiableAt hd, zero_div]
      have h1 : 0 ≤ deriv (fun x => Real.log (P x)) x := by
        by_cases hd' : DifferentiableAt ℝ (fun x => Real.log (P x)) x
        · exfalso
          apply hd
          have hc : ContinuousAt P x :=
            (p6_cont h).continuousAt (Icc_mem_nhds hx.1 hx.2)
          have h2 : P =ᶠ[nhds x] fun y => Real.exp (Real.log (P y)) := by
            filter_upwards [hc.eventually (lt_mem_nhds hPx)] with y hy
            exact (Real.exp_log hy).symm
          exact hd'.exp.congr_of_eventuallyEq h2
        · rw [deriv_zero_of_not_differentiableAt hd']
      calc x * (0 : ℝ) ^ 2 = 0 := by ring
        _ ≤ _ := h1
  have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc θ.c θ.x0)), x ∈ Set.Ioo θ.c θ.x0 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
  have hms : MeasureTheory.AEStronglyMeasurable (fun x => x * (deriv P x / P x) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc θ.c θ.x0)) := by
    have hP : AEMeasurable P (MeasureTheory.volume.restrict (Set.Ioc θ.c θ.x0)) :=
      ((p6_cont h).mono Set.Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    exact (aemeasurable_id.mul
      (((measurable_deriv P).aemeasurable.div hP).pow_const 2)).aestronglyMeasurable
  have hint : IntervalIntegrable (fun x => x * (deriv P x / P x) ^ 2) MeasureTheory.volume
      θ.c θ.x0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcx] at hi ⊢
    refine MeasureTheory.Integrable.mono' hi hms ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt x hx).1]
    exact (hpt x hx).2
  unfold Params.Q
  refine intervalIntegral.integral_mono_ae_restrict hcx hint hi ?_
  rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hae] with x hx
  exact (hpt x hx).2

/-- bounds for `T` and `Q` in the curve family -/
theorem bounds {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) : 0 ≤ θ.L P ∧ 2 ≤ θ.G P := by
  obtain ⟨hc, -, -, -, -, -, hac, -, hN, hm⟩ := p6_par h.1
  have hT := T_ge h
  have hQ := Q_le h
  constructor
  · unfold Params.L
    exact mul_nonneg hN.le (by linarith)
  · unfold Params.G
    have h1 : 0 ≤ θ.N * (-Real.log θ.p - θ.Q P) := mul_nonneg hN.le (by linarith)
    have h2 : 0 ≤ θ.m * θ.a := mul_nonneg hm (hc.trans hac)
    nlinarith

theorem rFam_le {θ : Params} {P : ℝ → ℝ} (h : θ.InClass P) : 0 ≤ rFam ∧ rFam ≤ θ.R P := by
  have h0 : ∀ r ∈ {r : ℝ | ∃ (θ : Params) (P : ℝ → ℝ), Params.InClass θ P ∧ Params.R θ P = r},
      0 ≤ r := by
    rintro r ⟨θ', P', h', rfl⟩
    obtain ⟨h1, h2⟩ := bounds h'
    exact div_nonneg (by linarith) (by linarith)
  exact ⟨Real.sInf_nonneg h0, csInf_le ⟨0, h0⟩ ⟨θ, P, h, rfl⟩⟩

/-- the family member of a curve; every member has `t = 1/(z+2a)`. -/
theorem member {z a t : ℝ} {l : List (ℝ × ℝ)} (hz : 1 ≤ z) (ha : 0 ≤ a) (hza : 1 < z + 2 * a)
    (ht : t = 1 / (z + 2 * a)) (h : Ch 1 z l) (hc : Cap ((1 + t) / 2) z (t * a / z) l) :
    ∃ (θ : Params) (P : ℝ → ℝ), θ.InClass P ∧
      θ.L P = 2 / (1 + t) * (a + Tq l - Xe z (t * a / z) l) ∧
      θ.G P = 2 + 4 * t * a / (1 + t) + 2 / (1 + t) * J 0 z (t * a / z) l := by
  have hz0 : 0 < z := by linarith
  have hza0 : 0 < z + 2 * a := by linarith
  have ht0 : 0 < t := by rw [ht]; exact one_div_pos.2 hza0
  have ht1 : t < 1 := by rw [ht, div_lt_one hza0]; exact hza
  have hk : t * (z + 2 * a) = 1 := by rw [ht]; exact one_div_mul_cancel hza0.ne'
  have hp1 : 1 / z ≤ 1 := (div_le_one hz0).2 hz
  have htp : t ≤ 1 / z := by rw [ht]; exact one_div_le_one_div_of_le hz0 (by linarith)
  have hξ0 : 0 ≤ t * a / z := div_nonneg (mul_nonneg ht0.le ha) hz0.le
  have hXe := C.Xe_ge h (t * a / z)
  have hx0 : 0 < Xe z (t * a / z) l := by
    rcases eq_or_lt_of_le hz with h1 | h1
    · have ha0 : 0 < a := by linarith
      have : 0 < t * a / z := div_pos (mul_pos ht0 ha0) hz0
      linarith
    · have : 1 / z < 1 := (div_lt_one hz0).2 h1
      linarith
  have hξx : t * a / z ≤ Xe z (t * a / z) l := by linarith
  have hc' : (1 / z - t) / 2 = t * a / z := by
    field_simp
    linarith
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := PG.basic h (le_refl 1) (t * a / z)
  have hθc : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).c = t * a / z := hc'
  have hT := (PG.T_int h (le_refl 1) (t * a / z)).2
  have hQ := (PG.Q_int h (le_refl 1) (t * a / z)).2
  refine ⟨⟨t, 1 / z, Xe z (t * a / z) l⟩, Pg z (t * a / z) l, ?_, ?_, ?_⟩
  · refine ⟨⟨ht0, ht1, htp, hp1, hx0, hθc.le.trans hξx⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : Pg z (t * a / z) l (t * a / z) ≤ Pg z (t * a / z) l x := b3 (hθc.symm.le.trans hx.1)
      rw [b1] at h1
      exact lt_of_lt_of_le (one_div_pos.2 hz0) h1
    · exact b2.subset (Set.subset_univ _) (convex_Icc _ _)
    · exact ⟨1, b4.lipschitzOnWith⟩
    · rw [hθc]; exact b1
    · exact b6 _ (le_refl _)
    · intro x hx
      have hx1 : t * a / z ≤ x := hθc.symm.le.trans hx.1
      have hx2 : x ≤ Xe z (t * a / z) l := hx.2
      refine le_min ?_ ?_
      · have h1 := b4.dist_le_mul x (t * a / z)
        rw [Real.dist_eq, Real.dist_eq, b1, NNReal.coe_one, one_mul,
          abs_of_nonneg (sub_nonneg.2 hx1)] at h1
        have h2 := (le_abs_self _).trans h1
        have h3 : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).δ = (1 / z + t) / 2 := rfl
        rw [h3]
        linarith
      · have h3 : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).h * x +
            (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).e =
            (1 - (1 + t) / 2) / Xe z (t * a / z) l * x + (1 + t) / 2 := rfl
        rw [h3]
        cases l with
        | nil =>
          have h4 : x = Xe z (t * a / z) [] := le_antisymm hx2 hx1
          rw [h4, div_mul_cancel₀ _ hx0.ne']
          exact (b5 _).trans (by linarith)
        | cons c l => exact PG.cap_line h (le_refl 1) (List.cons_ne_nil _ _) hc hx0 hx2
  · have hN : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).N = 2 / (1 + t) := rfl
    have hA : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).a = a := by
      unfold Params.a
      rw [hθc]
      field_simp
    unfold Params.L Params.T
    rw [hN, hA, hθc]
    rw [hT]
  · have hN : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).N = 2 / (1 + t) := rfl
    have hm : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).m = 2 * t / (1 + t) := rfl
    have hA : (⟨t, 1 / z, Xe z (t * a / z) l⟩ : Params).a = a := by
      unfold Params.a
      rw [hθc]
      field_simp
    unfold Params.G Params.Q
    rw [hN, hA, hθc, hm]
    rw [hQ, one_div, Real.log_inv]
    ring

/-- an upper bound for `rFam`, by `member` with `z = 3/2`, `a = 13/16`, cells `(3/2 - 1225/1021, 1)`,
`(1225/1021 - 1, 100/51)` -/
theorem witness : 0 ≤ rFam ∧ rFam ≤ 100 / 137 := by
  obtain ⟨θ, P, h, hL, hG⟩ := member (z := 3 / 2) (a := 13 / 16) (t := 8 / 25)
    (l := [(3 / 2 - 1225 / 1021, 1), (1225 / 1021 - 1, 100 / 51)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Ch]) (by norm_num [Cap, nx])
  have hL' : θ.L P = 1026475 / 808632 := by
    rw [hL]; norm_num [Tq, Xe, nx]
  have hG' : θ.G P = 324673 / 101079 := by
    rw [hG]; norm_num [J, nx]
  obtain ⟨h1, h2⟩ := rFam_le h
  refine ⟨h1, h2.trans ?_⟩
  unfold Params.R
  rw [hL', hG']
  norm_num

theorem dr_ge (h : 0 < rFam) : dd ≤ dr := by
  have h1 := witness.2
  unfold dd dr
  rw [le_div_iff₀ h]
  linarith

/-- `w(a, t0) ≤ 0` -/
theorem member_wA (hr : 0 < rFam) {z a t : ℝ} {l : List (ℝ × ℝ)} (hz : 1 ≤ z) (ha : 0 ≤ a)
    (hza : 1 < z + 2 * a) (ht : t = 1 / (z + 2 * a)) (h : Ch 1 z l)
    (hc : Cap ((1 + t) / 2) z (t * a / z) l) : wA dr z a t l ≤ 0 := by
  obtain ⟨θ, P, hP, hL, hG⟩ := member hz ha hza ht h hc
  obtain ⟨hL0, hG0⟩ := bounds hP
  have hR := (rFam_le hP).2
  unfold Params.R at hR
  rw [le_div_iff₀ (by linarith)] at hR
  -- `G - 2 ≤ d (L + 2)`
  have h1 : θ.G P - 2 ≤ dr * (θ.L P + 2) := by
    unfold dr
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  have hz0 : 0 < z := by linarith
  have hza0 : 0 < z + 2 * a := by linarith
  have ht0 : 0 < t := by rw [ht]; exact one_div_pos.2 hza0
  have hk : t * (z + 2 * a) = 1 := by rw [ht]; exact one_div_mul_cancel hza0.ne'
  have hu : ut z a t = t * a := by
    unfold ut
    rw [div_eq_iff (by linarith)]
    linear_combination a * (-hk)
  have hs := C.J_split h one_pos dr (t * a / z)
  have hz1 : z * (t * a / z) = t * a := mul_div_cancel₀ _ hz0.ne'
  rw [hz1] at hs
  have h2 : 2 / (1 + t) * wA dr z a t l = θ.G P - 2 - dr * (θ.L P + 2) := by
    unfold wA
    rw [hu, hs, hL, hG]
    have : 1 + t ≠ 0 := by linarith
    field_simp
    ring
  have h3 : 0 < 2 / (1 + t) := div_pos two_pos (by linarith)
  have h4 : 2 / (1 + t) * wA dr z a t l ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right h4 h3

end F

namespace U

/-- finitely many kinks -/
theorem p7_kink {g g' φ : ℝ → ℝ} (S : Finset ℝ) : ∀ {a b : ℝ}, a ≤ b →
    ContinuousOn g (Set.Icc a b) → IntervalIntegrable φ MeasureTheory.volume a b →
    (∀ x ∈ Set.Ioo a b, x ∉ S → HasDerivAt g (g' x) x ∧ g' x ≤ φ x) →
    g b - g a ≤ ∫ x in a..b, φ x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hc hi h
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc
      (fun x hx => (h x hx (Finset.notMem_empty x)).1.hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hi)
      (fun x hx => (h x hx (Finset.notMem_empty x)).2)
  | insert s S hs ih =>
    intro a b hab hc hi h
    by_cases hm : s ∈ Set.Ioo a b
    · have hi1 : IntervalIntegrable φ MeasureTheory.volume a s :=
        hi.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le hm.1.le]
          exact Set.Icc_subset_Icc le_rfl hm.2.le)
      have hi2 : IntervalIntegrable φ MeasureTheory.volume s b :=
        hi.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le hm.2.le]
          exact Set.Icc_subset_Icc hm.1.le le_rfl)
      have h1 := ih hm.1.le (hc.mono (Set.Icc_subset_Icc le_rfl hm.2.le)) hi1
        (fun x hx hxS => h x ⟨hx.1, hx.2.trans hm.2⟩ (by
          rw [Finset.mem_insert]
          rintro (e | e)
          · exact hx.2.ne e
          · exact hxS e))
      have h2 := ih hm.2.le (hc.mono (Set.Icc_subset_Icc hm.1.le le_rfl)) hi2
        (fun x hx hxS => h x ⟨hm.1.trans hx.1, hx.2⟩ (by
          rw [Finset.mem_insert]
          rintro (e | e)
          · exact hx.1.ne' e
          · exact hxS e))
      have h3 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linarith
    · refine ih hab hc hi (fun x hx hxS => h x hx ?_)
      rw [Finset.mem_insert]
      rintro (e | e)
      · exact hm (e ▸ hx)
      · exact hxS e

theorem deriv_mem {p b : ℝ} {P : ℝ → ℝ} (h : OU p b P) (x : ℝ) :
    0 ≤ deriv P x ∧ deriv P x ≤ 1 := by
  obtain ⟨_, _, _, _, _, hm, hl, _⟩ := h
  refine ⟨hm.deriv_nonneg, ?_⟩
  have h1 := norm_deriv_le_of_lipschitz (x₀ := x) hl
  rw [NNReal.coe_one] at h1
  exact (le_abs_self _).trans h1

theorem p7_pos {p b : ℝ} {P : ℝ → ℝ} (h : OU p b P) {x : ℝ} (hx : 0 ≤ x) :
    0 < P x ∧ P x ≤ 1 := by
  obtain ⟨h1, _, _, h4, h5, hm, _, _⟩ := h
  refine ⟨?_, ?_⟩
  · have := hm hx
    rw [h4] at this
    linarith
  · exact (hm (le_max_left x b)).trans_eq (h5 _ (le_max_right x b))

theorem p7_lam {p b : ℝ} {P : ℝ → ℝ} (h : OU p b P) {x : ℝ} (hx : 0 ≤ x) : P x ≤ p + x := by
  obtain ⟨_, _, _, h4, _, _, hl, _⟩ := h
  have h1 := hl.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, h4, NNReal.coe_one, sub_zero, abs_of_nonneg hx] at h1
  have := le_abs_self (P x - p)
  linarith

theorem ig_int {p b : ℝ} {P : ℝ → ℝ} (h : OU p b P) (d : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable (ig d P) MeasureTheory.volume u v := by
  have hPc : Continuous P := h.2.2.2.2.2.2.1.continuous
  have hne : ∀ x ∈ Set.uIcc u v, P x ≠ 0 := fun x hx =>
    (p7_pos h ((le_min hu hv).trans hx.1)).1.ne'
  have h1 : IntervalIntegrable (fun x => deriv P x ^ 2) MeasureTheory.volume u v := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      ((measurable_deriv P).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have := deriv_mem h x
    show ‖deriv P x ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [this.1, this.2]
  have h2 : ContinuousOn (fun x => x / P x ^ 2) (Set.uIcc u v) :=
    continuousOn_id.div (hPc.continuousOn.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have h3 : ContinuousOn (fun x => d * ((P x ^ 2)⁻¹ - 1)) (Set.uIcc u v) :=
    continuousOn_const.mul (((hPc.continuousOn.pow 2).inv₀
      (fun x hx => pow_ne_zero 2 (hne x hx))).sub continuousOn_const)
  refine ((h1.mul_continuousOn h2).add h3.intervalIntegrable).congr (fun x _ => ?_)
  show deriv P x ^ 2 * (x / P x ^ 2) + d * ((P x ^ 2)⁻¹ - 1) = ig d P x
  unfold ig
  rw [div_pow]
  ring

/-- the pointwise inequality of `first`; `D = log P - log Λ` -/
theorem p7_alg1 {p x P u D : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hP : 0 < P) (hL : P ≤ p + x)
    (hD : D ≤ 0) :
    2 * (p / (p + x) ^ 2 * D + x / (p + x) * (u - 1 / (p + x))) + 1 / (p + x) -
      (p - dd) / (p + x) ^ 2 - dd ≤ x * u ^ 2 + dd * ((P ^ 2)⁻¹ - 1) := by
  have hl : 0 < p + x := by linarith
  have h1 : 0 ≤ x * (u - 1 / (p + x)) ^ 2 := mul_nonneg hx (sq_nonneg _)
  have h2 : ((p + x) ^ 2)⁻¹ ≤ (P ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hP.le hL 2)
  have h3 : p / (p + x) ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
  have h4 : 0 ≤ dd := by unfold dd; norm_num
  have h5 := mul_le_mul_of_nonneg_left h2 h4
  have h6 : 2 * (x / (p + x) * (u - 1 / (p + x))) + 1 / (p + x) - (p - dd) / (p + x) ^ 2 =
      x * u ^ 2 - x * (u - 1 / (p + x)) ^ 2 + dd * ((p + x) ^ 2)⁻¹ := by
    field_simp
    ring
  linarith

/-- the pointwise inequality of `mid` -/
theorem p7_alg2 {be x P u : ℝ} (hx : 0 < x) (hP : 0 < P) :
    2 * ((be - mu * x) * u - mu * Real.log P) + (mu - dd - mu * Real.log (mu / dd)) -
      (be ^ 2 / x - 2 * be * mu + mu ^ 2 * x) ≤ x * u ^ 2 + dd * ((P ^ 2)⁻¹ - 1) := by
  have hm : 0 < mu := by unfold mu; norm_num
  have hd : 0 < dd := by unfold dd; norm_num
  have h1 : 0 ≤ x * (u - (be - mu * x) / x) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
  have h2 : x * (u - (be - mu * x) / x) ^ 2 =
      x * u ^ 2 - 2 * ((be - mu * x) * u) + (be ^ 2 / x - 2 * be * mu + mu ^ 2 * x) := by
    field_simp
    ring
  have h3 := Real.log_le_sub_one_of_pos (show 0 < dd / mu * (P ^ 2)⁻¹ by positivity)
  have h4 : Real.log (dd / mu * (P ^ 2)⁻¹) = -Real.log (mu / dd) - 2 * Real.log P := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
      ← Real.log_inv (mu / dd), inv_div]
    push_cast
    ring
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_left h3 hm.le
  have h6 : mu * (dd / mu * (P ^ 2)⁻¹ - 1) = dd * (P ^ 2)⁻¹ - mu := by
    field_simp
  rw [h6] at h5
  linarith

theorem first {p b y : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hy : y = (1 + p) / 2) :
    2 * ((1 - y) / y) * (Real.log (P (1 - y)) - Real.log y) + (Real.log y - Real.log p -
      (1 - y) / y + dd * (1 / p - 1 / y) - dd * (1 - y)) ≤ ∫ x in (0 : ℝ)..(1 - y), ig dd P x := by
  have hp : 0 < p := h.1
  have hp1 : p ≤ 1 := h.2.1
  have hP0 : P 0 = p := h.2.2.2.1
  have hPc : Continuous P := h.2.2.2.2.2.2.1.continuous
  obtain ⟨S, hS⟩ := h.2.2.2.2.2.2.2
  have hy1 : 0 ≤ 1 - y := by linarith
  have hy0 : 0 < y := by linarith
  have key := p7_kink (φ := ig dd P)
    (g := fun x => 2 * (x / (p + x) * (Real.log (P x) - Real.log (p + x))) + Real.log (p + x) +
      (p - dd) / (p + x) - dd * x)
    (g' := fun x => 2 * (p / (p + x) ^ 2 * (Real.log (P x) - Real.log (p + x)) +
      x / (p + x) * (deriv P x / P x - 1 / (p + x))) + 1 / (p + x) -
      (p - dd) / (p + x) ^ 2 - dd) S hy1 ?_ (ig_int h dd le_rfl hy1) ?_
  · have e1 : p + (1 - y) = y := by linarith
    beta_reduce at key
    rw [e1, hP0, add_zero, zero_div, zero_mul, mul_zero, mul_zero] at key
    refine le_trans (le_of_eq ?_) key
    have e2 : (p - dd) / y = 1 - (1 - y) / y - dd * (1 / y) := by
      have : p = 2 * y - 1 := by linarith
      rw [this]
      field_simp
      ring
    have e3 : (p - dd) / p = 1 - dd * (1 / p) := by
      field_simp
    rw [e2, e3]
    ring
  · have hne : ∀ x ∈ Set.Icc 0 (1 - y), p + x ≠ 0 := fun x hx => by
      have := hx.1
      positivity
    have hl : ContinuousOn (fun x => p + x) (Set.Icc 0 (1 - y)) :=
      (continuous_const.add continuous_id).continuousOn
    have h1 : ContinuousOn (fun x => Real.log (P x)) (Set.Icc 0 (1 - y)) :=
      hPc.continuousOn.log fun x hx => (p7_pos h hx.1).1.ne'
    have h2 := hl.log hne
    exact (((continuousOn_const.mul ((continuousOn_id.div hl hne).mul (h1.sub h2))).add h2).add
      (continuousOn_const.div hl hne)).sub (continuousOn_const.mul continuousOn_id)
  · intro x hx hxS
    have hx0 : 0 ≤ x := hx.1.le
    have hP := (p7_pos h hx0).1
    have hL := p7_lam h hx0
    have hl : 0 < p + x := by linarith
    refine ⟨?_, ?_⟩
    · have d0 : HasDerivAt (fun x => p + x) 1 x := (hasDerivAt_id x).const_add p
      have d1 := (hS x hxS).hasDerivAt.log hP.ne'
      have d2 := d0.log hl.ne'
      have d3 := (hasDerivAt_id x).div d0 hl.ne'
      have d4 := (hasDerivAt_const x (p - dd)).div d0 hl.ne'
      refine ((((d3.mul (d1.sub d2)).const_mul 2).add d2).add d4
        |>.sub ((hasDerivAt_id x).const_mul dd)).congr_deriv ?_
      simp only [id, Pi.sub_apply, Pi.div_apply]
      field_simp
      ring
    · exact p7_alg1 hp hx0 hP hL (sub_nonpos.2 (Real.log_le_log hP hL))

theorem mid {p b y : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hy : y = (1 + p) / 2) :
    -2 * ((1 - y) / y) * Real.log (P (1 - y)) - (1 - y) / y / mu * kap -
      ((1 - y) / y + mu * (1 - y)) ^ 2 * Real.log (1 + 1 / (mu * y)) +
      3 / 2 * ((1 - y) / y) ^ 2 + mu * (1 - y) * ((1 - y) / y) ≤
      ∫ x in (1 - y)..(1 - y + (1 - y) / y / mu), ig dd P x := by
  have hp : 0 < p := h.1
  have hp1 : p ≤ 1 := h.2.1
  have hPc : Continuous P := h.2.2.2.2.2.2.1.continuous
  obtain ⟨S, hS⟩ := h.2.2.2.2.2.2.2
  have hy0 : 0 < y := by linarith
  have hm : 0 < mu := by unfold mu; norm_num
  rcases hp1.eq_or_lt with e | hlt
  · have : y = 1 := by linarith
    subst this
    simp
  have hy1 : 0 < 1 - y := by linarith
  have hw : 0 < (1 - y) / y / mu := by positivity
  have hab : 1 - y ≤ 1 - y + (1 - y) / y / mu := by linarith
  obtain ⟨be, hbe⟩ : ∃ be, be = (1 - y) / y + mu * (1 - y) := ⟨_, rfl⟩
  have key := p7_kink (φ := ig dd P)
    (g := fun x => 2 * ((be - mu * x) * Real.log (P x)) +
      (mu - dd - mu * Real.log (mu / dd)) * x -
      (be ^ 2 * Real.log x - 2 * be * mu * x + mu ^ 2 / 2 * x ^ 2))
    (g' := fun x => 2 * ((be - mu * x) * (deriv P x / P x) - mu * Real.log (P x)) +
      (mu - dd - mu * Real.log (mu / dd)) - (be ^ 2 / x - 2 * be * mu + mu ^ 2 * x))
    S hab ?_ (ig_int h dd hy1.le (hy1.le.trans hab)) ?_
  · beta_reduce at key
    have e1 : be - mu * (1 - y + (1 - y) / y / mu) = 0 := by
      rw [hbe]
      field_simp
      ring
    have e2 : be - mu * (1 - y) = (1 - y) / y := by rw [hbe]; ring
    have e3 : Real.log (1 - y + (1 - y) / y / mu) =
        Real.log (1 - y) + Real.log (1 + 1 / (mu * y)) := by
      rw [← Real.log_mul hy1.ne' (by positivity)]
      congr 1
      field_simp
    rw [e1, e2, e3] at key
    refine le_trans (le_of_eq ?_) key
    rw [← hbe]
    have e4 : (1 - y) / y = be - mu * (1 - y) := e2.symm
    rw [e4]
    unfold kap
    field_simp
    ring
  · have hx0 : ∀ x ∈ Set.Icc (1 - y) (1 - y + (1 - y) / y / mu), 0 < x := fun x hx =>
      hy1.trans_le hx.1
    have h1 : ContinuousOn (fun x => Real.log (P x))
        (Set.Icc (1 - y) (1 - y + (1 - y) / y / mu)) :=
      hPc.continuousOn.log fun x hx => (p7_pos h (hx0 x hx).le).1.ne'
    have h2 : ContinuousOn (fun x => Real.log x) (Set.Icc (1 - y) (1 - y + (1 - y) / y / mu)) :=
      continuousOn_id.log fun x hx => (hx0 x hx).ne'
    exact ((continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id)).mul h1)).add
      (continuousOn_const.mul continuousOn_id)).sub
      (((continuousOn_const.mul h2).sub (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2)))
  · intro x hx hxS
    have hx0 : 0 < x := hy1.trans hx.1
    have hP := (p7_pos h hx0.le).1
    refine ⟨?_, p7_alg2 hx0 hP⟩
    have d0 := hasDerivAt_id x
    have d1 := (hS x hxS).hasDerivAt.log hP.ne'
    have d2 := Real.hasDerivAt_log hx0.ne'
    refine (((((d0.const_mul mu).const_sub be).mul d1).const_mul 2).add
      (d0.const_mul (mu - dd - mu * Real.log (mu / dd))) |>.sub
      (((d2.const_mul (be ^ 2)).sub (d0.const_mul (2 * be * mu))).add
        ((d0.pow 2).const_mul (mu ^ 2 / 2)))).congr_deriv ?_
    simp only [id]
    field_simp
    ring

theorem p7_ig_nonneg {p b d : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hd : 0 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ig d P x := by
  obtain ⟨h1, h2⟩ := p7_pos h hx
  have h3 : 1 ≤ (P x ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
  exact add_nonneg (mul_nonneg hx (sq_nonneg _)) (mul_nonneg hd (by linarith))

/-- beyond any point the integrand is `≥ 0`, and `0` from `b` on -/
theorem tail {p b c : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hc : 0 ≤ c) :
    ∫ x in (0 : ℝ)..c, ig dd P x ≤ ∫ x in (0 : ℝ)..b, ig dd P x := by
  have hb : 0 ≤ b := h.2.2.1
  have hdd : 0 ≤ dd := by unfold dd; norm_num
  rcases le_total c b with hcb | hbc
  · have h1 := intervalIntegral.integral_add_adjacent_intervals
      (ig_int h dd le_rfl hc) (ig_int h dd hc hb)
    have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hcb
      (fun x hx => p7_ig_nonneg h hdd (hc.trans hx.1))
    linarith
  · have h1 := intervalIntegral.integral_add_adjacent_intervals
      (ig_int h dd le_rfl hb) (ig_int h dd hb hc)
    have h2 : ∫ x in b..c, ig dd P x = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le hbc] at hx
      have h5 := h.2.2.2.2.1
      have h6 : P =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hx.1] with y hy
        exact h5 y hy.le
      unfold ig
      rw [h6.deriv_eq, deriv_const, h5 x hx.1.le]
      norm_num
    linarith

theorem fn_dd {p b : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hphi : Phi ((1 + p) / 2) ≤ 0) :
    -Real.log p - dd ≤ ∫ x in (0 : ℝ)..b, ig dd P x := by
  obtain ⟨y, hy⟩ : ∃ y, y = (1 + p) / 2 := ⟨_, rfl⟩
  have hp : 0 < p := h.1
  have hp1 : p ≤ 1 := h.2.1
  have hm : 0 < mu := by unfold mu; norm_num
  have hy1 : 0 ≤ 1 - y := by linarith
  have hy0 : 0 < y := by linarith
  have hw : 0 ≤ (1 - y) / y / mu := by positivity
  have hc : 0 ≤ 1 - y + (1 - y) / y / mu := by linarith
  have h1 := first h hy
  have h2 := mid h hy
  have h3 := tail h hc
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (ig_int h dd le_rfl hy1) (ig_int h dd hy1 hc)
  rw [← hy] at hphi
  unfold Phi at hphi
  have e1 : 2 * y - 1 = p := by linarith
  have e2 : p / y = 1 - (1 - y) / y := by
    field_simp
    linarith
  rw [e1, e2] at hphi
  linarith

/-- the one-unit lemma for all `d ≥ 37/100` -/
theorem fn {p b d : ℝ} {P : ℝ → ℝ} (h : OU p b P) (hphi : Phi ((1 + p) / 2) ≤ 0) (hd : dd ≤ d) :
    -Real.log p - d ≤ ∫ x in (0 : ℝ)..b, ig d P x := by
  have h1 := fn_dd h hphi
  have hb : 0 ≤ b := h.2.2.1
  have h2 : ∫ x in (0 : ℝ)..b, ig dd P x ≤ ∫ x in (0 : ℝ)..b, ig d P x := by
    refine intervalIntegral.integral_mono_on hb (ig_int h dd le_rfl hb) (ig_int h d le_rfl hb)
      (fun x hx => ?_)
    obtain ⟨h3, h4⟩ := p7_pos h hx.1
    have h5 : 1 ≤ (P x ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by linarith))
  linarith

end U

namespace UP

theorem p8_hi {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - 1) * (x + 5) / (4 * x + 2) := by
  have hd : ∀ y : ℝ, 1 ≤ y → HasDerivAt
      (fun x : ℝ => (x - 1) * (x + 5) / (4 * x + 2) - Real.log x)
      ((y - 1) ^ 3 / (y * (2 * y + 1) ^ 2)) y := by
    intro y hy
    have h0 : y ≠ 0 := by linarith
    have h2 : 4 * y + 2 ≠ 0 := by linarith
    have h3 : 2 * y + 1 ≠ 0 := by linarith
    have a1 : HasDerivAt (fun x : ℝ => (x - 1) * (x + 5)) (1 * (y + 5) + (y - 1) * 1) y :=
      ((hasDerivAt_id' y).sub_const 1).mul ((hasDerivAt_id' y).add_const 5)
    have a2 := ((hasDerivAt_id' y).const_mul 4).add_const 2
    refine ((a1.div a2 h2).sub (Real.hasDerivAt_log h0)).congr_deriv ?_
    rw [show 4 * y + 2 = 2 * (2 * y + 1) by ring]
    field_simp
    ring
  have hm : MonotoneOn (fun x : ℝ => (x - 1) * (x + 5) / (4 * x + 2) - Real.log x)
      (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have h1 : (1 : ℝ) ≤ y := interior_subset hy
    rw [(hd y h1).deriv]
    have h2 : 0 ≤ y - 1 := by linarith
    positivity
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at h
  linarith

theorem p8_lo {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hd : ∀ y : ℝ, 1 ≤ y → HasDerivAt
      (fun x : ℝ => Real.log x - 2 * (x - 1) / (x + 1))
      ((y - 1) ^ 2 / (y * (y + 1) ^ 2)) y := by
    intro y hy
    have h0 : y ≠ 0 := by linarith
    have h2 : y + 1 ≠ 0 := by linarith
    have a1 := ((hasDerivAt_id' y).sub_const 1).const_mul 2
    have a2 := (hasDerivAt_id' y).add_const 1
    refine ((Real.hasDerivAt_log h0).sub (a1.div a2 h2)).congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn (fun x : ℝ => Real.log x - 2 * (x - 1) / (x + 1)) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have h1 : (1 : ℝ) ≤ y := interior_subset hy
    rw [(hd y h1).deriv]
    positivity
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at h
  linarith

theorem kap_le : 0 ≤ kap ∧ kap ≤ 63 / 10000 := by
  have e : mu / dd = 44 / 37 := by norm_num [mu, dd]
  have h1 := p8_hi (x := 44 / 37) (by norm_num)
  have h2 := Real.one_sub_inv_le_log_of_pos (x := 44 / 37) (by norm_num)
  unfold kap
  rw [e]
  unfold mu dd
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem log_hi {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    -Real.log y ≤ (1 / y - 1) * (1 / y + 5) / (4 / y + 2) := by
  have h := p8_hi (x := 1 / y) ((one_le_div h0).2 h1)
  rw [one_div, Real.log_inv, ← one_div] at h
  rwa [show 4 / y = 4 * (1 / y) by ring]

theorem log_lo {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : 2 * (1 - y) / (1 + y) ≤ -Real.log y := by
  have h := p8_lo (x := 1 / y) ((one_le_div h0).2 h1)
  rw [one_div, Real.log_inv, ← one_div] at h
  have h2 : 1 + y ≠ 0 := by linarith
  have h3 : 1 / y + 1 ≠ 0 := by positivity
  have e : 2 * (1 - y) / (1 + y) = 2 * (1 / y - 1) / (1 / y + 1) := by
    rw [div_eq_div_iff h2 h3]
    field_simp
  rwa [e]

theorem log_four {S : ℝ} (h : 0 ≤ S) :
    Real.log (1 + S) ≤ 13863 / 10000 + (1 + S) / 4 - 1 := by
  have h1 := Real.log_le_sub_one_of_pos (x := (1 + S) / 4) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  linarith

theorem p8_phi {y B : ℝ} (h0 : 1 / 2 < y) (h1 : y ≤ 1)
    (hB : (3 * y - 2) / y * (-Real.log y) ≤ B) :
    Phi y ≤ B + 1 - 37 / 100 - (2 * y - 1) / y - 37 / 100 * (1 / (2 * y - 1) - 1 / y) +
      37 / 100 * (1 - y) + (1 - y) / y / (11 / 25) * (63 / 10000) +
      ((1 - y) / y + 11 / 25 * (1 - y)) ^ 2 *
        (13863 / 10000 + (1 + 1 / (11 / 25 * y)) / 4 - 1) - 3 / 2 * ((1 - y) / y) ^ 2 -
      11 / 25 * (1 - y) * ((1 - y) / y) := by
  have hy : 0 < y := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  have e : -(1 - 2 * ((1 - y) / y)) * Real.log y = (3 * y - 2) / y * (-Real.log y) := by
    field_simp
    ring
  have k1 := mul_le_mul_of_nonneg_left kap_le.2
    (show 0 ≤ (1 - y) / y / (11 / 25) by positivity)
  have k2 := mul_le_mul_of_nonneg_left
    (log_four (S := 1 / (11 / 25 * y)) (by positivity))
    (sq_nonneg ((1 - y) / y + 11 / 25 * (1 - y)))
  unfold Phi
  rw [e]
  unfold mu dd
  linarith

theorem maj_hi {y : ℝ} (h0 : 2 / 3 ≤ y) (h1 : y ≤ 1) :
    Phi y ≤ (16938306 * y ^ 7 - 27726853 * y ^ 6 - 1363663568 * y ^ 5 + 2102264671 * y ^ 4 -
      521204631 * y ^ 3 - 596991675 * y ^ 2 + 392196250 * y - 78125000) /
      (68750000 * y ^ 3 * (y + 2) * (2 * y - 1)) := by
  have hy : 0 < y := by linarith
  have h2 : 0 ≤ 3 * y - 2 := by linarith
  have h3 : 2 * y - 1 ≠ 0 := by linarith
  have h4 : y + 2 ≠ 0 := by linarith
  have e : (1 / y - 1) * (1 / y + 5) / (4 / y + 2) =
      (1 - y) * (1 + 5 * y) / (2 * y * (y + 2)) := by
    have h5 : 4 / y + 2 ≠ 0 := by positivity
    rw [div_eq_div_iff h5 (by positivity)]
    field_simp
    ring
  have hl := log_hi hy h1
  rw [e] at hl
  refine (p8_phi (by linarith) h1 (mul_le_mul_of_nonneg_left hl (by positivity))).trans
    (le_of_eq ?_)
  generalize hu : 2 * y - 1 = u at h3 ⊢
  field_simp
  subst hu
  ring

theorem maj_lo {y : ℝ} (h0 : 1 / 2 < y) (h1 : y ≤ 2 / 3) :
    Phi y ≤ (16938306 * y ^ 7 - 44665159 * y ^ 6 - 1095810103 * y ^ 5 + 2070846309 * y ^ 4 -
      1151257578 * y ^ 3 + 49943850 * y ^ 2 + 142191875 * y - 39062500) /
      (68750000 * y ^ 3 * (y + 1) * (2 * y - 1)) := by
  have hy : 0 < y := by linarith
  have h3 : 2 * y - 1 ≠ 0 := by linarith
  have h4 : 1 + y ≠ 0 := by linarith
  have h5 : y + 1 ≠ 0 := by linarith
  have h2 : (3 * y - 2) / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
  refine (p8_phi h0 (by linarith)
    (mul_le_mul_of_nonpos_left (log_lo hy (by linarith)) h2)).trans (le_of_eq ?_)
  rw [show 1 + y = y + 1 by ring]
  generalize hu : 2 * y - 1 = u at h3 ⊢
  field_simp
  subst hu
  ring

theorem poly_hi {y : ℝ} (h0 : 2 / 3 ≤ y) (h1 : y ≤ 1) :
    16938306 * y ^ 7 - 27726853 * y ^ 6 - 1363663568 * y ^ 5 + 2102264671 * y ^ 4 -
      521204631 * y ^ 3 - 596991675 * y ^ 2 + 392196250 * y - 78125000 ≤ 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 3 * y - 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 3 - 3 * y := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by linarith
  have q0 : 0 ≤ q := by linarith
  have e : 729 * (16938306 * y ^ 7 - 27726853 * y ^ 6 - 1363663568 * y ^ 5 + 2102264671 * y ^ 4 -
      521204631 * y ^ 3 - 596991675 * y ^ 2 + 392196250 * y - 78125000) =
      -(55631812500 * p ^ 7 + 189566578125 * p ^ 6 * q + 231883385121 * p ^ 5 * q ^ 2 +
        1631454480 * p ^ 3 * q ^ 4 + 2733653098 * p * q ^ 6) -
      q ^ 3 * (108848785851 * p ^ 4 - 8118070611 * p ^ 2 * q ^ 2 + 1588657936 * q ^ 4) := by
    subst hp hq
    ring
  have a1 : 0 ≤ 55631812500 * p ^ 7 + 189566578125 * p ^ 6 * q + 231883385121 * p ^ 5 * q ^ 2 +
        1631454480 * p ^ 3 * q ^ 4 + 2733653098 * p * q ^ 6 := by positivity
  have a2 : 0 ≤ 108848785851 * p ^ 4 - 8118070611 * p ^ 2 * q ^ 2 + 1588657936 * q ^ 4 := by
    have b1 := sq_nonneg (4 * p ^ 2 - q ^ 2)
    have b2 : 0 ≤ p ^ 4 := by positivity
    have b3 : 0 ≤ q ^ 4 := by positivity
    have b4 : 0 ≤ p ^ 2 * q ^ 2 := by positivity
    linarith [show (4 * p ^ 2 - q ^ 2) ^ 2 = 16 * p ^ 4 - 8 * (p ^ 2 * q ^ 2) + q ^ 4 by ring]
  have a3 := mul_nonneg (pow_nonneg q0 3) a2
  linarith

theorem poly_lo {y : ℝ} (h0 : 1 / 2 ≤ y) (h1 : y ≤ 2 / 3) :
    16938306 * y ^ 7 - 44665159 * y ^ 6 - 1095810103 * y ^ 5 + 2070846309 * y ^ 4 -
      1151257578 * y ^ 3 + 49943850 * y ^ 2 + 142191875 * y - 39062500 ≤ 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 6 * y - 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 4 - 6 * y := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by linarith
  have q0 : 0 ≤ q := by linarith
  have e : 46656 * (16938306 * y ^ 7 - 44665159 * y ^ 6 - 1095810103 * y ^ 5 +
      2070846309 * y ^ 4 - 1151257578 * y ^ 3 + 49943850 * y ^ 2 + 142191875 * y - 39062500) =
      -(63546317440 * p ^ 7 + 607705284256 * p ^ 6 * q + 2392964725344 * p ^ 5 * q ^ 2 +
        4933646744976 * p ^ 4 * q ^ 3 + 5796267050340 * p ^ 3 * q ^ 4 +
        3928763057706 * p ^ 2 * q ^ 5 + 1439861420763 * p * q ^ 6 + 222527250000 * q ^ 7) := by
    subst hp hq
    ring
  have a1 : 0 ≤ 63546317440 * p ^ 7 + 607705284256 * p ^ 6 * q + 2392964725344 * p ^ 5 * q ^ 2 +
        4933646744976 * p ^ 4 * q ^ 3 + 5796267050340 * p ^ 3 * q ^ 4 +
        3928763057706 * p ^ 2 * q ^ 5 + 1439861420763 * p * q ^ 6 + 222527250000 * q ^ 7 := by
    positivity
  linarith

theorem Phi_nonpos {y : ℝ} (h0 : 1 / 2 < y) (h1 : y ≤ 1) : Phi y ≤ 0 := by
  rcases le_total y (2 / 3) with h | h
  · refine (maj_lo h0 h).trans (div_nonpos_of_nonpos_of_nonneg (poly_lo h0.le h) ?_)
    have h2 : 0 ≤ 2 * y - 1 := by linarith
    have h3 : 0 ≤ y := by linarith
    positivity
  · refine (maj_hi h h1).trans (div_nonpos_of_nonpos_of_nonneg (poly_hi h h1) ?_)
    have h2 : 0 ≤ 2 * y - 1 := by linarith
    have h3 : 0 ≤ y := by linarith
    positivity

end UP

namespace S7

theorem X0_aff (z s a θ m1 m2 : ℝ) :
    X0 z s a (θ * m1 + (1 - θ) * m2) = θ * X0 z s a m1 + (1 - θ) * X0 z s a m2 := by
  unfold X0; ring

theorem X0_nonneg {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm : 0 ≤ m)
    (hm0 : m * (1 + a + (z + s)) ≤ 2) : 0 ≤ X0 z s a m := by
  have hC : 0 < z + s := by linarith
  have hD : 0 < z + s - a := by linarith
  have hma : m * a ≤ 1 := by nlinarith
  have hm1 : m ≤ 1 := by nlinarith
  have h1 : z * m * a ^ 2 / (z + s - a) ≤ (2 - m) * s := by
    rw [div_le_iff₀ hD]
    have b1 : m * a * a ≤ s := by nlinarith
    have b2 : s ≤ (2 - m) * s := by nlinarith
    have b3 : m * a * a * z ≤ (2 - m) * s * z :=
      mul_le_mul_of_nonneg_right (b1.trans b2) (by linarith)
    have b4 : 0 ≤ (2 - m) * s * (s - a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have e : X0 z s a m = ((2 - m) * s - z * m * a ^ 2 / (z + s - a)) / (z + s) := by
    unfold X0
    field_simp
  rw [e]
  exact div_nonneg (by linarith) hC.le

theorem p9_J {w V : ℝ} {l : List (ℝ × ℝ)} (h : Ch w V l) (hw : 0 < w) (d ξ ξ' : ℝ) :
    J d V ξ' l = J d V ξ l + (ξ - ξ') * (Sq l + d * (V - 1)) := by
  have := C.J_shift h hw d ξ (ξ - ξ')
  rwa [sub_sub_cancel] at this

theorem p9_K {V d : ℝ} {l : List (ℝ × ℝ)} (h : Ch 1 V l) (hd : 0 ≤ d) :
    0 ≤ Sq l + d * (V - 1) ∧ Sq l + d * (V - 1) ≤ (1 + d) * V := by
  have h1 := C.Sq_le h le_rfl
  have h2 := C.one_le h
  have h3 : 0 ≤ d * (V - 1) := mul_nonneg hd (by linarith)
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- raising `X` -/
theorem raise_X {d z s a m X Y N : ℝ} {l : List (ℝ × ℝ)} (hd : 0 ≤ d) (hz : 1 ≤ z) (hN : 1 ≤ N)
    (hXY : X ≤ Y) (h : Ch 1 z l) :
    Hv d s a m X + N * J d z (X / (N * z)) l ≤ Hv d s a m Y + N * J d z (Y / (N * z)) l := by
  have hz0 : 0 < z := by linarith
  have hN0 : 0 < N := by linarith
  have hK := (p9_K h hd).2
  rw [p9_J h one_pos d (Y / (N * z)) (X / (N * z))]
  obtain ⟨K, hKd⟩ : ∃ K, K = Sq l + d * (z - 1) := ⟨_, rfl⟩
  rw [← hKd] at hK ⊢
  have e : N * ((Y / (N * z) - X / (N * z)) * K) = (Y - X) * (K / z) := by
    field_simp
  have h1 : K / z ≤ 1 + d := (div_le_iff₀ hz0).mpr hK
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hXY)
  unfold Hv
  rw [mul_add N, e]
  linarith

/-- raising `N` -/
theorem raise_N {d z s a m N N' : ℝ} {l : List (ℝ × ℝ)} (hd : dd ≤ d) (hz : 1 ≤ z) (ha : 0 ≤ a)
    (has : a ≤ s) (hm : 0 ≤ m) (hm0 : m * (1 + a + (z + s)) ≤ 2) (hN : 1 ≤ N) (hNN : N ≤ N')
    (hN2 : N' ≤ 2 - m) (hNz : N' ≤ z + X0 z s a m) (h : Ch 1 z l)
    (hc : Cap (1 / N) z (X0 z s a m / (N * z)) l) :
    ∃ l', Ch 1 z l' ∧ Cap (1 / N') z (X0 z s a m / (N' * z)) l' ∧
      Hv d s a m (X0 z s a m) / N + J d z (X0 z s a m / (N * z)) l ≤
        Hv d s a m (X0 z s a m) / N' + J d z (X0 z s a m / (N' * z)) l' := by
  have hX := X0_nonneg hz ha has hm hm0
  have hd0 : 0 ≤ d := le_trans (by norm_num [dd]) hd
  have hz0 : 0 < z := by linarith
  have hN0 : 0 < N := by linarith
  have hN0' : 0 < N' := by linarith
  have hee : 1 / N' ≤ 1 / N := one_div_le_one_div_of_le hN0 hNN
  have hS : ∀ M, 0 ≤ M → M < 1 → M ≤ z - 1 → 0 ≤ SS d z s a m M := fun M h0 h1 h2 =>
    L7.scalar hd h0 h1 (by linarith) ha has hm hm0
  unfold SS at hS
  unfold Hv
  obtain ⟨X, hXd⟩ : ∃ X, X = X0 z s a m := ⟨_, rfl⟩
  rw [← hXd] at hX hNz hc hS ⊢
  have e1 : X / (N * z) = X / (N' * z) + (1 / N - 1 / N') * X / z := by
    field_simp
    ring
  rw [e1] at hc ⊢
  obtain ⟨l', M, g1, g2, g3, g4, g5, g6⟩ := L6.clip (d := d) (e := 1 / N) (e' := 1 / N')
    (w := 1) (η := (1 / N - 1 / N') * X / z) (ξ := X / (N' * z)) hd0 h le_rfl
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hee) hX) hz0.le) (by positivity)
    (one_div_le_one_div_of_le hN0' (by linarith)) hee
    (by
      have e : 1 / N' - (1 / z - X / (N' * z) / 1) = (z + X - N') / (N' * z) := by
        field_simp
        ring
      have := div_nonneg (by linarith : 0 ≤ z + X - N') (mul_pos hN0' hz0).le
      linarith) hc
  refine ⟨l', g1, g2, ?_⟩
  have h1 := mul_nonneg (sub_nonneg.mpr hee) (hS M g3 g5 g4)
  have hM : 1 - M ≠ 0 := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = 1 / N - 1 / N' := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (1 + d) * X + m * (a + d * s) - 2 * d * (1 + s) := ⟨_, rfl⟩
  have e2 : H / N = H / N' + E * H := by
    rw [hE]
    ring
  have e3 : d * (E * X / z) * (z - 1) + 2 * d * (E * X / z) * M ^ 2 / (1 - M) - E * phi d M =
      E * (2 * d * (1 + s) - (1 + d / z) * X - m * (a + d * s) - M +
        2 * d * (1 + X / z) * M ^ 2 / (1 - M)) + E * H := by
    rw [hH]
    unfold phi
    field_simp
    ring
  rw [← hE] at g6 h1 ⊢
  rw [← hH, e2]
  linarith

theorem p9_nx {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm1 : m ≤ 1) :
    nx (z + s - a) (ut (z + s - a) a (m / (2 - m)) / (z + s - a)) (s - a, 1) =
      X0 z s a m / ((2 - m) * z) := by
  have h1 : z + s - a ≠ 0 := by linarith
  have h2 : z + s ≠ 0 := by linarith
  have h3 : 2 - m ≠ 0 := by linarith
  have h4 : z ≠ 0 := by linarith
  have h5 : z + s - a + a ≠ 0 := by linarith
  have h6 : z + s - a - (s - a) = z := by ring
  simp only [nx, ut, X0]
  rw [h6]
  rw [show z + s - a + a = z + s by ring]
  field_simp
  ring

/-- the recast at `a` -/
theorem recast {d z s a m : ℝ} (l : List (ℝ × ℝ)) (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    Hv d s a m (X0 z s a m) + (2 - m) * J d z (X0 z s a m / ((2 - m) * z)) l =
      (2 - m) * wA d (z + s - a) a (m / (2 - m)) ((s - a, 1) :: l) := by
  have h1 : z + s - a ≠ 0 := by linarith
  have h2 : z + s ≠ 0 := by linarith
  have h3 : 2 - m ≠ 0 := by linarith
  have h6 : z + s - a - (s - a) = z := by ring
  unfold wA
  simp only [J]
  rw [p9_nx hz ha has hm1, h6]
  obtain ⟨j, hj⟩ : ∃ j, j = J d z (X0 z s a m / ((2 - m) * z)) l := ⟨_, rfl⟩
  rw [← hj]
  simp only [Hv, ut, X0]
  rw [show z + s - a + a = z + s by ring]
  field_simp
  ring

/-- the loss in `u` -/
theorem p9_red {d z a t : ℝ} (hd : dd ≤ d) (hz : 1 ≤ z) (haz : z < a) (ht : 0 ≤ t)
    (ht0 : t * (z + 2 * a) ≤ 1) : (1 + d) * (ut z a t - ut z z t) ≤ (a - z) * (d - t) := by
  have hd' : 37 / 100 ≤ d := hd
  have h1 : z + a ≠ 0 := by linarith
  have h2 : z + z ≠ 0 := by linarith
  have e : (a - z) * (d - t) - (1 + d) * (ut z a t - ut z z t) =
      (a - z) * ((1 - t * (z + 2 * a)) * (2 * (z + a) * d - (1 + d)) +
        2 * (z + a) * (t * (d * (z + 2 * a) - 1))) / (2 * (z + a)) := by
    unfold ut
    field_simp
    ring
  have h3 : 0 ≤ 2 * (z + a) * d - (1 + d) := by nlinarith
  have h4 : 0 ≤ d * (z + 2 * a) - 1 := by nlinarith
  have h5 : 0 ≤ 1 - t * (z + 2 * a) := by linarith
  have h6 : 0 ≤ a - z := by linarith
  have h7 : 0 ≤ z + a := by linarith
  have : 0 ≤ (a - z) * (d - t) - (1 + d) * (ut z a t - ut z z t) := by
    rw [e]
    positivity
  linarith

/-- lowering `a` to `z`: for `z < a` there is a curve `l'` whose value at `a = z` is at least as large -/
theorem reduce {d z a t : ℝ} {l : List (ℝ × ℝ)} (hd : dd ≤ d) (hz : 1 ≤ z) (haz : z < a)
    (ht : 0 ≤ t) (ht0 : t * (z + 2 * a) ≤ 1) (h : Ch 1 z l)
    (hc : Cap ((1 + t) / 2) z (ut z a t / z) l ∨ ∀ c ∈ l, c.2 = 1) :
    ∃ l', Ch 1 z l' ∧ (Cap ((1 + t) / 2) z (ut z z t / z) l' ∨ ∀ c ∈ l', c.2 = 1) ∧
      wA d z a t l ≤ wA d z z t l' := by
  have hd' : 37 / 100 ≤ d := hd
  have hd0 : 0 ≤ d := by linarith
  have hz0 : 0 < z := by linarith
  have hred := p9_red hd hz haz ht ht0
  have hK := p9_K h hd0
  have hdt : 0 ≤ (a - z) * (d - t) := mul_nonneg (by linarith) (by nlinarith)
  have key : ∀ l' : List (ℝ × ℝ), wA d z z t l' - wA d z a t l =
      (1 + d) * (ut z z t - ut z a t) + (a - z) * (d - t) +
        (J d z (ut z z t / z) l' - J d z (ut z a t / z) l) := by
    intro l'
    unfold wA
    ring
  have hJ := p9_J h one_pos d (ut z z t / z) (ut z a t / z)
  rcases le_or_gt (ut z a t) (ut z z t) with hu | hu
  · refine ⟨l, h, ?_, ?_⟩
    · rcases hc with hc | hc
      · exact Or.inl (C.cap_xi h one_pos hc (div_le_div_of_nonneg_right hu hz0.le))
      · exact Or.inr hc
    · have k := key l
      obtain ⟨K, hKd⟩ : ∃ K, K = Sq l + d * (z - 1) := ⟨_, rfl⟩
      rw [← hKd] at hK hJ
      have e : (ut z z t / z - ut z a t / z) * K = (ut z z t - ut z a t) * (K / z) := by ring
      have h1 : K / z ≤ 1 + d := (div_le_iff₀ hz0).mpr hK.2
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu)
      rw [e] at hJ
      linarith
  · have hη : 0 ≤ ut z a t / z - ut z z t / z := by
      rw [← sub_div]
      exact div_nonneg (by linarith) hz0.le
    rcases hc with hc | hc
    · have huz : ut z z t = (1 - t * z) / 2 := by
        unfold ut
        field_simp
        ring
      have htz : 0 ≤ 1 - t * z := by nlinarith
      have htz2 : t * z ≤ 1 := by linarith
      obtain ⟨l', M, g1, g2, g3, g4, g5, g6⟩ := L6.clip (d := d) (e := (1 + t) / 2)
        (e' := (1 + t) / 2) (w := 1) (η := ut z a t / z - ut z z t / z) (ξ := ut z z t / z)
        hd0 h le_rfl hη (by rw [huz]; positivity) (by linarith) le_rfl
        (by
          rw [huz]
          have e : (1 + t) / 2 - (1 / z - (1 - t * z) / 2 / z / 1) = (z - 1) / (2 * z) := by
            field_simp
            ring
          have := div_nonneg (by linarith : 0 ≤ z - 1) (by linarith : 0 ≤ 2 * z)
          linarith)
        (by rw [add_sub_cancel]; exact hc)
      rw [add_sub_cancel] at g6
      refine ⟨l', g1, Or.inl g2, ?_⟩
      have k := key l'
      have h1 : 0 ≤ d * (ut z a t / z - ut z z t / z) * (z - 1) :=
        mul_nonneg (mul_nonneg hd0 hη) (by linarith)
      have h2 : 0 ≤ 2 * d * (ut z a t / z - ut z z t / z) * M ^ 2 / (1 - M) :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (sq_nonneg M)) (by linarith)
      rw [sub_self, zero_mul] at g6
      linarith
    · refine ⟨l, h, Or.inr hc, ?_⟩
      have k := key l
      have := mul_nonneg hη hK.1
      linarith

/-- `w` is affine in `t` -/
theorem wA_aff {d z a : ℝ} {l : List (ℝ × ℝ)} (h : Ch 1 z l) (θ t0 : ℝ) :
    wA d z a (θ * t0) l = θ * wA d z a t0 l + (1 - θ) * wA d z a 0 l := by
  unfold wA
  rw [p9_J h one_pos d (ut z a 0 / z) (ut z a (θ * t0) / z),
    p9_J h one_pos d (ut z a 0 / z) (ut z a t0 / z)]
  unfold ut
  ring

/-- the cap at `t0` -/
theorem cap_t0 {z a t t0 : ℝ} {l : List (ℝ × ℝ)} (hz : 1 ≤ z) (ha : 0 ≤ a) (haz : a ≤ z)
    (hza : 1 < z + 2 * a) (ht : 0 ≤ t) (ht0 : t0 = 1 / (z + 2 * a)) (htt : t ≤ t0) (h : Ch 1 z l)
    (hc : Cap ((1 + t) / 2) z (ut z a t / z) l ∨ ∀ c ∈ l, c.2 = 1) :
    ut z a t0 = t0 * a ∧ Cap ((1 + t0) / 2) z (t0 * a / z) l := by
  have hz0 : 0 < z := by linarith
  have hw0 : z + 2 * a ≠ 0 := by linarith
  have hza0 : 0 < z + a := by linarith
  have hu : ut z a t0 = t0 * a := by
    rw [ht0]
    unfold ut
    field_simp
    ring
  refine ⟨hu, ?_⟩
  rcases hc with hc | hc
  · have e : ut z a t / z - t0 * a / z = (t0 - t) * (a ^ 2 / (z * (z + a))) := by
      rw [← hu]
      unfold ut
      field_simp
      ring
    have h1 : a ^ 2 / (z * (z + a)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos hz0 hza0)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr htt)
    have h3 : 0 ≤ (t0 - t) * (a ^ 2 / (z * (z + a))) :=
      mul_nonneg (sub_nonneg.mpr htt) (by positivity)
    have h4 := C.cap_shift (η := ut z a t / z - t0 * a / z) h le_rfl hc (by rw [e]; exact h3)
    rw [sub_sub_cancel] at h4
    exact C.cap_mono h4 (by linarith)
  · refine C.cap_ones hc ?_
    have e : (1 + t0) / 2 - (1 / z - t0 * a / z) =
        (z - 1) * (z + 2 * a) / (2 * z * (z + 2 * a)) := by
      rw [ht0]
      field_simp
      ring
    have : 0 ≤ (z - 1) * (z + 2 * a) / (2 * z * (z + 2 * a)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    linarith

/-- the end `t = 0`: the one-unit problem -/
theorem wA_zero {d z a : ℝ} {l : List (ℝ × ℝ)} (hd : dd ≤ d) (hz : 1 ≤ z) (ha : 0 ≤ a)
    (h : Ch 1 z l) : wA d z a 0 l ≤ 0 := by
  have hz0 : z ≠ 0 := by linarith
  have hV : 1 ≤ z + a := by linarith
  have hV0 : z + a ≠ 0 := by linarith
  have hs : z + a - a = z := by ring
  have hch : Ch 1 (z + a) ((a, 1) :: l) := ⟨ha, le_rfl, by
    show Ch 1 (z + a - a) l
    rw [hs]; exact h⟩
  have hnx : nx (z + a) 0 (a, 1) = ut z a 0 / z := by
    simp only [nx, ut]
    rw [hs]
    field_simp
    ring
  have hw : wA d z a 0 l = J d (z + a) 0 ((a, 1) :: l) - d := by
    simp only [J, wA]
    rw [hnx, hs]
    unfold ut
    field_simp
    ring
  obtain ⟨b1, _, b3, b4, _, b6, b7⟩ := PG.basic hch le_rfl 0
  obtain ⟨T1, T2⟩ := PG.T_int hch le_rfl 0
  obtain ⟨Q1, Q2⟩ := PG.Q_int hch le_rfl 0
  have hsp := C.J_split hch one_pos d 0
  have hX := C.Xe_ge hch 0
  have hp1 : 1 / (z + a) ≤ 1 := div_le_one_of_le₀ hV (by linarith)
  have hp0 : 0 < 1 / (z + a) := one_div_pos.mpr (by linarith)
  rw [hw]
  obtain ⟨P, hP⟩ : ∃ P, P = Pg (z + a) 0 ((a, 1) :: l) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Xe (z + a) 0 ((a, 1) :: l) := ⟨_, rfl⟩
  rw [← hP] at b1 b3 b4 b6 b7 T1 T2 Q1 Q2
  rw [← hb] at b6 T1 T2 Q1 Q2 hsp hX
  have hou : OU (1 / (z + a)) b P := ⟨hp0, hp1, by linarith, b1, b6, b3, b4, b7⟩
  have hfn := U.fn hou (UP.Phi_nonpos (by linarith) (by linarith)) hd
  have hI : ∫ x in (0 : ℝ)..b, ig d P x =
      (Real.log (z + a) - J 0 (z + a) 0 ((a, 1) :: l)) + d * (Tq ((a, 1) :: l) - b) := by
    unfold ig
    rw [intervalIntegral.integral_add Q1 ((T1.sub intervalIntegrable_const).const_mul d),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub T1 intervalIntegrable_const, T2, Q2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hI, one_div, Real.log_inv, neg_neg] at hfn
  rw [hsp, mul_zero, sub_zero]
  linarith

theorem wA_le (hr : 0 < rFam) {z a t : ℝ} {l : List (ℝ × ℝ)} (hz : 1 ≤ z) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ht0 : t * (z + 2 * a) ≤ 1) (h : Ch 1 z l)
    (hc : Cap ((1 + t) / 2) z (ut z a t / z) l ∨ ∀ c ∈ l, c.2 = 1) : wA dr z a t l ≤ 0 := by
  have main : ∀ {a : ℝ} {l : List (ℝ × ℝ)}, 0 ≤ a → a ≤ z → t * (z + 2 * a) ≤ 1 → Ch 1 z l →
      (Cap ((1 + t) / 2) z (ut z a t / z) l ∨ ∀ c ∈ l, c.2 = 1) → wA dr z a t l ≤ 0 := by
    intro a l ha haz ht0 h hc
    have hd := F.dr_ge hr
    have hd0 : (0 : ℝ) < dr := lt_of_lt_of_le (by norm_num [dd]) hd
    rcases le_or_gt (z + 2 * a) 1 with hb | hb
    · obtain rfl : a = 0 := by linarith
      obtain rfl : z = 1 := by linarith
      have : wA dr 1 0 t l = -(dr * (1 + t)) := by
        unfold wA ut; rw [C.J_one h]; ring
      rw [this]; nlinarith
    · have hp : 0 < z + 2 * a := by linarith
      have htt : t ≤ 1 / (z + 2 * a) := (le_div_iff₀ hp).2 ht0
      obtain ⟨hu, hcap⟩ := cap_t0 hz ha haz hb ht rfl htt h hc
      have h1 := F.member_wA hr hz ha hb rfl h hcap
      have h0 := wA_zero hd hz ha h
      have e := wA_aff (d := dr) (a := a) h (t * (z + 2 * a)) (1 / (z + 2 * a))
      rw [show t * (z + 2 * a) * (1 / (z + 2 * a)) = t by field_simp] at e
      rw [e]
      have : 0 ≤ t * (z + 2 * a) := by positivity
      nlinarith
  rcases le_or_gt a z with haz | haz
  · exact main ha haz ht0 h hc
  · obtain ⟨l', h', hc', hle⟩ := reduce (F.dr_ge hr) hz haz ht ht0 h hc
    exact hle.trans (main (by linarith) le_rfl (by nlinarith) h' hc')

/-- the inner `ξ` of the recast; `u` is `ut` at `t = m/(2-m)` -/
theorem p9_nx' {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm1 : m ≤ 1) :
    nx (z + s - a) (ut (z + s - a) a (m / (2 - m)) / (z + s - a)) (s - a, 1) =
      X0 z s a m / ((2 - m) * z) := by
  have h1 : z + s - a ≠ 0 := by linarith
  have h2 : z + s ≠ 0 := by linarith
  have h3 : 2 - m ≠ 0 := by linarith
  have h4 : z ≠ 0 := by linarith
  have h6 : z + s - a - (s - a) = z := by ring
  simp only [nx, ut, X0]
  rw [h6]
  rw [show z + s - a + a = z + s by ring]
  field_simp
  ring

/-- the claim for curves with the cap `1/(2-m)`, or `z = 1`, or all slopes equal to 1 -/
theorem caseA (hr : 0 < rFam) {z s a m : ℝ} {l : List (ℝ × ℝ)} (hz : 1 ≤ z) (ha : 0 ≤ a)
    (has : a ≤ s) (hm : 0 ≤ m) (hm0 : m * (1 + a + (z + s)) ≤ 2) (h : Ch 1 z l)
    (hc : z = 1 ∨ Cap (1 / (2 - m)) z (X0 z s a m / ((2 - m) * z)) l ∨ ∀ c ∈ l, c.2 = 1) :
    Hv dr s a m (X0 z s a m) + (2 - m) * J dr z (X0 z s a m / ((2 - m) * z)) l ≤ 0 := by
  have hm1 : m ≤ 1 := by nlinarith
  have h2m : 0 < 2 - m := by linarith
  have h6 : z + s - a - (s - a) = z := by ring
  have ht : 0 ≤ m / (2 - m) := div_nonneg hm h2m.le
  have ht0 : m / (2 - m) * (z + s - a + 2 * a) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one h2m]
    linarith
  have core : ∀ l : List (ℝ × ℝ), Ch 1 z l →
      (Cap ((1 + m / (2 - m)) / 2) (z + s - a)
        (ut (z + s - a) a (m / (2 - m)) / (z + s - a)) ((s - a, 1) :: l) ∨
        ∀ c ∈ (s - a, (1 : ℝ)) :: l, c.2 = 1) →
      Hv dr s a m (X0 z s a m) + (2 - m) * J dr z (X0 z s a m / ((2 - m) * z)) l ≤ 0 := by
    intro l h hc
    rw [recast l hz ha has hm hm1]
    refine mul_nonpos_of_nonneg_of_nonpos h2m.le
      (wA_le hr (by linarith) ha ht ht0 ⟨by linarith, le_rfl, ?_⟩ hc)
    show Ch 1 (z + s - a - (s - a)) l
    rw [h6]
    exact h
  have ones : ∀ l : List (ℝ × ℝ), (∀ c ∈ l, c.2 = 1) → ∀ c ∈ (s - a, (1 : ℝ)) :: l, c.2 = 1 := by
    intro l h c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact h c hc
  by_cases hz1 : z = 1
  · have h0 := core [] hz1 (Or.inr (ones [] (fun c hc => absurd hc List.not_mem_nil)))
    have e : J dr z (X0 z s a m / ((2 - m) * z)) l = J dr z (X0 z s a m / ((2 - m) * z)) [] := by
      subst hz1
      exact C.J_one h _ _
    rw [e]
    exact h0
  · rcases hc with hc | hc | hc
    · exact absurd hc hz1
    · refine core l h (Or.inl ?_)
      have hX := X0_nonneg hz ha has hm hm0
      have he : (1 + m / (2 - m)) / 2 = 1 / (2 - m) := by
        field_simp
        ring
      have hnx := p9_nx' hz ha has hm1
      have h1 := C.cap_first h hc (lt_of_le_of_ne hz (Ne.symm hz1))
        (div_nonneg hX (mul_pos h2m (by linarith)).le)
      rw [he]
      refine ⟨?_, ?_⟩
      · rw [← hnx] at h1
        simp only [nx] at h1
        rw [h6] at h1
        show 1 / (z + s - a) - ut (z + s - a) a (m / (2 - m)) / (z + s - a) / 1 ≤ 1 / (2 - m)
        rw [div_one]
        linarith
      · show Cap (1 / (2 - m)) (z + s - a - (s - a)) (nx (z + s - a)
          (ut (z + s - a) a (m / (2 - m)) / (z + s - a)) (s - a, 1)) l
        rw [hnx, h6]
        exact hc
    · exact core l h (Or.inr (ones l hc))

/-- `z + X_0(m) + m - 2 ≥ 0` at the largest level `m0 = 2/(1+a+z+s)` -/
theorem gam_m0 {z s a : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) :
    0 ≤ z + X0 z s a (2 / (1 + a + (z + s))) + 2 / (1 + a + (z + s)) - 2 := by
  obtain ⟨l, rfl⟩ : ∃ l, s = a + l := ⟨s - a, by ring⟩
  have hl : 0 ≤ l := by linarith
  have hz0 : 0 < z := by linarith
  have h1 : 0 ≤ z + l - 1 := by linarith
  have e : z + X0 z (a + l) a (2 / (1 + a + (z + (a + l)))) + 2 / (1 + a + (z + (a + l))) - 2 =
      z * (z + l - 1) * (z + l + 2 * a) / ((z + l) * (1 + z + l + 2 * a)) := by
    unfold X0
    rw [show z + (a + l) - a = z + l by ring,
      show 1 + a + (z + (a + l)) = 1 + z + l + 2 * a by ring]
    have h2 : z + (a + l) ≠ 0 := by positivity
    have h3 : z + l ≠ 0 := by positivity
    have h4 : 1 + z + l + 2 * a ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  positivity

/-- `Y(0) ≤ 0` if `z + X_0(0) < 2` -/
theorem Y_zero {d z s a : ℝ} (hd : dd ≤ d) (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s)
    (hg : z + X0 z s a 0 - 2 < 0) : Yb d z s a 0 ≤ 0 := by
  have hs : 0 ≤ s := ha.trans has
  have hC : 0 < z + s := by linarith
  have hd3 : 0 ≤ d - 1 / 3 := by unfold dd at hd; linarith
  have eX : X0 z s a 0 = 2 * s / (z + s) := by unfold X0; ring
  have hX0 : 0 ≤ 2 * s / (z + s) := by positivity
  have hX1 : 2 * s / (z + s) ≤ 2 * s := div_le_self (by linarith) (by linarith)
  rw [eX] at hg
  have hC2 : z + s < 2 := by
    have e : z + 2 * s / (z + s) - 2 = (z + s - 2) * z / (z + s) := by
      field_simp
      ring
    rw [e] at hg
    by_contra h
    have : 0 ≤ (z + s - 2) * z / (z + s) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hC.le
    linarith
  have e : Yb d z s a 0 =
      (2 - (z + s)) * (2 * (z + s) - 4 - 3 * (z - 1) + (z - 1) ^ 2) / (3 * (z + s)) -
      (d - 1 / 3) * (2 * (1 + s) + (z - 1) ^ 2 + (z - 1) * (2 * s / (z + s)) -
        2 * s / (z + s)) := by
    unfold Yb Hv
    rw [eX]
    field_simp
    ring
  have h1 : (2 - (z + s)) * (2 * (z + s) - 4 - 3 * (z - 1) + (z - 1) ^ 2) / (3 * (z + s)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)) (by linarith)
  have h2 : 0 ≤ (z - 1) * (2 * s / (z + s)) := mul_nonneg (by linarith) hX0
  have h3 := mul_nonneg hd3 (show 0 ≤ 2 * (1 + s) + (z - 1) ^ 2 + (z - 1) * (2 * s / (z + s)) -
        2 * s / (z + s) by linarith [sq_nonneg (z - 1)])
  rw [e]
  linarith

/-- `Y(m) ≤ 0` if `z + X_0(m) + m = 2`, by `caseA` -/
theorem Y_root (hr : 0 < rFam) {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm : 0 ≤ m)
    (hm0 : m * (1 + a + (z + s)) ≤ 2) (hg : z + X0 z s a m + m - 2 = 0) : Yb dr z s a m ≤ 0 := by
  have hX := X0_nonneg hz ha has hm hm0
  have hch : Ch 1 z [(z - 1, 1)] := ⟨by linarith, le_rfl, by
    show z - (z - 1) = 1
    ring⟩
  have h1 := caseA hr hz ha has hm hm0 hch (Or.inr (Or.inr (fun c hc => by
    rw [List.mem_singleton.mp hc])))
  unfold Yb
  simp only [J] at h1
  obtain ⟨X, hXd⟩ : ∃ X, X = X0 z s a m := ⟨_, rfl⟩
  rw [← hXd] at h1 hg hX ⊢
  have hN : 2 - m = z + X := by linarith
  have hz0 : z ≠ 0 := by linarith
  have hN0 : z + X ≠ 0 := by linarith
  have hI : 1 / z - X / ((z + X) * z) / 1 = 1 / (z + X) := by
    field_simp
    ring
  rw [hN, hI] at h1
  have e : (z + X) * ((z - 1) * (1 / (z + X) + dr * 1 * (1 / (z + X) - 1)) + 0) =
      (z - 1) * (1 - dr * (X + (z - 1))) := by
    field_simp
    ring
  rw [e] at h1
  exact h1

theorem p9_Yaff (d z s a θ m1 : ℝ) :
    Yb d z s a (θ * m1) = θ * Yb d z s a m1 + (1 - θ) * Yb d z s a 0 := by
  have h := X0_aff z s a θ m1 0
  rw [mul_zero, add_zero] at h
  unfold Yb Hv
  rw [h]
  ring

theorem Y_neg (hr : 0 < rFam) {z s a m : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) (has : a ≤ s) (hm : 0 ≤ m)
    (hm0 : m * (1 + a + (z + s)) ≤ 2) (hg : z + X0 z s a m + m - 2 < 0) : Yb dr z s a m ≤ 0 := by
  have hC : 0 < 1 + a + (z + s) := by linarith
  have hG := gam_m0 hz ha has
  obtain ⟨M, hM⟩ : ∃ M, M = 2 / (1 + a + (z + s)) := ⟨_, rfl⟩
  rw [← hM] at hG
  have hMC : M * (1 + a + (z + s)) = 2 := by
    rw [hM]
    exact div_mul_cancel₀ _ hC.ne'
  have hmM : m ≤ M := by
    rw [hM]
    exact (le_div_iff₀ hC).mpr hm0
  obtain ⟨g0, h0⟩ : ∃ g, g = z + X0 z s a m + m - 2 := ⟨_, rfl⟩
  obtain ⟨g1, h1⟩ : ∃ g, g = z + X0 z s a M + M - 2 := ⟨_, rfl⟩
  rw [← h0] at hg
  rw [← h1] at hG
  have hD : 0 < g1 - g0 := by linarith
  obtain ⟨lam, hl⟩ : ∃ x, x = g1 / (g1 - g0) := ⟨_, rfl⟩
  have hl0 : 0 ≤ lam := by
    rw [hl]
    exact div_nonneg hG hD.le
  have hl1 : lam < 1 := by
    rw [hl, div_lt_one hD]
    linarith
  have hlg : lam * g0 + (1 - lam) * g1 = 0 := by
    rw [hl]
    field_simp
    ring
  -- the root `m1`
  obtain ⟨m1, hm1⟩ : ∃ x, x = lam * m + (1 - lam) * M := ⟨_, rfl⟩
  have hX := X0_aff z s a lam m M
  rw [← hm1] at hX
  have hroot : z + X0 z s a m1 + m1 - 2 = 0 := by
    rw [hX, hm1]
    rw [h0, h1] at hlg
    linarith
  have hmm1 : m ≤ m1 := by
    rw [hm1]
    have := mul_nonneg (by linarith : 0 ≤ 1 - lam) (by linarith : 0 ≤ M - m)
    linarith
  have hm1M : m1 ≤ M := by
    rw [hm1]
    have := mul_nonneg hl0 (by linarith : 0 ≤ M - m)
    linarith
  have hne : m ≠ m1 := by
    intro hcon
    rw [← hcon, ← h0] at hroot
    linarith
  have hlt : m < m1 := lt_of_le_of_ne hmm1 hne
  have hm1p : 0 < m1 := by linarith
  have hY1 := Y_root hr hz ha has hm1p.le (by
    rw [← hMC]
    exact mul_le_mul_of_nonneg_right hm1M hC.le) hroot
  obtain ⟨θ, hθ⟩ : ∃ x, x = m / m1 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hm hm1p.le
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hm1p]
    exact hlt
  have hθm : θ * m1 = m := by
    rw [hθ]
    exact div_mul_cancel₀ _ hm1p.ne'
  have hX2 := X0_aff z s a θ m1 0
  rw [mul_zero, add_zero, hθm] at hX2
  have hg00 : z + X0 z s a 0 - 2 < 0 := by
    have e : (1 - θ) * (z + X0 z s a 0 - 2) = g0 - θ * (z + X0 z s a m1 + m1 - 2) := by
      rw [h0, hX2]
      linear_combination hθm
    rw [hroot, mul_zero, sub_zero] at e
    by_contra hcon
    have := mul_nonneg (by linarith : 0 ≤ 1 - θ) (le_of_not_gt hcon)
    linarith
  have hY0 := Y_zero (F.dr_ge hr) hz ha has hg00
  have hY := p9_Yaff dr z s a θ m1
  rw [hθm] at hY
  rw [hY]
  have k1 := mul_nonpos_of_nonneg_of_nonpos hθ0 hY1
  have k2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - θ) hY0
  linarith

end S7

namespace H

theorem p10_ha {C m : ℝ} : ∀ {l : List (ℝ × ℝ × ℝ)} {x A G : ℝ}, HOK C m x A G l →
    G = ha l ∧ 0 ≤ ha l ∧ ha l ≤ hS l := by
  intro l
  induction l with
  | nil => intro x A G h; simp only [HOK] at h; subst h; simp [ha, hS]
  | cons c l ih =>
    intro x A G h
    simp only [HOK] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨e, i1, i2⟩ := ih h6
    simp only [ha, hS, List.map_cons, List.sum_cons] at e i1 i2 ⊢
    have := mul_nonneg h1 h3
    have := mul_le_mul_of_nonneg_left h4 h1
    refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem basics {C m x A G : ℝ} {l : List (ℝ × ℝ × ℝ)} (h : HOK C m x A G l) (hm : 0 ≤ m) :
    G = ha l ∧ 0 ≤ ha l ∧ ha l ≤ hS l ∧ 0 ≤ hX l := by
  obtain ⟨e, i1, i2⟩ := p10_ha h
  refine ⟨e, i1, i2, ?_⟩
  clear e i1 i2
  induction l generalizing x A G with
  | nil => simp [hX]
  | cons c l ih =>
    simp only [HOK] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have := ih h6
    simp only [hX, List.map_cons, List.sum_cons] at this ⊢
    have := mul_nonneg h1 (hm.trans h2)
    linarith

theorem p10_hS_nonneg {C m x A G : ℝ} {l : List (ℝ × ℝ × ℝ)} (h : HOK C m x A G l) :
    0 ≤ hS l := (p10_ha h).2.1.trans (p10_ha h).2.2

theorem p10_cell {C m x A G w F h : ℝ} (hC : 0 < C) (h1 : 0 < C - x) (h2 : 0 < C - (x + w))
    (hw : 0 ≤ w) (hl : F * (C - x) + A + m * (1 + G) + h * (m * x) ≤ 2) :
    (A + w * F) / (C - (x + w)) ≤ A / (C - x) + (2 - m) * (1 / (C - (x + w)) - 1 / (C - x)) -
      m * (h * (psi C (x + w) - psi C x) + G * (1 / C - 1 / (C - x)) -
        (G - w * h) * (1 / C - 1 / (C - (x + w)))) := by
  have h3 : C - x ≠ 0 := h1.ne'
  have h4 : C - (x + w) ≠ 0 := h2.ne'
  have h5 : C ≠ 0 := hC.ne'
  have key : A / (C - x) + (2 - m) * (1 / (C - (x + w)) - 1 / (C - x)) -
      m * (h * (psi C (x + w) - psi C x) + G * (1 / C - 1 / (C - x)) -
        (G - w * h) * (1 / C - 1 / (C - (x + w)))) - (A + w * F) / (C - (x + w)) =
      (2 - (F * (C - x) + A + m * (1 + G) + h * (m * x))) * (w / ((C - x) * (C - (x + w)))) := by
    unfold psi
    field_simp
    ring
  have : 0 ≤ (2 - (F * (C - x) + A + m * (1 + G) + h * (m * x))) *
      (w / ((C - x) * (C - (x + w)))) :=
    mul_nonneg (by linarith) (div_nonneg hw (mul_pos h1 h2).le)
  linarith

theorem head_sum {C m x A G : ℝ} {l : List (ℝ × ℝ × ℝ)} (h : HOK C m x A G l) (hC : 0 < C)
    (hx : x + hS l < C) :
    (A + hX l) / (C - (x + hS l)) ≤ A / (C - x) + (2 - m) * (1 / (C - (x + hS l)) - 1 / (C - x)) -
      m * (hP C x l + G * (1 / C - 1 / (C - x))) := by
  induction l generalizing x A G with
  | nil =>
    simp only [HOK] at h
    subst h
    simp only [hX, hS, hP, List.map_nil, List.sum_nil, add_zero, sub_self, mul_zero, zero_mul,
      sub_zero, le_refl]
  | cons c l ih =>
    simp only [HOK] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hs := p10_hS_nonneg h6
    have es : hS (c :: l) = c.1 + hS l := by simp only [hS, List.map_cons, List.sum_cons]
    have eX : hX (c :: l) = c.1 * c.2.1 + hX l := by simp only [hX, List.map_cons, List.sum_cons]
    rw [es, ← add_assoc] at hx ⊢
    rw [eX, ← add_assoc]
    have i := ih h6 hx
    have j := p10_cell hC (by linarith) (by linarith) h1 h5
    simp only [hP]
    linarith

theorem p10_psi {C x y : ℝ} (hC : 0 < C) (hx : x < C) (hy : y < C) :
    psi C y - psi C x = (y - x) * (C / ((C - x) * (C - y)) - 1 / C) := by
  have h3 : C - x ≠ 0 := (sub_pos.2 hx).ne'
  have h4 : C - y ≠ 0 := (sub_pos.2 hy).ne'
  have h5 : C ≠ 0 := hC.ne'
  unfold psi
  field_simp
  ring

/-- `ψ' a` -/
def p10_b (C a : ℝ) : ℝ := C / ((C - a) * (C - a)) - 1 / C

theorem p10_lo {C a x y : ℝ} (hC : 0 < C) (ha : a < C) (hxy : x ≤ y) (hy : y ≤ a) :
    psi C y - psi C x ≤ p10_b C a * (y - x) := by
  rw [p10_psi hC (by linarith) (by linarith), mul_comm, p10_b]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (by linarith)
  exact div_le_div_of_nonneg_left hC.le (mul_pos (by linarith) (by linarith))
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

theorem p10_hi {C a x y : ℝ} (hC : 0 < C) (hyC : y < C) (hxy : x ≤ y) (hx : a ≤ x) :
    p10_b C a * (y - x) ≤ psi C y - psi C x := by
  rw [p10_psi hC (by linarith) (by linarith), mul_comm, p10_b]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by linarith)
  exact div_le_div_of_nonneg_left hC.le (mul_pos (by linarith) (by linarith))
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

/-- `ψ - ψ'(a) ·`, frozen after `a` -/
def p10_k (C a x : ℝ) : ℝ := psi C (min x a) - p10_b C a * min x a

theorem p10_step {C a x y h : ℝ} (hC : 0 < C) (haC : a < C) (hyC : y < C) (hxy : x ≤ y)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    p10_k C a y - p10_k C a x ≤ h * (psi C y - psi C x) - p10_b C a * ((y - x) * h) := by
  unfold p10_k
  rcases le_total y a with hy | hy
  · rw [min_eq_left hy, min_eq_left (hxy.trans hy)]
    have := p10_lo hC haC hxy hy
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 this)]
  · rcases le_total x a with hx | hx
    · rw [min_eq_right hy, min_eq_left hx]
      have i := p10_lo hC haC hx le_rfl
      have j := p10_hi hC hyC hy le_rfl
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 i), mul_nonneg h0 (sub_nonneg.2 j)]
    · rw [min_eq_right hy, min_eq_right hx]
      have j := p10_hi hC hyC hxy hx
      nlinarith [mul_nonneg h0 (sub_nonneg.2 j)]

theorem p10_jen {C m a : ℝ} (hC : 0 < C) (haC : a < C) : ∀ {l : List (ℝ × ℝ × ℝ)} {x A G : ℝ},
    HOK C m x A G l → x + hS l < C →
    p10_k C a (x + hS l) - p10_k C a x ≤ hP C x l - p10_b C a * ha l := by
  intro l
  induction l with
  | nil =>
    intro x A G h hx
    simp only [hS, ha, hP, List.map_nil, List.sum_nil, add_zero, sub_self, mul_zero, le_refl]
  | cons c l ih =>
    intro x A G h hx
    simp only [HOK] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hs := p10_hS_nonneg h6
    have es : hS (c :: l) = c.1 + hS l := by simp only [hS, List.map_cons, List.sum_cons]
    have ea : ha (c :: l) = c.1 * c.2.2 + ha l := by simp only [ha, List.map_cons, List.sum_cons]
    rw [es, ← add_assoc] at hx ⊢
    rw [ea]
    have i := ih h6 hx
    have j := p10_step (a := a) (x := x) (y := x + c.1) hC haC (by linarith) (by linarith) h3 h4
    rw [add_sub_cancel_left] at j
    simp only [hP]
    linarith

theorem jensen {C m A G : ℝ} {l : List (ℝ × ℝ × ℝ)} (h : HOK C m 0 A G l) (hC : 0 < C)
    (hx : hS l < C) : psi C (ha l) ≤ hP C 0 l := by
  obtain ⟨-, a0, as⟩ := p10_ha h
  have j := p10_jen (a := ha l) hC (lt_of_le_of_lt as hx) h (by linarith)
  have e : psi C 0 = 0 := by unfold psi; simp
  unfold p10_k at j
  rw [zero_add, min_eq_right as, min_eq_left a0, e] at j
  linarith

/-- the bound for the first seller's area -/
theorem X_le {z m : ℝ} {l : List (ℝ × ℝ × ℝ)} (hz : 1 ≤ z) (hm : 0 ≤ m)
    (h : HOK (z + hS l) m 0 0 (ha l) l) : hX l ≤ X0 z (hS l) (ha l) m := by
  obtain ⟨-, a0, as⟩ := p10_ha h
  have hz0 : 0 < z := by linarith
  have hC : 0 < z + hS l := by linarith
  have h1 := head_sum h hC (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (jensen h hC (by linarith)) hm
  have e : z + hS l - (0 + hS l) = z := by ring
  rw [e, zero_add, zero_div, sub_zero, sub_self, mul_zero, add_zero, zero_add,
    div_le_iff₀ hz0] at h1
  have h3 := mul_le_mul_of_nonneg_right h2 hz0.le
  have h4 : z + hS l ≠ 0 := hC.ne'
  have h5 : z + hS l - ha l ≠ 0 := by
    have : 0 < z + hS l - ha l := by linarith
    exact this.ne'
  have e2 : X0 z (hS l) (ha l) m = (2 - m) * (1 / z - 1 / (z + hS l)) * z -
      m * psi (z + hS l) (ha l) * z := by
    unfold X0 psi
    have := hz0.ne'
    field_simp
    ring
  rw [e2]
  linarith

end H

namespace B

theorem p10_nA_succ (w F : ℕ → ℝ) (j : ℕ) : nA w F (j + 1) = nA w F j + w j * F j := by
  simp only [nA, sum_range_succ]

theorem p10_nL_succ {n j : ℕ} (w H : ℕ → ℝ) (h : j < n) :
    nL n w H (j + 1) = nL n w H j - w j * H j := by
  simp only [nL, sum_eq_sum_Ico_succ_bot h]
  ring

theorem p10_nL_split {n s j : ℕ} {w H1 : ℕ → ℝ} (hj : j ≤ s) (hs : s ≤ n)
    (h1 : ∀ i, i < s → H1 i = 1) :
    nL n w H1 j = nL n w H1 s + ∑ i ∈ range s, w i - ∑ i ∈ range j, w i := by
  have e : ∑ i ∈ Ico j s, w i * H1 i = ∑ i ∈ Ico j s, w i :=
    sum_congr rfl fun i hi => by rw [h1 i (mem_Ico.1 hi).2, mul_one]
  simp only [nL]
  rw [← sum_Ico_consecutive _ hj hs, e, ← sum_range_add_sum_Ico w hj]
  ring

theorem p10_nL_zero {n j : ℕ} {w H2 : ℕ → ℝ} (h2 : ∀ i, j ≤ i → i < n → H2 i = 0) :
    nL n w H2 j = 1 := by
  have e : ∑ i ∈ Ico j n, w i * H2 i = 0 :=
    sum_eq_zero fun i hi => by rw [h2 i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2, mul_zero]
  simp only [nL, e, add_zero]

theorem p10_nL_tail {n s j : ℕ} {w H2 : ℕ → ℝ} (hj : j ≤ s) (hs : s ≤ n)
    (h2 : ∀ i, s ≤ i → i < n → H2 i = 0) :
    nL n w H2 j = 1 + ∑ i ∈ Ico j s, w i * H2 i := by
  have e := p10_nL_zero (w := w) h2
  simp only [nL] at e ⊢
  rw [← sum_Ico_consecutive _ hj hs]
  linarith

theorem p10_nA_const {j s : ℕ} {w F2 : ℕ → ℝ} {m : ℝ} (hj : j ≤ s)
    (hm : ∀ i, i < s → F2 i = m) : nA w F2 j = m * ∑ i ∈ range j, w i := by
  simp only [nA]
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [hm i (lt_of_lt_of_le (mem_range.1 hi) hj), mul_comm]

theorem p10_head {n s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {m : ℝ} (h : NAdm n w F1 F2 H1 H2)
    (hs : s ≤ n) (h1 : ∀ j, j < s → H1 j = 1) (h2 : ∀ j, s ≤ j → j < n → H2 j = 0)
    (hm : ∀ j, j < s → F2 j = m) (hl : ∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) :
    ∀ (k j : ℕ), j + k = s → ∃ l : List (ℝ × ℝ × ℝ),
      HOK (nL n w H1 s + ∑ i ∈ range s, w i) m (∑ i ∈ range j, w i) (nA w F1 j)
        (∑ i ∈ Ico j s, w i * H2 i) l ∧
      hS l = ∑ i ∈ Ico j s, w i ∧ hX l = ∑ i ∈ Ico j s, w i * F1 i ∧
      ha l = ∑ i ∈ Ico j s, w i * H2 i := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = s := by omega
    subst this
    refine ⟨[], ?_, ?_, ?_, ?_⟩ <;>
      simp only [HOK, hS, hX, ha, Ico_self, sum_empty, List.map_nil, List.sum_nil]
  | succ k ih =>
    intro j hj
    have hjs : j < s := by omega
    have hjn : j < n := by omega
    obtain ⟨l, i1, i2, i3, i4⟩ := ih (j + 1) (by omega)
    obtain ⟨hw, ⟨-, hF, -⟩, hH0, -, -⟩ := h.2 j hjn
    have hH := (h.2 j hjn).2.2
    refine ⟨(w j, F1 j, H2 j) :: l, ?_, ?_, ?_, ?_⟩
    · simp only [HOK]
      refine ⟨hw, by rw [← hm j hjs]; exact hF, hH.1, hH.2.1.trans hH.2.2, ?_, ?_⟩
      · have hL := hl j hjn
        simp only [nload] at hL
        rw [p10_nL_split hjs.le hs h1, h1 j hjs, hm j hjs, p10_nL_tail hjs.le hs h2,
          p10_nA_const hjs.le hm] at hL
        linarith
      · rw [sum_range_succ, p10_nA_succ] at i1
        rw [sum_eq_sum_Ico_succ_bot hjs, add_sub_cancel_left]
        exact i1
    · rw [sum_eq_sum_Ico_succ_bot hjs, ← i2]; simp only [hS, List.map_cons, List.sum_cons]
    · rw [sum_eq_sum_Ico_succ_bot hjs, ← i3]; simp only [hX, List.map_cons, List.sum_cons]
    · rw [sum_eq_sum_Ico_succ_bot hjs, ← i4]; simp only [ha, List.map_cons, List.sum_cons]

theorem head {n s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {m : ℝ} (h : NAdm n w F1 F2 H1 H2) (hs : s ≤ n)
    (h1 : ∀ j, j < s → H1 j = 1) (h2 : ∀ j, s ≤ j → j < n → H2 j = 0) (hm : ∀ j, j < s → F2 j = m)
    (hl : ∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) :
    ∃ l : List (ℝ × ℝ × ℝ), HOK (nL n w H1 s + hS l) m 0 0 (ha l) l ∧ hS l = ∑ j ∈ range s, w j ∧
      hX l = nA w F1 s ∧ ha l = nA w H2 s := by
  obtain ⟨l, i1, i2, i3, i4⟩ := p10_head h hs h1 h2 hm hl s 0 (Nat.zero_add s)
  rw [← i4] at i1
  rw [← range_eq_Ico] at i2 i3 i4
  rw [← i2] at i1
  simp only [nA, range_zero, sum_empty] at i1
  exact ⟨l, i1, i2, i3, i4⟩

theorem p10_div {a b H V A n F q : ℝ} (hH : 0 < H) (h : F * V + H * A + (2 - n) ≤ 2)
    (hq : q = 1 / H) (ha : a = F / H) (hb : b = n) : A + a * V ≤ b * q := by
  subst hq ha hb
  have e : b * (1 / H) - (A + F / H * V) = (2 - (F * V + H * A + (2 - b))) / H := by
    field_simp
    ring
  have : 0 ≤ (2 - (F * V + H * A + (2 - b))) / H := div_nonneg (by linarith) hH.le
  linarith

theorem p10_tail {n s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : NAdm n w F1 F2 H1 H2) (h2 : ∀ j, s ≤ j → j < n → H2 j = 0)
    (hl : ∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) :
    ∀ (i j : ℕ) (kp vp np : ℝ), j + i = n → s ≤ j →
      (∀ t, j ≤ t → t < n → kp * H1 t ≤ F1 t ∧ vp * H1 t ≤ 1 ∧ 2 - F2 t ≤ np) →
      ∃ l : List TC, TOK kp vp np (nL n w H1 j) (nA w F1 j) l ∧
        ∑ t ∈ Ico j n, nW d w F1 F2 H1 H2 t ≤ Jt d l := by
  intro i
  induction i with
  | zero =>
    intro j kp vp np hj hsj hp
    have : j = n := by omega
    subst this
    refine ⟨[], ?_, ?_⟩ <;> simp only [TOK, Jt, nL, Ico_self, sum_empty, add_zero, le_refl]
  | succ i ih =>
    intro j kp vp np hj hsj hp
    have hjn : j < n := by omega
    obtain ⟨hw, ⟨hF0, hF, hF1⟩, hH0, hH, hH1⟩ := h.2 j hjn
    rcases eq_or_lt_of_le (hH0.trans hH) with hz | hz
    · have z1 : ∀ t, j ≤ t → t < n → H1 t = 0 := fun t ht htn =>
        le_antisymm ((h.1 j t ht htn).2.2.1.trans hz.ge) ((h.2 t htn).2.2.1.trans (h.2 t htn).2.2.2.1)
      refine ⟨[], ?_, ?_⟩
      · simp only [TOK]; exact p10_nL_zero z1
      · simp only [Jt]
        refine sum_nonpos fun t ht => ?_
        obtain ⟨t1, t2⟩ := mem_Ico.1 ht
        obtain ⟨g1, ⟨g2, g3, g4⟩, -⟩ := h.2 t t2
        simp only [nW]
        rw [z1 t t1 t2, h2 t (hsj.trans t1) t2]
        have := mul_nonneg hd (mul_nonneg g1 (by linarith : (0 : ℝ) ≤ 2 - F1 t - F2 t))
        linarith
    · obtain ⟨p1, p2, p3⟩ := hp j le_rfl hjn
      have hne : H1 j ≠ 0 := hz.ne'
      obtain ⟨l, i1, i2⟩ := ih (j + 1) (F1 j / H1 j) (1 / H1 j) (2 - F2 j) (by omega) (by omega) (by
        intro t ht htn
        obtain ⟨g1, g2, g3, -⟩ := h.1 j t (by omega) htn
        have f0 : 0 ≤ F1 j := hF0.trans hF
        refine ⟨?_, ?_, by linarith⟩
        · rw [div_mul_eq_mul_div, div_le_iff₀ hz]
          exact mul_le_mul g1 g3 ((h.2 t htn).2.2.1.trans (h.2 t htn).2.2.2.1) (f0.trans g1)
        · rw [div_mul_eq_mul_div, div_le_iff₀ hz]
          linarith)
      refine ⟨⟨w j * H1 j, F1 j / H1 j, 1 / H1 j, 2 - F2 j⟩ :: l, ?_, ?_⟩
      · simp only [TOK]
        refine ⟨mul_nonneg hw hz.le, (le_div_iff₀ hz).2 p1, (le_div_iff₀ hz).2 p2, p3,
          div_le_div_of_nonneg_right hF1 hz.le, by linarith, ?_, ?_⟩
        · have hL := hl j hjn
          simp only [nload] at hL
          rw [h2 j hsj hjn, p10_nL_zero (fun t a b => h2 t (hsj.trans a) b)] at hL
          exact p10_div hz (by linarith) rfl rfl rfl
        · rw [p10_nL_succ w H1 hjn, p10_nA_succ] at i1
          have e : F1 j / H1 j * (w j * H1 j) = w j * F1 j := by field_simp
          rw [e]
          exact i1
      · rw [sum_eq_sum_Ico_succ_bot hjn]
        simp only [Jt]
        have e : nW d w F1 F2 H1 H2 j = w j * H1 j * (F1 j / H1 j / (1 / H1 j) +
            d * (F1 j / H1 j - (2 - F2 j) * (1 / H1 j))) := by
          simp only [nW]
          rw [h2 j hsj hjn]
          field_simp
          ring
        rw [e]
        linarith

theorem tail {n s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {m d : ℝ} (hd : 0 ≤ d) (h : NAdm n w F1 F2 H1 H2)
    (hs : s ≤ n) (h2 : ∀ j, s ≤ j → j < n → H2 j = 0) (hm : ∀ j, s ≤ j → j < n → m ≤ F2 j)
    (hl : ∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) :
    ∃ l : List TC, TOK 0 1 (2 - m) (nL n w H1 s) (nA w F1 s) l ∧
      ∑ j ∈ Ico s n, nW d w F1 F2 H1 H2 j ≤ Jt d l := by
  refine p10_tail hd h h2 hl (n - s) s 0 1 (2 - m) (by omega) le_rfl fun t ht htn => ?_
  obtain ⟨-, ⟨g2, g3, -⟩, -, -, g4⟩ := h.2 t htn
  have := hm t ht htn
  exact ⟨by rw [zero_mul]; exact g2.trans g3, by rw [one_mul]; exact g4, by linarith⟩

/-- the level `m` and `m ≤ m0` -/
theorem level {n s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {m' : ℝ} (h : NAdm n w F1 F2 H1 H2) (hs : s ≤ n)
    (h1 : ∀ j, j < s → H1 j = 1) (h2 : ∀ j, s ≤ j → j < n → H2 j = 0)
    (hm : ∀ j, j < s → F2 j = m') (hl : ∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) :
    ∃ m, 0 ≤ m ∧ (∀ j, j < s → F2 j = m) ∧ (∀ j, s ≤ j → j < n → m ≤ F2 j) ∧
      m * (1 + nA w H2 s + (nL n w H1 s + ∑ j ∈ range s, w j)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨0, le_rfl, fun j hj => ?_, fun j _ hj => ?_, by rw [zero_mul]; norm_num⟩ <;> omega
  · obtain ⟨-, ⟨g1, g2, -⟩, -⟩ := h.2 0 hn
    refine ⟨F2 0, g1, fun j hj => ?_, fun j _ hj => (h.1 0 j (Nat.zero_le j) hj).2.1, ?_⟩
    · rw [hm j hj, hm 0 (by omega)]
    · have hL := hl 0 hn
      simp only [nload] at hL
      have e1 := p10_nL_split (w := w) (Nat.zero_le s) hs h1
      have e2 := p10_nL_tail (w := w) (Nat.zero_le s) hs h2
      rw [← range_eq_Ico] at e2
      have e3 : ∀ F : ℕ → ℝ, nA w F 0 = 0 := fun F => by simp only [nA, range_zero, sum_empty]
      have e4 : 0 ≤ nL n w H1 0 := by
        simp only [nL]
        have : 0 ≤ ∑ j ∈ Ico 0 n, w j * H1 j := sum_nonneg fun j hj => by
          obtain ⟨a, -, b, c, -⟩ := h.2 j (mem_Ico.1 hj).2
          exact mul_nonneg a (b.trans c)
        linarith
      have e5 : nA w H2 s = ∑ i ∈ range s, w i * H2 i := rfl
      rw [e3, e3, e2, ← e5] at hL
      rw [range_zero, sum_empty, sub_zero] at e1
      rw [← e1]
      have := mul_le_mul_of_nonneg_right g2 e4
      linarith

/-- the head part as a sum over the cells before `s` -/
theorem head_W {s : ℕ} {w F1 F2 H1 H2 : ℕ → ℝ} {m d : ℝ} (h1 : ∀ j, j < s → H1 j = 1)
    (hm : ∀ j, j < s → F2 j = m) :
    ∑ j ∈ range s, nW d w F1 F2 H1 H2 j - 2 * d =
      Hv d (∑ j ∈ range s, w j) (nA w H2 s) m (nA w F1 s) := by
  have e : ∑ j ∈ range s, nW d w F1 F2 H1 H2 j = ∑ j ∈ range s,
      ((1 + d) * (w j * F1 j) + m * (w j * H2 j) - d * (2 - m) * w j) :=
    sum_congr rfl fun j hj => by
      simp only [nW]
      rw [h1 j (mem_range.1 hj), hm j (mem_range.1 hj)]
      ring
  rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  simp only [Hv, nA]
  ring

/-- extension by 0 -/
def p10_ex {n : ℕ} (f : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then f ⟨j, h⟩ else 0

theorem p10_ex_lt {n j : ℕ} (f : Fin n → ℝ) (h : j < n) : p10_ex f j = f ⟨j, h⟩ := dif_pos h

theorem p10_ex_val {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : p10_ex f j.val = f j := dif_pos j.2

theorem p10_cA {n : ℕ} (w F : Fin n → ℝ) (k : Fin n) :
    nA (p10_ex w) (p10_ex F) k.val = cA w F k := by
  have e : range k.val = (range n).filter (fun j => j < k.val) := by
    ext j
    have := k.2
    simp only [mem_range, mem_filter]
    omega
  simp only [nA, cA]
  rw [e, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun j => if j < k.val then p10_ex w j * p10_ex F j else 0) n]
  refine sum_congr rfl fun j _ => ?_
  simp only [p10_ex_val, Fin.lt_def]

theorem p10_cL {n : ℕ} (w H : Fin n → ℝ) (k : Fin n) :
    nL n (p10_ex w) (p10_ex H) k.val = cL w H k := by
  have e : Ico k.val n = (range n).filter (fun j => k.val ≤ j) := by
    ext j
    simp only [mem_Ico, mem_range, mem_filter]
    omega
  simp only [nL, cL]
  rw [e, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun j => if k.val ≤ j then p10_ex w j * p10_ex H j else 0) n]
  refine congrArg (fun x => 1 + x) (sum_congr rfl fun j _ => ?_)
  simp only [p10_ex_val, Fin.le_def]

theorem p10_KK {n : ℕ} {r : ℝ} (hr : 0 < r) (w F1 F2 H1 H2 : Fin n → ℝ) :
    KK r w F1 F2 H1 H2 = -r * (∑ j ∈ range n, nW ((1 - r) / r) (p10_ex w) (p10_ex F1) (p10_ex F2)
      (p10_ex H1) (p10_ex H2) j - 2 * ((1 - r) / r)) := by
  have hr' : r ≠ 0 := hr.ne'
  have e : ∑ j ∈ range n, nW ((1 - r) / r) (p10_ex w) (p10_ex F1) (p10_ex F2)
      (p10_ex H1) (p10_ex H2) j = ∑ j, (w j * (F1 j * H1 j) + w j * (F2 j * H2 j) -
        (1 - r) / r * (w j * (1 - F1 j) + w j * (1 - F2 j))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => nW ((1 - r) / r) (p10_ex w) (p10_ex F1) (p10_ex F2)
      (p10_ex H1) (p10_ex H2) j) n]
    refine sum_congr rfl fun j _ => ?_
    simp only [nW, p10_ex_val]
    ring
  rw [e, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
  simp only [KK]
  field_simp
  ring

/-- from `Fin n` to `ℕ`; at `r = 0` this is `K ≥ 0` directly -/
theorem to_nat {n s : ℕ} {r m : ℝ} {w F1 F2 H1 H2 : Fin n → ℝ} (hr : 0 ≤ r)
    (hA : Adm w F1 F2 H1 H2) (h1 : ∀ j : Fin n, j.val < s → H1 j = 1)
    (h2 : ∀ j : Fin n, s ≤ j.val → H2 j = 0) (hm : ∀ j : Fin n, j.val < s → F2 j = m)
    (hl : ∀ k, load w F1 F2 H1 H2 k ≤ 2)
    (hN : ∀ (s' : ℕ) (w F1 F2 H1 H2 : ℕ → ℝ), 0 < r → NAdm n w F1 F2 H1 H2 → s' ≤ n →
      (∀ j, j < s' → H1 j = 1) → (∀ j, s' ≤ j → j < n → H2 j = 0) → (∀ j, j < s' → F2 j = m) →
      (∀ k, k < n → nload n w F1 F2 H1 H2 k ≤ 2) →
      ∑ j ∈ range n, nW ((1 - r) / r) w F1 F2 H1 H2 j - 2 * ((1 - r) / r) ≤ 0) :
    0 ≤ KK r w F1 F2 H1 H2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hA
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0
    have i1 : 0 ≤ ∑ j, w j * (1 - F1 j) := sum_nonneg fun j _ =>
      mul_nonneg (a1 j) (sub_nonneg.2 (a6 j).1.2.2)
    have i2 : 0 ≤ ∑ j, w j * (1 - F2 j) := sum_nonneg fun j _ =>
      mul_nonneg (a1 j) (sub_nonneg.2 ((a6 j).1.2.1.trans (a6 j).1.2.2))
    simp only [KK]
    linarith
  · have key := hN (min s n) (p10_ex w) (p10_ex F1) (p10_ex F2) (p10_ex H1) (p10_ex H2) h0
      ⟨fun i j hij hj => by
        have hi : i < n := lt_of_le_of_lt hij hj
        have hf : (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ := hij
        rw [p10_ex_lt F1 hi, p10_ex_lt F1 hj, p10_ex_lt F2 hi, p10_ex_lt F2 hj, p10_ex_lt H1 hi,
          p10_ex_lt H1 hj, p10_ex_lt H2 hi, p10_ex_lt H2 hj]
        exact ⟨a2 hf, a3 hf, a4 hf, a5 hf⟩,
       fun j hj => by
        rw [p10_ex_lt w hj, p10_ex_lt F1 hj, p10_ex_lt F2 hj, p10_ex_lt H1 hj, p10_ex_lt H2 hj]
        exact ⟨a1 _, a6 _⟩⟩
      (min_le_right s n)
      (fun j hj => by rw [p10_ex_lt H1 (lt_of_lt_of_le hj (min_le_right s n))]
                      exact h1 _ (lt_of_lt_of_le hj (min_le_left s n)))
      (fun j hj hjn => by
        rw [p10_ex_lt H2 hjn]
        refine h2 _ ?_
        change s ≤ j
        omega)
      (fun j hj => by rw [p10_ex_lt F2 (lt_of_lt_of_le hj (min_le_right s n))]
                      exact hm _ (lt_of_lt_of_le hj (min_le_left s n)))
      (fun k hk => by
        have e := hl ⟨k, hk⟩
        simp only [load, ← p10_cL, ← p10_cA] at e
        simp only [nload]
        rw [p10_ex_lt F1 hk, p10_ex_lt F2 hk, p10_ex_lt H1 hk, p10_ex_lt H2 hk]
        exact e)
    rw [p10_KK h0]
    have := mul_nonneg h0.le (neg_nonneg.2 key)
    linarith

end B



namespace Z

theorem scale {N N' h j j' : ℝ} (hN : 0 < N) (hN' : 0 < N') (h1 : h / N + j ≤ h / N' + j')
    (h2 : h + N' * j' ≤ 0) : h + N * j ≤ 0 := by
  have e1 : h + N * j = N * (h / N + j) := by field_simp
  have e2 : h + N' * j' = N' * (h / N' + j') := by field_simp
  rw [e1]; rw [e2] at h2
  have : h / N' + j' ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hN' hc]
  nlinarith

/-- the separated case for lists -/
theorem core (hr : 0 < rFam) {hd : List (ℝ × ℝ × ℝ)} {tl : List TC} {z m : ℝ} (hm : 0 ≤ m)
    (hH : HOK (z + hS hd) m 0 0 (ha hd) hd) (hT : TOK 0 1 (2 - m) z (hX hd) tl)
    (hm0 : m * (1 + ha hd + (z + hS hd)) ≤ 2) :
    Hv dr (hS hd) (ha hd) m (hX hd) + Jt dr tl ≤ 0 := by
  obtain ⟨-, ha0, has, hX0⟩ := H.basics hH hm
  have hz : 1 ≤ z := L3.one_le hT
  have hXle := H.X_le hz hm hH
  have hdd := F.dr_ge hr
  have hd0 : (0 : ℝ) ≤ dr := le_trans (by norm_num [dd]) hdd
  have hm1 : m ≤ 1 := by nlinarith
  obtain ⟨N, l, hN, hN2, hl, hcap, hJ⟩ := L3.normal hd0 hT hX0 (by linarith)
  have hNp : 0 < N := by linarith
  have hzp : 0 < z := by linarith
  have h1 := S7.raise_X (s := hS hd) (a := ha hd) (m := m) hd0 hz hN hXle hl
  have hY0 : 0 ≤ X0 z (hS hd) (ha hd) m := hX0.trans hXle
  have cap2 := C.cap_xi hl one_pos hcap (div_le_div_of_nonneg_right hXle (by positivity : 0 ≤ N * z))
  suffices Hv dr (hS hd) (ha hd) m (X0 z (hS hd) (ha hd) m) +
      N * J dr z (X0 z (hS hd) (ha hd) m / (N * z)) l ≤ 0 by linarith
  rcases eq_or_lt_of_le hz with h | hz1
  · have := S7.caseA hr hz ha0 has hm hm0 hl (Or.inl h.symm)
    subst h
    rw [C.J_one hl] at this ⊢
    simpa using this
  have hf := C.cap_first hl cap2 hz1 (by positivity)
  have hNz : N ≤ z + X0 z (hS hd) (ha hd) m := by
    have e : 1 / z - X0 z (hS hd) (ha hd) m / (N * z) = (N - X0 z (hS hd) (ha hd) m) / z / N := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hNp, div_le_one hzp] at hf
    linarith
  rcases le_or_gt (2 - m) (z + X0 z (hS hd) (ha hd) m) with hg | hg
  · obtain ⟨l', hl', hc', hle⟩ := S7.raise_N hdd hz ha0 has hm hm0 hN hN2 le_rfl hg hl cap2
    exact scale hNp (by linarith) hle (S7.caseA hr hz ha0 has hm hm0 hl' (Or.inr (Or.inl hc')))
  · obtain ⟨l', hl', hc', hle⟩ := S7.raise_N hdd hz ha0 has hm hm0 hN hNz hg.le le_rfl hl cap2
    have hN'p : 0 < z + X0 z (hS hd) (ha hd) m := by linarith
    refine scale hNp hN'p hle ?_
    have hY := S7.Y_neg hr hz ha0 has hm hm0 (by linarith)
    have hj := C.J_cap hl' hc' ((div_le_one hN'p).2 (by linarith)) hd0
    have hj' := mul_le_mul_of_nonneg_left hj hN'p.le
    have e : (z + X0 z (hS hd) (ha hd) m) * ((z - 1) * (1 / (z + X0 z (hS hd) (ha hd) m) +
        dr * (1 / (z + X0 z (hS hd) (ha hd) m) - 1))) =
        (z - 1) * (1 - dr * (X0 z (hS hd) (ha hd) m + (z - 1))) := by
      field_simp; ring
    rw [e] at hj'
    unfold Yb at hY
    linarith

/-- The finite inequality for the separated class: `H1 = 1` before cell
`s`, `H2 = 0` from cell `s` on, `F2 = m` before cell `s`; arbitrary widths. -/
theorem separated {n : ℕ} (w F1 F2 H1 H2 : Fin n → ℝ) (hA : Adm w F1 F2 H1 H2) (s : ℕ) (m : ℝ)
    (h1 : ∀ j : Fin n, j.val < s → H1 j = 1) (h2 : ∀ j : Fin n, s ≤ j.val → H2 j = 0)
    (hm : ∀ j : Fin n, j.val < s → F2 j = m) (hl : ∀ k, load w F1 F2 H1 H2 k ≤ 2) :
    0 ≤ KK rFam w F1 F2 H1 H2 := by
  refine B.to_nat F.witness.1 hA h1 h2 hm hl ?_
  intro s' w F1 F2 H1 H2 hr hN hs h1 h2 hm hl
  obtain ⟨m, hm0, hm, hmt, hmm⟩ := B.level hN hs h1 h2 hm hl
  obtain ⟨hd, hH, e1, e2, e3⟩ := B.head hN hs h1 h2 hm hl
  have hd0 : (0 : ℝ) ≤ dr := le_trans (by norm_num [dd]) (F.dr_ge hr)
  obtain ⟨tl, hT, hW⟩ := B.tail hd0 hN hs h2 hmt hl
  rw [← e2] at hT
  rw [← e1, ← e3] at hmm
  have hc := core hr hm0 hH hT hmm
  have hh := B.head_W (w := w) (F1 := F1) (H2 := H2) (d := dr) h1 hm
  rw [e1, e2, e3, ← hh] at hc
  change ∑ j ∈ range n, nW dr w F1 F2 H1 H2 j - 2 * dr ≤ 0
  rw [← Finset.sum_range_add_sum_Ico _ hs]
  linarith


end Z

end TUT

theorem OMA.solution : OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1_H2_R1.H1 := by
  intro n δ F1 F2 G1 G2 hδ a b c d e f A L hl hs
  obtain ⟨s, m, h1, h2, h3⟩ := hs
  exact sub_nonneg.mp (TUT.Z.separated (fun _ => δ) F1 F2 G1 G2
    ⟨fun _ => hδ.le, a, b, c, d, fun j => ⟨e j, f j⟩⟩ s m h1 h2 h3 hl)

end
