import OMAReductions.R_oeis_a349229_R1_H4_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
def affineSum (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (a₁ * n + b₁) * g (a₂ * n + b₂)
def progressionSum (f g : ℕ → ℂ) (h l b N : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % l = b % l), f n * g (n + h)
def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
@[simp] theorem liouville_mul (m n : ℕ) :
    liouville (m * n) = liouville m * liouville n := by
  simp [liouville, ArithmeticFunction.liouville_apply_mul]
@[simp] theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  have h : (ArithmeticFunction.liouville n) ^ 2 = (1 : ℤ) := by
    rw [ArithmeticFunction.liouville_apply hn, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  unfold liouville
  exact_mod_cast h
theorem QaP (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₂ * (a₁ * n + b₁)) *
        liouville (a₁ * (a₂ * n + b₂)) := by
  have hs := liouville_sq (Nat.mul_ne_zero ha₁ ha₂)
  calc
    _ = liouville (a₁ * a₂) ^ 2 *
        (liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂)) := by rw [hs, one_mul]
    _ = _ := by simp only [liouville_mul]; ring
theorem QaR (a₁ a₂ b₁ b₂ n : ℕ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (horder : a₂ * b₁ ≤ a₁ * b₂) :
    liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂) =
      liouville (a₁ * a₂) * liouville (a₁ * a₂ * n + a₂ * b₁) *
        liouville (a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁)) := by
  rw [QaP a₁ a₂ b₁ b₂ n ha₁ ha₂]
  congr 2
  · congr 1; ring
  · calc
      a₁ * (a₂ * n + b₂) = a₁ * a₂ * n + a₁ * b₂ := by ring
      _ = a₁ * a₂ * n + a₂ * b₁ + (a₁ * b₂ - a₂ * b₁) := by omega
theorem Qah : OneBounded liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, liouville_sq hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma sum_Icc_shift (f : ℕ → ℂ) (v D : ℕ) :
    (∑ n ∈ Icc (v + 1) (v + D), f n) = ∑ m ∈ range D, f (v + m + 1) := by
  symm
  apply sum_bij (fun m _ => v + m + 1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v + 1), ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qal (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QaV (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def Qav (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)
noncomputable def Qas (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  Qav one x \ E
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def Qaz (f : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (n : ℕ) : ℂ := if (n : ZMod l) = a then f n else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qau (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qak (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def Qar (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  Qau E true (Real.exp (Qak A W i))
    (Real.exp (Qak A W (i + 1)))
noncomputable def Qad (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  Qas E false (Real.exp L)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qai (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaj (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qab (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma QaU (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ Qab L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [Qab, mem_Icc, Int.le_floor, le_div_iff₀ hη]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qam (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ Qab L η, ∑ d ∈ D, ∑ q ∈ Qal Q,
    if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
    then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qaa (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma QaH (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Qaa W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold Qaa
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def centeredTuple (P : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qae {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qap (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Qal Q).filter (fun q => q.primeFactors.card ≤ M)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qac (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := Qar E A W j.val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qax (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (Qaa W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qaa W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QaX (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    (Qaa W L : ℝ) ≤ Real.log L := by
  have hb := Qax W L (by linarith) hL
  have hJ : 0 ≤ (Qaa W L : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.log_nonneg hL]
end TPC
end OAI
namespace OAI
namespace TPC
lemma two_pow_eq_exp (J : ℕ) : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring
lemma Qa3 (L W : ℝ) (J : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hJ : 60 * (J : ℝ) ≤ Real.log L) :
    Real.exp J * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ)) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * L ^ (-100 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-2 * W * J) ≤ Real.exp (-(J : ℝ)) := by
  have hLp : 0 < L := by linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogtwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have htwo : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  have hWJ : (J : ℝ) ≤ W * J := by nlinarith
  rw [two_pow_eq_exp]
  simp only [Real.rpow_def_of_pos hLp]
  repeat rw [← Real.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.exp_le_exp.mpr <;> nlinarith
lemma QaW (L W : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W) :
    60 * (Qaa W L : ℝ) ≤ Real.log L := by
  have hj := Qax W L (by linarith) hL
  have hJ0 : (0 : ℝ) ≤ Qaa W L := Nat.cast_nonneg _
  nlinarith
lemma QaZ (L W : ℝ) (hL : 1 ≤ L) (_hW : 0 < W) :
    Real.exp (-(Qaa W L : ℝ)) ≤
      Real.exp 1 * L ^ (-(1 / (1200 * W)) : ℝ) := by
  have hLp : 0 < L := by linarith
  have hf := Nat.lt_floor_add_one (((1 / 200 : ℝ) * Real.log L) / (6 * W))
  have he : ((1 / 200 : ℝ) * Real.log L) / (6 * W) = Real.log L / (1200 * W) := by ring
  change ((1 / 200 : ℝ) * Real.log L) / (6 * W) < (Qaa W L : ℝ) + 1 at hf
  rw [he] at hf
  rw [Real.rpow_def_of_pos hLp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hz : Real.log L * (-(1 / (1200 * W))) = -(Real.log L / (1200 * W)) := by ring
  rw [hz]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qao (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
def Qan (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qaw (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    Qan η (Real.log d) j q
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qag (n : ℤ) : ℂ := liouville n.toNat
end TPC
end OAI
namespace OAI
namespace TPC
def Qay (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaA (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (Qao q * centeredTuple d.primeFactors n : ℝ) *
      Qag n * Qag m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaB {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ Qae P, ∑ q ∈ R,
    QaA R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaq (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := Qaa W L
  let P := Qac E (L ^ (199 / 200 : ℝ)) W J
  let R := Qap (Qad E L) ⌊100 * Real.log L⌋₊
  QaB P R eligible h (Qay h l b) N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma bin_cutoff_ge (L η X : ℝ) (hη : 0 < η) (hX : 0 ≤ X)
    (j : ℤ) (hj : j ∈ Qab L η) :
    X ≤ X * Real.exp ((j : ℝ) * η) := by
  have hj0 : (0 : ℝ) ≤ j := by
    exact_mod_cast ((QaU L η j hη).mp hj).1
  have he : 1 ≤ Real.exp ((j : ℝ) * η) := Real.one_le_exp (mul_nonneg hj0 hη.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hX
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qaf (h l b : ℕ) [NeZero l] (X : ℝ) : ℂ :=
  positivePrefix (fun n => Qaz liouville l (b : ZMod l) n * liouville (n + h))
    ⌊X⌋₊ / (X : ℂ)
noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    Qaq h l b E W L (Qaw L η j) ⌊T⌋₊
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qa5 (L W X : ℝ) (A : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hA : A ≠ 0)
    (hX : Real.exp (L ^ A) ≤ X) :
    1 / X ≤ Real.exp (-(Qaa W L : ℝ)) := by
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hJ := QaX W L hW hL
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : L ≤ L ^ A := le_self_pow₀ hL hA
  calc
    1 / X ≤ 1 / Real.exp (L ^ A) := one_div_le_one_div_of_le (Real.exp_pos _) hX
    _ = Real.exp (-(L ^ A)) := by rw [Real.exp_neg, one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
lemma QaF (raw retained F : ℂ)
    (S₀ M η Cret Cdel Ccenter Xinv : ℝ)
    (hS : 0 < S₀) (_hM : 0 ≤ M) (hη : 0 ≤ η)
    (_hretC : 0 ≤ Cret) (hdelC : 0 ≤ Cdel) (hcenterC : 0 ≤ Ccenter)
    (hmass : M / 2 ≤ S₀) (hX : Xinv ≤ η)
    (hret : ‖retained‖ / S₀ ≤ Cret * η)
    (hdel : ‖raw - retained‖ ≤ 2 * M * ((Cdel + 4) * η))
    (hcenter : ‖raw - (S₀ : ℂ) * F‖ ≤
      Ccenter * η * M + S₀ * (2 * η + Xinv)) :
    ‖F‖ ≤ (Cret + 4 * Cdel + 2 * Ccenter + 19) * η := by
  have hr := (div_le_iff₀ hS).mp hret
  have hmc : Ccenter * η * M ≤ 2 * Ccenter * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (mul_nonneg hcenterC hη)
    nlinarith
  have hmd : 2 * M * ((Cdel + 4) * η) ≤
      4 * (Cdel + 4) * η * S₀ := by
    have hx := mul_le_mul_of_nonneg_left (show M ≤ 2 * S₀ by linarith)
      (show 0 ≤ 2 * ((Cdel + 4) * η) by positivity)
    nlinarith
  have ht : ‖(S₀ : ℂ) * F‖ ≤
      ‖raw - (S₀ : ℂ) * F‖ + ‖raw - retained‖ + ‖retained‖ := by
    calc
      _ = ‖raw - (raw - (S₀ : ℂ) * F)‖ := by congr 1; ring
      _ ≤ ‖raw‖ + ‖raw - (S₀ : ℂ) * F‖ := norm_sub_le _ _
      _ ≤ (‖raw - retained‖ + ‖retained‖) + ‖raw - (S₀ : ℂ) * F‖ := by
        gcongr
        calc
          ‖raw‖ = ‖(raw - retained) + retained‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at ht
  have hxe := mul_le_mul_of_nonneg_left hX hS.le
  have hf : S₀ * ‖F‖ ≤ S₀ * ((Cret + 4 * Cdel + 2 * Ccenter + 19) * η) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hS).mp hf
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QaJ (J : ℕ) (hJ : 1 ≤ J) :
    Real.exp (-(J : ℝ)) < Real.log 2 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have he : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hi : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    linarith
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    linarith
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ < (1 / 2 : ℝ) := by simpa only [Real.exp_neg] using hi
    _ ≤ _ := hl
lemma QaN (Y T : ℝ) (hY : 2 ≤ Y) (hT : Real.exp Y ≤ T) :
    Real.exp (Y / 2) ≤ (⌊T⌋₊ : ℝ) := by
  let E := Real.exp (Y / 2)
  have hE : 2 ≤ E := by
    have he := Real.add_one_le_exp (Y / 2)
    dsimp only [E]
    linarith
  have hsq : E * E ≤ T := by
    calc
      _ = Real.exp Y := by
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ T := hT
  have hf := Nat.lt_floor_add_one T
  change E ≤ _
  nlinarith
lemma QaK (L X η : ℝ) (A : ℕ) (hL : 2 ≤ L)
    (hA : 1000 ≤ A) (hX : Real.exp (L ^ A) ≤ X) (hη : 0 < η)
    (j : ℤ) (hj : j ∈ Qab L η) :
    Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
      Real.exp (L ^ A / 2) ≤ (⌊X * Real.exp ((j : ℝ) * η)⌋₊ : ℝ) := by
  have hLone : 1 ≤ L := by linarith
  have hAp : A ≠ 0 := by omega
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  have hY : 2 ≤ L ^ A := hL.trans (le_self_pow₀ hLone hAp)
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  exact ⟨(Real.exp_le_exp.mpr hpow).trans hX,
    QaN _ _ hY
      (hX.trans (bin_cutoff_ge L η X hη hXp.le j hj))⟩
theorem QaI (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ 1 ≤ Qaa W L ∧
      0 < Real.exp (-(Qaa W L : ℝ)) ∧
      Real.exp (-(Qaa W L : ℝ)) < Real.log 2 ∧
      ∀ (A : ℕ), 1000 ≤ A → ∀ (X : ℝ), Real.exp (L ^ A) ≤ X →
        Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
        ∀ j ∈ Qab L (Real.exp (-(Qaa W L : ℝ))),
          Real.exp (L ^ A / 2) ≤
            (⌊X * Real.exp ((j : ℝ) * Real.exp (-(Qaa W L : ℝ)))⌋₊ : ℝ) := by
  filter_upwards [QaH W hW, eventually_ge_atTop (2 : ℝ)]
    with L hJ hL
  refine ⟨hL, hJ, Real.exp_pos _, QaJ _ hJ, ?_⟩
  intro A hA X hX
  have hLone : 1 ≤ L := by linarith
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  refine ⟨(Real.exp_le_exp.mpr hpow).trans hX, ?_⟩
  intro j hj
  exact (QaK L X _ A hL hA hX (Real.exp_pos _) j hj).2
lemma QaL (X : ℝ) (A : ℕ) (hX : 1 ≤ X) (hA : A ≠ 0) :
    Real.exp (((Real.log X) ^ (1 / (A : ℝ))) ^ A) = X := by
  have hp : ((Real.log X) ^ (1 / (A : ℝ))) ^ A = Real.log X := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Real.log_nonneg hX) hA
  rw [hp, Real.exp_log (zero_lt_one.trans_le hX)]
lemma QaM (A : ℕ) (hA : 0 < A) :
    Tendsto (fun X : ℝ => (Real.log X) ^ (1 / (A : ℝ))) atTop atTop := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA
  exact (tendsto_rpow_atTop (one_div_pos.mpr hAp)).comp Real.tendsto_log_atTop
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa0 (h l b : ℕ) [NeZero l] (X : ℝ) :
    Qaf h l b X =
      progressionSum liouville liouville h l b ⌊X⌋₊ / (X : ℂ) := by
  unfold Qaf
  rw [QaV]
  congr 1
  simp only [progressionSum, sum_filter]
  apply sum_congr rfl
  intro n _
  simp only [Qaz, ZMod.natCast_eq_natCast_iff']
  split_ifs <;> simp only [zero_mul]
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
def residuePrefix (u : ℕ → ℂ) (l b N : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc 0 N, if m % l = b % l then u m else 0
lemma Qa2 (l b N : ℕ) (hl : 0 < l) :
    (Finset.Icc 1 N).image (fun n => l * n + b) =
      (Finset.Ioc b (l * N + b)).filter (fun m => m % l = b % l) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨n, ⟨hn, hnN⟩, rfl⟩
    constructor
    · constructor
      · have : 0 < l * n := Nat.mul_pos hl hn
        omega
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left l hnN) b
    · simp
  · rintro ⟨⟨hbm, hmN⟩, hmod⟩
    have hdvd : l ∣ m - b := Nat.ModEq.dvd' hmod.symm
    obtain ⟨n, hn⟩ := hdvd
    have heq : l * n + b = m := by omega
    refine ⟨n, ⟨?_, ?_⟩, heq⟩
    · by_contra h
      have hn0 : n = 0 := by omega
      subst n
      simp only [Nat.mul_zero, zero_add] at heq
      omega
    · exact Nat.le_of_mul_le_mul_left (by omega : l * n ≤ l * N) hl
theorem QaE (u : ℕ → ℂ) (l b N : ℕ) (hl : 0 < l) :
    (∑ n ∈ Finset.Icc 1 N, u (l * n + b)) =
      residuePrefix u l b (l * N + b) - residuePrefix u l b b := by
  have hinj : Set.InjOn (fun n : ℕ => l * n + b) (Finset.Icc 1 N) := by
    intro n hn m hm hnm
    exact Nat.eq_of_mul_eq_mul_left hl (Nat.add_right_cancel hnm)
  have hsum : (∑ n ∈ Finset.Icc 1 N, u (l * n + b)) =
      ∑ m ∈ (Finset.Ioc b (l * N + b)).filter (fun m => m % l = b % l), u m := by
    rw [← Qa2 l b N hl, Finset.sum_image hinj]
  have hsplit := Finset.sum_Ioc_consecutive
    (fun m => if m % l = b % l then u m else 0)
    (Nat.zero_le b) (Nat.le_add_left b (l * N))
  unfold residuePrefix
  rw [hsum, Finset.sum_filter]
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hsplit)
theorem Qat (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (horder : a₂ * b₁ ≤ a₁ * b₂) :
    affineSum liouville liouville a₁ a₂ b₁ b₂ N =
      liouville (a₁ * a₂) *
        (residuePrefix (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
            (a₁ * a₂) (a₂ * b₁) (a₁ * a₂ * N + a₂ * b₁) -
          residuePrefix (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
            (a₁ * a₂) (a₂ * b₁) (a₂ * b₁)) := by
  unfold affineSum
  simp_rw [QaR a₁ a₂ b₁ b₂ _ ha₁.ne' ha₂.ne' horder]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simpa only [mul_assoc] using QaE
    (fun m => liouville m * liouville (m + (a₁ * b₂ - a₂ * b₁)))
    (a₁ * a₂) (a₂ * b₁) N (Nat.mul_pos ha₁ ha₂)
theorem affineSum_swap (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) :
    affineSum f g a₁ a₂ b₁ b₂ N = affineSum g f a₂ a₁ b₂ b₁ N := by
  unfold affineSum
  apply Finset.sum_congr rfl
  intro n hn
  exact mul_comm _ _
theorem QaS (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let l := a₁ * a₂
    let b := min (a₂ * b₁) (a₁ * b₂)
    let h := Nat.dist (a₁ * b₂) (a₂ * b₁)
    affineSum liouville liouville a₁ a₂ b₁ b₂ N =
      liouville l *
        (residuePrefix (fun m => liouville m * liouville (m + h)) l b (l * N + b) -
          residuePrefix (fun m => liouville m * liouville (m + h)) l b b) := by
  dsimp
  rcases le_total (a₂ * b₁) (a₁ * b₂) with hle | hle
  · rw [min_eq_left hle, Nat.dist_eq_sub_of_le_right hle]
    exact Qat a₁ a₂ b₁ b₂ N ha₁ ha₂ hle
  · rw [affineSum_swap, min_eq_right hle, Nat.dist_eq_sub_of_le hle]
    simpa only [Nat.mul_comm a₁ a₂] using
      Qat a₂ a₁ b₂ b₁ N ha₂ ha₁ hle
end TPC
end OAI
namespace OAI
open Filter
namespace TPC
def QaC : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
    0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤
        C * X / Real.rpow (Real.log X) c
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
lemma Qa1 (f g : ℕ → ℂ) (h l b N : ℕ) :
    progressionSum f g h l b N =
      residuePrefix (fun n => f n * g (n + h)) l b N := by
  have hs : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [progressionSum, residuePrefix, sum_filter, hs]
lemma QaQ (a₁ a₂ b₁ b₂ N : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ‖affineSum liouville liouville a₁ a₂ b₁ b₂ N‖ ≤ N := by
  unfold affineSum
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖liouville (a₁ * n + b₁) * liouville (a₂ * n + b₂)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hnpos := (mem_Icc.mp hn).1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Qah _ (by nlinarith))).trans
          (Qah _ (by nlinarith))
    _ = _ := by simp
lemma QaG (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ c ≤ X := by
  have hb := (isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with X hb hX
  simpa only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX) _),
    abs_of_nonneg (zero_le_one.trans hX), one_mul] using hb
lemma QaD (c X : ℝ) (l b : ℕ)
    (hc : 0 ≤ c) (hX : 4 ≤ X) (hl : 0 < l) :
    ((l * ⌊X⌋₊ + b : ℕ) : ℝ) /
        (Real.log ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) ^ c ≤
      ((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c * X / (Real.log X) ^ c := by
  let Y : ℝ := (l * ⌊X⌋₊ + b : ℕ)
  have hXp : 0 < X := by linarith
  have hYlower : X / 2 ≤ Y := by
    have hf := Nat.lt_floor_add_one X
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hn : (0 : ℝ) ≤ ⌊X⌋₊ := Nat.cast_nonneg _
    have hh : (⌊X⌋₊ : ℝ) ≤ Y := by
      dsimp only [Y]
      push_cast
      nlinarith [show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
    linarith
  have hYupper : Y ≤ ((l + b : ℕ) : ℝ) * X := by
    have hf := Nat.floor_le hXp.le
    have hXone : 1 ≤ X := by linarith
    dsimp only [Y]
    push_cast
    nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l,
      show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog4 : 2 * Real.log 2 ≤ Real.log X := by
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [← he]
    exact Real.log_le_log (by norm_num) hX
  have hlogY : Real.log X / 2 ≤ Real.log Y := by
    have hh := Real.log_le_log (by positivity : 0 < X / 2) hYlower
    rw [Real.log_div hXp.ne' (by norm_num)] at hh
    linarith
  have hden : (Real.log X / 2) ^ c ≤ (Real.log Y) ^ c :=
    Real.rpow_le_rpow (by positivity) hlogY hc
  change Y / (Real.log Y) ^ c ≤ _
  calc
    _ ≤ (((l + b : ℕ) : ℝ) * X) / (Real.log X / 2) ^ c :=
      div_le_div₀ (by positivity) hYupper (Real.rpow_pos_of_pos (by positivity) _) hden
    _ = _ := by
      rw [Real.div_rpow hlogX.le (by norm_num)]
      rw [div_div_eq_mul_div]
      ring
lemma Qa4 (F : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (htrivial : ∀ X : ℝ, 3 ≤ X → ‖F X‖ ≤ X)
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ‖F X‖ ≤ C * X / (Real.log X) ^ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖F X‖ ≤ C * X / (Real.log X) ^ c := by
  obtain ⟨C, hC, hb⟩ := hlarge
  obtain ⟨B, hB⟩ := eventually_atTop.1 hb
  let Z : ℝ := max B 3
  let K : ℝ := C + (Real.log Z) ^ c + 1
  have hZ : 3 ≤ Z := le_max_right _ _
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro X hX
  have hXp : 0 < X := by linarith
  have hlogX : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  by_cases hx : Z ≤ X
  · apply (hB X ((le_max_left _ _).trans hx)).trans
    apply div_le_div_of_nonneg_right _ hlogX.le
    have hCK : C ≤ K := by
      dsimp only [K]
      have hp := Real.rpow_nonneg hlogZ.le c
      linarith
    exact mul_le_mul_of_nonneg_right hCK hXp.le
  · have hxl : (Real.log X) ^ c ≤ (Real.log Z) ^ c :=
      Real.rpow_le_rpow (Real.log_pos (by linarith)).le
        (Real.log_le_log hXp (le_of_not_ge hx)) hc.le
    apply (htrivial X hX).trans
    apply (le_div_iff₀ hlogX).mpr
    have hk : (Real.log X) ^ c ≤ K := by
      dsimp only [K]
      linarith
    nlinarith
theorem QaO
    (hprog : ∃ c : ℝ, 0 < c ∧ ∀ h l b : ℕ, 0 < h → 0 < l →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
        ‖progressionSum liouville liouville h l b ⌊X⌋₊‖ ≤
          C * X / (Real.log X) ^ c) : QaC := by
  obtain ⟨c, hc, hprog⟩ := hprog
  refine ⟨c, hc, ?_⟩
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hneq
  let l := a₁ * a₂
  let b := min (a₂ * b₁) (a₁ * b₂)
  let h := Nat.dist (a₁ * b₂) (a₂ * b₁)
  have hl : 0 < l := Nat.mul_pos ha₁ ha₂
  have hh : 0 < h := Nat.dist_pos_of_ne hneq
  obtain ⟨C, hC, hp⟩ := hprog h l b hh hl
  let u : ℕ → ℂ := fun m => liouville m * liouville (m + h)
  let d : ℝ := ‖residuePrefix u l b b‖
  have hd : 0 ≤ d := norm_nonneg _
  have hsample : Tendsto (fun X : ℝ => ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_ge_atTop ⌈max B 0⌉₊)] with X hX
    have hn : ⌊X⌋₊ ≤ l * ⌊X⌋₊ + b := by nlinarith
    have hb : B ≤ (⌈max B 0⌉₊ : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    exact hb.trans (by exact_mod_cast hX.trans hn)
  apply Qa4 _ c hc
    (fun X hX => (QaQ a₁ a₂ b₁ b₂ ⌊X⌋₊ ha₁ ha₂).trans
      (Nat.floor_le (by linarith)))
  refine ⟨C * ((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c + d, by
    have hlb : (0 : ℝ) < (l + b : ℕ) := by exact_mod_cast (by omega : 0 < l + b)
    positivity, ?_⟩
  filter_upwards [hsample.eventually hp, QaG c,
    eventually_ge_atTop (4 : ℝ)] with X hp hlog hX
  have hY := QaD c X l b hc.le hX hl
  have hXp : 0 < X := by linarith
  have hden : 0 < (Real.log X) ^ c := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hboundary : d ≤ d * (X / (Real.log X) ^ c) := by
    have hr : 1 ≤ X / (Real.log X) ^ c := (one_le_div hden).mpr hlog
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hd
  have hprefix : ‖residuePrefix u l b (l * ⌊X⌋₊ + b)‖ ≤
      C * ((l * ⌊X⌋₊ + b : ℕ) : ℝ) /
        (Real.log ((l * ⌊X⌋₊ + b : ℕ) : ℝ)) ^ c := by
    simpa only [Nat.floor_natCast, Qa1, u] using hp
  rw [QaS a₁ a₂ b₁ b₂ ⌊X⌋₊ ha₁ ha₂]
  change ‖liouville l * (residuePrefix u l b (l * ⌊X⌋₊ + b) -
    residuePrefix u l b b)‖ ≤ _
  calc
    _ ≤ ‖residuePrefix u l b (l * ⌊X⌋₊ + b) - residuePrefix u l b b‖ :=
      (norm_mul_le _ _).trans (by
        exact mul_le_of_le_one_left (norm_nonneg _) (Qah l hl))
    _ ≤ ‖residuePrefix u l b (l * ⌊X⌋₊ + b)‖ + d := norm_sub_le _ _
    _ ≤ C * (((l + b : ℕ) : ℝ) * (2 : ℝ) ^ c * X / (Real.log X) ^ c) +
        d * (X / (Real.log X) ^ c) :=
      add_le_add (hprefix.trans (by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hY hC.le)) hboundary
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma QaY (X W : ℝ) (A : ℕ) (hX : Real.exp 1 ≤ X)
    (hW : 0 < W) (hA : 0 < A) :
    Real.exp (-(Qaa W ((Real.log X) ^ (1 / (A : ℝ))) : ℝ)) ≤
      Real.exp 1 / (Real.log X) ^ (1 / (1200 * W * A) : ℝ) := by
  have hlog : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hlogp : 0 < Real.log X := by linarith
  have hL : 1 ≤ (Real.log X) ^ (1 / (A : ℝ)) :=
    Real.one_le_rpow hlog (by positivity)
  have hp := QaZ ((Real.log X) ^ (1 / (A : ℝ))) W hL hW
  apply hp.trans_eq
  rw [← Real.rpow_mul hlogp.le]
  have he : (1 / (A : ℝ)) * (-(1 / (1200 * W))) = -(1 / (1200 * W * A)) := by ring
  rw [he, Real.rpow_neg hlogp.le]
  rfl
lemma QaT (W : ℝ) (A : ℕ) (hW : 0 < W) (hA : 0 < A) :
    0 < (1 / (1200 * W * A) : ℝ) := by positivity
end TPC
end OAI
open Finset Filter OAI.TPC
set_option maxHeartbeats 920000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1.H3 := by
  have hrepr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1.binData_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := Qaa W L
    let P := Qac E (L ^ (199 / 200 : ℝ)) W J
    let Q := Qad E L
    (∑ j ∈ Qab L η, canonicalRawBin h l b E W L η X j,
     Qam (Qae P) Q L η,
     Qai Q * ∏ i, Qaj (P i))) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1.binData_exists h l b E W L η X
      (@liouville) rfl
      (@Qal) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@Qav) rfl
      (@Qas) rfl
      (@Qau) rfl
      (@Qak) rfl
      (@Qar) rfl
      (@Qad) rfl
      (@Qai) rfl
      (@Qaj) rfl
      (@Qab) rfl
      (@Qam) rfl
      (@Qaa) rfl
      (@centeredTuple) rfl
      (@Qae) rfl
      (@Qap) rfl
      (@Qac) rfl
      (@Qao) rfl
      (@Qan) rfl
      (@Qaw) rfl
      (@Qag) rfl
      (@Qay) rfl
      (@QaA) rfl
      (@QaB) rfl
      (@Qaq) rfl
      (@canonicalRawBin) rfl
  unfold OMA.R_oeis_a349229_R1_H4_R1.H3
  dsimp only
  rw [hrepr]
  intro center raw
  have bound :
        ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧
          ∀ (h l : ℕ) [NeZero l], 0 < h →
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
            ∀ X : ℝ, Real.exp (L ^ A) ≤ X → ∀ b : ℕ,
              ‖Qaf h l b X‖ ≤
                C * Real.exp (-(Qaa W L : ℝ)) := by
    obtain ⟨A,W,hA,hW,hb⟩ := raw
    refine ⟨A,W,hA,hW,?_⟩
    intro h l hl hh
    have hp : 0 < l := NeZero.pos l
    have hWone : 1 ≤ W := by linarith
    let E := (h*l).primeFactors
    have hEl : ∀ p, p.Prime → p ∣ l → p ∈ E :=
      fun p hpp hd => Nat.mem_primeFactors.mpr
        ⟨hpp,dvd_mul_of_dvd_right hd h,(Nat.mul_pos hh hp).ne'⟩
    obtain ⟨B,hB,hb⟩ := hb h l hh
    obtain ⟨C,hC,hc⟩ := center h hh l E hEl W hWone
    refine ⟨B + 4 * 0 + 2 * C + 19,by positivity,?_⟩
    filter_upwards [hb,hc,QaI W (by linarith)] with y hy hc hw
    intro X hX b
    have hy1 : 1 ≤ y := by linarith [hw.1]
    let J := Qaa W y
    let η := Real.exp (-(J : ℝ))
    let P := Qac E (y ^ (199/200:ℝ)) W J
    let Q := Qad E y
    let S := Qam (Qae P) Q y η
    let M := Qai Q * ∏ j, Qaj (P j)
    let r := ∑ j ∈ Qab y η, canonicalRawBin h l b E W y η X j
    obtain ⟨hS,hM,hm,hret⟩ : 0<S ∧ 0≤M ∧ M/2≤S ∧ ‖r‖/S ≤ B*η := hy X hX b
    have hc' : ‖r-(S:ℂ)*Qaf h l b X‖ ≤
        C*η⁻¹*2^J*y^(-1/20:ℝ)*M + S*(2*η+1/X) :=
      hc hy1 X (hw.2.2.2.2 A hA X hX).1 η hw.2.2.1 hw.2.2.2.1 b
    have hη : 0 < η := Real.exp_pos _
    refine QaF r r _ S M η B 0 C (1/X) hS hM hη.le hB.le le_rfl hC.le hm
      (Qa5 y W X A hy1 hWone (by omega) hX) hret ?_ (hc'.trans ?_)
    · rw [sub_self,norm_zero]
      positivity
    · apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ hM
      have hinv : η⁻¹ = Real.exp (J:ℝ) := by unfold η; rw [Real.exp_neg,inv_inv]
      rw [mul_assoc C, mul_assoc C, hinv]
      exact mul_le_mul_of_nonneg_left
        (Qa3 y W J hy1 hWone (QaW y W hy1 hWone)).1 hC.le
  apply QaO
  obtain ⟨A, W, hA, hW, hb⟩ := bound
  have hAp : 0 < A := by omega
  have hWp : 0 < W := by linarith
  let c : ℝ := 1 / (1200 * W * A)
  refine ⟨c, QaT W A hWp hAp, ?_⟩
  intro h l b hh hl
  let : NeZero l := ⟨by omega⟩
  obtain ⟨C, hC, hb⟩ := hb h l hh
  refine ⟨C * Real.exp 1, by positivity, ?_⟩
  filter_upwards [(QaM A hAp).eventually hb,
    eventually_ge_atTop (Real.exp 1)] with X hb hX
  have hXone : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hX
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hm := hb X (by rw [QaL X A hXone (by omega)]) b
  rw [Qa0, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hXp] at hm
  have hs := mul_le_mul_of_nonneg_left (QaY X W A hX hWp hAp) hC.le
  have hm' := (div_le_iff₀ hXp).mp (hm.trans hs)
  change ‖progressionSum liouville liouville h l b ⌊X⌋₊‖ ≤ _
  convert! hm' using 1; ring
