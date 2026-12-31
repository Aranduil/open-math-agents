import OMAReductions.R_oeis_a349229_R1_H4_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
def Multiplicative (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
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
theorem Qeg : Multiplicative liouville := by
  intro m n _ _ _
  exact liouville_mul m n
theorem Qbc : OneBounded liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, liouville_sq hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]
end TPC
end OAI
namespace OAI
namespace TPC
open scoped ComplexConjugate
open Filter Finset
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)
noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
open MeasureTheory
noncomputable def Qag (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)
noncomputable def Qau (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * Qag α n
noncomputable def QaZ (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖Qau b H α y‖
noncomputable def Qer (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))
noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))
def QbJ (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Qer X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X
def QcK : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, QbJ b X H M → ∀ α : ℝ,
        QaZ b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)
def QaF : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    QaZ liouville X H α ≤
      C * (H : ℝ) * (X : ℝ) * mrtShortError X H
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
theorem QcN (α β : ℝ) (n : ℕ) :
    Qag (α + β) n = Qag α n * Qag β n := by
  unfold Qag
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem Qgu (l : ℕ) [NeZero l] (a : ZMod l) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod l)) = Qag ((a.val : ℝ) / l) n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold Qag
  congr 1
  push_cast
  ring
theorem Qg0 (l : ℕ) [NeZero l] (n b : ZMod l) :
    (if n = b then (1 : ℂ) else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (a * (n - b)) := by
  classical
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne l
  by_cases h : n = b
  · simp [h, hlc]
  · simp [h, sub_ne_zero.mpr h]
theorem Qfp (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    (∑ n ∈ S, if (n : ZMod l) = b then v n * Qag α n else 0) =
      (l : ℂ)⁻¹ * ∑ a : ZMod l, ZMod.stdAddChar (-(a * b)) *
        ∑ n ∈ S, v n * Qag (α + (a.val : ℝ) / l) n := by
  classical
  have hi (n : ℕ) :
      (if (n : ZMod l) = b then v n * Qag α n else 0) =
        (l : ℂ)⁻¹ * ∑ a : ZMod l,
          ZMod.stdAddChar (-(a * b)) * (v n * Qag (α + (a.val : ℝ) / l) n) := by
    have h := congrArg (fun z : ℂ => z * (v n * Qag α n))
      (Qg0 l (n : ZMod l) b)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [QcN, ← Qgu l a n]
    have hm : a * ((n : ZMod l) - b) = -(a * b) + a * n := by ring
    rw [hm, AddChar.map_add_eq_mul]
    ring
  simp_rw [hi]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
theorem Qez (S : Finset ℕ) (v : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (α : ℝ) :
    ‖∑ n ∈ S, if (n : ZMod l) = b then v n * Qag α n else 0‖ ≤
      (l : ℝ)⁻¹ * ∑ a : ZMod l,
        ‖∑ n ∈ S, v n * Qag (α + (a.val : ℝ) / l) n‖ := by
  rw [Qfp, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg l))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, le_refl]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qcz (b : ℕ → ℂ) (D : ℕ) (α : ℝ)
    (v : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (v : ℝ) (v + 1)) :
    Qau b D α y = Qau b D α v := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg v).trans hy.1
  have hf := Nat.floor_eq_on_Ico v y hy
  unfold Qau
  rw [Nat.floor_add_natCast hy0, hf, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D, Nat.floor_natCast]
lemma shortExponentialSum_unit_integrable (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    IntervalIntegrable (fun y => ‖Qau b D α y‖)
      volume (v : ℝ) (v + 1) := by
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => ‖Qau b D α v‖) volume (v : ℝ) (v + 1)).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le (by linarith : (v : ℝ) ≤ v + 1)] at hy
  exact congrArg norm (Qcz b D α v ⟨hy.1.le, hy.2⟩).symm
lemma Qec (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    (∫ y in (v : ℝ)..(v + 1), ‖Qau b D α y‖) =
      ‖Qau b D α v‖ := by
  calc
    _ = ∫ _y in (v : ℝ)..(v + 1), ‖Qau b D α v‖ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro y hy
      exact congrArg norm (Qcz b D α v ⟨hy.1.le, hy.2⟩)
    _ = _ := by simp
theorem Qcy (b : ℕ → ℂ) (X D : ℕ) (α : ℝ) :
    QaZ b X D α =
      ∑ v ∈ range X, ‖Qau b D α v‖ := by
  unfold QaZ
  symm
  calc
    _ = ∑ v ∈ range X, ∫ y in (v : ℝ)..((v + 1 : ℕ) : ℝ),
        ‖Qau b D α y‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Qec b D α v).symm
    _ = _ := by
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => (n : ℝ)) (n := X)
          (fun v _ => by simpa only [Nat.cast_add, Nat.cast_one] using
            shortExponentialSum_unit_integrable b D α v))
theorem Qgy (b : ℕ → ℂ) (Y D : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖Qau b D α (v + 1 : ℕ)‖) ≤
      QaZ b (Y + 1) D α := by
  rw [Qcy, sum_range_succ']
  exact le_add_of_nonneg_right (norm_nonneg _)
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
lemma Qbu (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qau b D α v =
      ∑ n ∈ Icc (v + 1) (v + D), b n * Qag α n := by
  simp only [Qau, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D]
lemma QcO (α : ℝ) (m n : ℕ) :
    Qag α (m + n) = Qag α m * Qag α n := by
  unfold Qag
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma Qce (α : ℝ) (n : ℕ) : ‖Qag α n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
noncomputable def shortWindowSum (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ range D, b (v + m + 1) * Qag α (m + 1)
lemma Qgg (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qau b D α v = Qag α v * shortWindowSum b D α v := by
  rw [Qbu, sum_Icc_shift]
  unfold shortWindowSum
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [show v + m + 1 = v + (m + 1) by omega, QcO]
  ring
lemma QeC (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖Qau b D α v‖ = ‖shortWindowSum b D α v‖ := by
  rw [Qgg, norm_mul, Qce, one_mul]
theorem Qfq (b : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (α K : ℝ)
    (hK : ∀ β : ℝ, QaZ b (Y + 1) D β ≤ K) :
    (∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
      if (n : ZMod l) = a then b n * Qag α n else 0‖) ≤ K := by
  calc
    _ ≤ ∑ v ∈ range Y, (l : ℝ)⁻¹ * ∑ j : ZMod l,
        ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          b n * Qag (α + (j.val : ℝ) / l) n‖ :=
      sum_le_sum (fun v _ => Qez _ b l a α)
    _ = (l : ℝ)⁻¹ * ∑ j : ZMod l, ∑ v ∈ range Y,
        ‖Qau b D (α + (j.val : ℝ) / l) (v + 1 : ℕ)‖ := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro v _
      rw [Qbu]
    _ ≤ (l : ℝ)⁻¹ * ∑ _j : ZMod l, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun j _ =>
        (Qgy b Y D _).trans (hK _))
    _ = K := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
      field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaC (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
lemma Qe9 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) S.powerset := by
  intro U hU V hV heq
  have hU' : U ⊆ S := mem_powerset.mp hU
  have hV' : V ⊆ S := mem_powerset.mp hV
  have hprimeU : ∀ p ∈ U, Nat.Prime p := fun p hp => hS p (hU' hp)
  have hprimeV : ∀ p ∈ V, Nat.Prime p := fun p hp => hS p (hV' hp)
  have hfactors := congrArg Nat.primeFactors heq
  simpa only [Nat.primeFactors_prod hprimeU, Nat.primeFactors_prod hprimeV] using hfactors
lemma Qbt (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ QaC S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)
lemma QfQ (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ QaC S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS
theorem QfS (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℝ) :
    (∑ u ∈ QaC S, (∏ p ∈ u.primeFactors, w p) / (u : ℝ)) =
      ∏ p ∈ S, (1 + w p / (p : ℝ)) := by
  unfold QaC
  rw [sum_image (Qe9 S hS)]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, (w p / (p : ℝ)) := by
      apply sum_congr rfl
      intro U hU
      have hUS : U ⊆ S := mem_powerset.mp hU
      rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp)), Nat.cast_prod,
        prod_div_distrib]
    _ = _ := (prod_one_add S).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaf (d n : ℕ) : ℂ := if d ∣ n then 1 else 0
lemma Qck (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    by_cases hn : n = 0
    · simp [hn]
    · have hsub : S ⊆ n.primeFactors := fun p hp => (hS p hp).mem_primeFactors (h p hp) hn
      exact (prod_dvd_prod_of_subset S n.primeFactors (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)
lemma Qev (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, Qaf p n) =
      Qaf (∏ p ∈ S, p) n := by
  by_cases hd : (∏ p ∈ S, p) ∣ n
  · have hp := (Qck S hS n).mp hd
    unfold Qaf
    simp only [hd, ite_true]
    exact prod_eq_one (fun p hpS => if_pos (hp p hpS))
  · have hn : ¬∀ p ∈ S, p ∣ n := fun h => hd ((Qck S hS n).mpr h)
    push Not at hn
    obtain ⟨p, hp, hpn⟩ := hn
    have hz : (∏ p ∈ S, Qaf p n) = 0 :=
      prod_eq_zero hp (by simp [Qaf, hpn])
    rw [hz]
    simp only [Qaf, hd, ite_false]
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)
noncomputable def QaM (u : ℕ → ℂ) (Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D, positivePrefix (fun n => u (n + (m + 1))) Y
theorem Qe4 (u : ℕ → ℂ) (Y m : ℕ) :
    positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y =
      positivePrefix (fun n => u (n + Y)) m - positivePrefix u m := by
  have hsplit : positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m =
      positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
    have h₁ : positivePrefix u (Y + m) =
        positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) Y m
    have h₂ : positivePrefix u (m + Y) =
        positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) m Y
    exact h₁.symm.trans ((congrArg (positivePrefix u) (Nat.add_comm Y m)).trans h₂)
  linear_combination -hsplit
theorem Qbr (u : ℕ → ℂ) (Y : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) : ‖positivePrefix u Y‖ ≤ Y * B := by
  calc
    _ ≤ ∑ v ∈ Finset.range Y, ‖u (v + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ Finset.range Y, B :=
      Finset.sum_le_sum (fun v _ => hu (v + 1) (by omega))
    _ = _ := by simp
theorem Qey (u : ℕ → ℂ) (Y m : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y‖ ≤ 2 * m * B := by
  rw [Qe4]
  calc
    _ ≤ ‖positivePrefix (fun n => u (n + Y)) m‖ + ‖positivePrefix u m‖ :=
      norm_sub_le _ _
    _ ≤ (m : ℝ) * B + m * B := add_le_add
      (Qbr _ _ _ (fun n hn => hu _ (by omega)))
      (Qbr _ _ _ hu)
    _ = _ := by ring
theorem QeE (u : ℕ → ℂ) (Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖QaM u Y D - positivePrefix u Y‖ ≤ 2 * D * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : QaM u Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D,
        (positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y) := by
    simp only [QaM, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ Finset.range D,
        ‖positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ Finset.range D, (2 * D * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply Finset.sum_le_sum
      intro m hm
      apply (Qey u Y (m + 1) B hu).trans
      have hmD : ((m + 1 : ℕ) : ℝ) ≤ D := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
theorem Qex (u : ℕ → ℂ) (Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(QaM u Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (QeE u Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)
def QcJ {ι : Type*} (Z : Finset ι) (w : ι → ℂ) (shift : ι → ℕ)
    (f g : ℕ → ℂ) (l b n : ℕ) : ℂ :=
  ∑ z ∈ Z, w z * (if n % l = b % l then f n * g (n + shift z) else 0)
theorem QeF {ι : Type*} (Z : Finset ι) (w : ι → ℂ)
    (shift : ι → ℕ) (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (l b n : ℕ) (hn : 0 < n) :
    ‖QcJ Z w shift f g l b n‖ ≤ ∑ z ∈ Z, ‖w z‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  by_cases hmod : n % l = b % l
  · simp only [hmod, ite_true, norm_mul]
    have hprod := mul_le_mul (hf n hn) (hg _ (by omega))
      (norm_nonneg (g (n + shift z))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (w z))
  · simp only [hmod, ite_false, mul_zero, norm_zero]
    exact norm_nonneg _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcj (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm
theorem QbV (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => Qaf u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [Qcj, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [Qaf, hn, ite_true, ite_false,
        one_mul, zero_mul]
    _ = ∑ z ∈ Icc 1 (X / u), F (u * z) := by
      symm
      apply sum_bij (fun z _ => u * z)
      · intro z hz
        obtain ⟨hz₁, hzX⟩ := mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁, ?_⟩, dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hnI
        refine ⟨n / u, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _ := (Qcj (fun z => F (u * z)) (X / u)).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma Qct {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma QfG {D : ℕ} [NeZero D] (A r : ZMod D) :
    residueCount A D r = 1 := by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin D ≃ ZMod D :=
    { toFun := fun i => (i.val : ZMod D)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  change (∑ i : Fin D, (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0)]
  have htest (j : ZMod D) : A + j = r ↔ j = r - A := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp
lemma QfF {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, Qct, ih, QfG]
lemma QfH {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : residueCount A N r = if (r - A).val < N then 1 else 0 := by
  unfold residueCount
  have htest (j : ℕ) (hj : j ∈ Finset.range N) :
      A + (j : ZMod D) = r ↔ j = (r - A).val := by
    have hjD : j < D := (Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq : (j : ZMod D) = r - A := by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N, if j = (r - A).val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0 := by simp
theorem QfE {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := Qct A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, QfF] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    QfH A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem QfD {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(residueCount A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hrem₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := by positivity
  have hrem₁ : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) / D := div_nonneg hrem₀ hD.le
  have hdiv₁ : ((N % D : ℕ) : ℝ) / D < 1 := (div_lt_one hD).mpr hrem₁
  have hquot : (N : ℝ) / D = (N / D : ℕ) + ((N % D : ℕ) : ℝ) / D := by
    have hN : (N : ℝ) = (D : ℝ) * (N / D : ℕ) + (N % D : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [QfE, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def QaL {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma QfI {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) :
    ∑ r : ZMod D, residueCount A N r = N := by
  unfold residueCount
  rw [Finset.sum_comm]
  simp
lemma QfM {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    ∑ r : ZMod D, QaL A N r = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [QaL, ← Finset.sum_div, ← Nat.cast_sum, QfI]
  exact div_self hN'
lemma QfL {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |QaL A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : QaL A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold QaL
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (QfD A r N) hN'.le
noncomputable def Qcu {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |QaL A N r - 1 / (D : ℝ)|) / 2
theorem QfP {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : Qcu A N ≤ (D : ℝ) / (2 * N) := by
  unfold Qcu
  have hsum : (∑ r : ZMod D, |QaL A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |QaL A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => QfL A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def QaI {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
lemma Qb2 {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * QaI f g := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (f x * u x - g x * u x)| = |∑ x, (f x - g x) * u x| := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, |(f x - g x) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x - g x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2 * QaI f g := by unfold QaI; ring
instance Qg1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
namespace FiniteLaw
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
noncomputable def average (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x
noncomputable def probability (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)
lemma average_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]
lemma average_product (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.product ν).average f = μ.average (fun x => ν.average (fun y => f (x, y))) := by
  simp only [average, product, Fintype.sum_prod_type, mul_sum, mul_assoc]
lemma Qfm (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma Qfl (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb0 {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ ν₁ : FiniteLaw α) (μ₂ ν₂ : FiniteLaw β) :
    QaI (μ₁.product μ₂).weight (ν₁.product ν₂).weight ≤
      QaI μ₁.weight ν₁.weight + QaI μ₂.weight ν₂.weight := by
  have hpoint (x : α) (y : β) :
      |μ₁.weight x * μ₂.weight y - ν₁.weight x * ν₂.weight y| ≤
        |μ₁.weight x - ν₁.weight x| * μ₂.weight y +
          ν₁.weight x * |μ₂.weight y - ν₂.weight y| := by
    calc
      _ = |(μ₁.weight x - ν₁.weight x) * μ₂.weight y +
          ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := by congr 1; ring
      _ ≤ |(μ₁.weight x - ν₁.weight x) * μ₂.weight y| +
          |ν₁.weight x * (μ₂.weight y - ν₂.weight y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (μ₂.nonneg y),
        abs_of_nonneg (ν₁.nonneg x)]
  have hsum := sum_le_sum (fun x (_ : x ∈ (univ : Finset α)) =>
    sum_le_sum (fun y (_ : y ∈ (univ : Finset β)) => hpoint x y))
  have heq : (∑ x : α, ∑ y : β,
      (|μ₁.weight x - ν₁.weight x| * μ₂.weight y +
        ν₁.weight x * |μ₂.weight y - ν₂.weight y|)) =
      (∑ x, |μ₁.weight x - ν₁.weight x|) +
        ∑ y, |μ₂.weight y - ν₂.weight y| := by
    simp only [sum_add_distrib, ← mul_sum, μ₂.total, mul_one]
    rw [← sum_mul, ν₁.total, one_mul]
  rw [heq] at hsum
  unfold QaI
  simp only [FiniteLaw.product, Fintype.sum_prod_type]
  exact (div_le_div_of_nonneg_right hsum (by norm_num)).trans_eq (add_div _ _ 2)
noncomputable def uniformZModLaw (D : ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _ := 1 / D
  nonneg _ := by positivity
  total := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne D]
noncomputable def Qan {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) : FiniteLaw (ZMod D) where
  weight := QaL A N
  nonneg _ := by unfold QaL; positivity
  total := QfM A N hN
lemma Qbp {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    QaI (Qan A N hN).weight (uniformZModLaw D).weight ≤
      (D : ℝ) / (2 * N) :=
  QfP A N hN
lemma Qee {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (Qan A N hN).average f =
      (∑ j ∈ range N, f (A + (j : ZMod D))) / N := by
  unfold FiniteLaw.average Qan QaL residueCount
  simp only [div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul]
  simp
noncomputable def residueCubeLaw {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (Qan A.1 N hN).product
    ((Qan A.2.1 N hN).product (Qan A.2.2 N hN))
noncomputable def Qaq (D : ℕ) [NeZero D] :
    FiniteLaw (ZMod D × ZMod D × ZMod D) :=
  (uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))
theorem QfK {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N) :
    QaI (residueCubeLaw A N hN).weight (Qaq D).weight ≤
      3 * D / (2 * (N : ℝ)) := by
  have h₁ := Qbp A.1 N hN
  have h₂ := Qbp A.2.1 N hN
  have h₃ := Qbp A.2.2 N hN
  have h₂₃ := Qb0
    (Qan A.2.1 N hN) (uniformZModLaw D)
    (Qan A.2.2 N hN) (uniformZModLaw D)
  have h₁₂₃ := Qb0
    (Qan A.1 N hN) (uniformZModLaw D)
    ((Qan A.2.1 N hN).product (Qan A.2.2 N hN))
    ((uniformZModLaw D).product (uniformZModLaw D))
  change QaI
    ((Qan A.1 N hN).product
      ((Qan A.2.1 N hN).product (Qan A.2.2 N hN))).weight
    ((uniformZModLaw D).product ((uniformZModLaw D).product (uniformZModLaw D))).weight ≤ _
  calc
    _ ≤ 3 * ((D : ℝ) / (2 * N)) := by linarith
    _ = _ := by ring
theorem QfJ {D : ℕ} [NeZero D]
    (A : ZMod D × ZMod D × ZMod D) (N : ℕ) (hN : 0 < N)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    |(residueCubeLaw A N hN).probability E - (Qaq D).probability E| ≤
      3 * D / (N : ℝ) := by
  have hb := Qb2 (residueCubeLaw A N hN).weight
    (Qaq D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := QfK A N hN
  change |(residueCubeLaw A N hN).probability E -
    (Qaq D).probability E| ≤ _ at hb
  calc
    _ ≤ 2 * QaI (residueCubeLaw A N hN).weight
        (Qaq D).weight := hb
    _ ≤ 2 * (3 * D / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qac {D : ℕ} [NeZero D] (x : ZMod D) : ℝ :=
  if x = 0 then 1 else 0
def fourFormBad {D : ℕ} [NeZero D] (x : ZMod D × ZMod D × ZMod D) : Prop :=
  x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 ∨ x.1 + x.2.1 - x.2.2 = 0
lemma QdH {D : ℕ} [NeZero D] (x y z : ZMod D) :
    (if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
      Qac x + Qac y + Qac z +
      Qac (x + y - z) -
      (Qac x * Qac y +
        Qac x * Qac z +
        Qac x * Qac (x + y - z) +
        Qac y * Qac z +
        Qac y * Qac (x + y - z) +
        Qac z * Qac (x + y - z)) +
      (Qac x * Qac y * Qac z +
        Qac x * Qac y *
          Qac (x + y - z) +
        Qac x * Qac z *
          Qac (x + y - z) +
        Qac y * Qac z *
          Qac (x + y - z)) -
      Qac x * Qac y * Qac z *
        Qac (x + y - z) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    by_cases hw : x + y - z = 0 <;>
    simp only [fourFormBad, Qac, hx, hy, hz, hw,
      ite_true, ite_false, true_or, false_or, or_true, or_false] <;> norm_num <;> ring
private lemma QcM {D : ℕ} [NeZero D] (x y : ZMod D) :
    x + y = 0 ↔ y = -x := by
  constructor
  · intro h
    calc
      y = (x + y) - x := by ring
      _ = -x := by rw [h]; ring
  · intro h
    rw [h]
    ring
lemma QdG (D : ℕ) [NeZero D] :
    (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
      if fourFormBad (x, y, z) then (1 : ℝ) else 0) =
        4 * (D : ℝ) ^ 2 - 6 * D + 3 := by
  simp only [QdH, sum_add_distrib, sum_sub_distrib]
  simp [Qac, mul_ite, sub_eq_zero,
    QcM, nsmul_eq_mul, ZMod.card]
  ring
lemma QgW {D : ℕ} [NeZero D]
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (Qaq D).probability E =
      (∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
        if E (x, y, z) then (1 : ℝ) else 0) / (D : ℝ) ^ 3 := by
  unfold FiniteLaw.probability FiniteLaw.average Qaq
    FiniteLaw.product uniformZModLaw
  simp only [Fintype.sum_prod_type]
  simp_rw [← mul_assoc, ← mul_sum]
  ring
noncomputable def QaB (D : ℕ) [NeZero D] : ℝ :=
  (Qaq D).probability fourFormBad
theorem QdE (D : ℕ) [NeZero D] :
    QaB D = (4 * (D : ℝ) ^ 2 - 6 * D + 3) / (D : ℝ) ^ 3 := by
  rw [QaB, QgW, QdG]
lemma QdF (D : ℕ) [NeZero D] : 0 ≤ QaB D :=
  (Qaq D).Qfm fourFormBad
theorem Qb3 (D : ℕ) [NeZero D] :
    4 / (D : ℝ) - 6 / (D : ℝ) ^ 2 ≤ QaB D ∧
      QaB D ≤ 4 / (D : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  rw [QdE]
  constructor
  · apply (le_div_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith
  · apply (div_le_iff₀ (pow_pos hD 3)).mpr
    field_simp
    nlinarith
lemma QeL (D : ℕ) [NeZero D] :
    (uniformZModLaw D).probability (fun x => x = 0) = 1 / (D : ℝ) := by
  simp [FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfC (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨by have := hP p hp; omega,
      Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc
    _ ≤ ∑ p ∈ Ioo 1 (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (P.sup id + 1)
      norm_num at hh
      exact hh
lemma Qcg {ι : Type*} [Fintype ι] (ν : ι → ℝ)
    (hν : ∀ i, ν i ≤ 1) :
    (∏ i, (1 - ν i)) ≤ Real.exp (-(∑ i, ν i)) := by
  calc
    _ ≤ ∏ i, Real.exp (-ν i) := by
      apply prod_le_prod
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh := Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i, -ν i) := (Real.exp_sum univ _).symm
    _ = _ := by rw [sum_neg_distrib]
theorem QdI (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p : P, (1 - QaB (p : ℕ))) ≤
      Real.exp 6 * Real.exp (-4 * ∑ p ∈ P, 1 / (p : ℝ)) := by
  have hν (p : P) : QaB (p : ℕ) ≤ 1 :=
    (Qaq (p : ℕ)).Qfl fourFormBad
  have hlower : 4 * (∑ p ∈ P, 1 / (p : ℝ)) - 6 ≤
      ∑ p : P, QaB (p : ℕ) := by
    have hs := sum_le_sum (fun (p : P) (_ : p ∈ (univ : Finset P)) =>
      (Qb3 (p : ℕ)).1)
    have he₁ : (∑ p : P, 4 / (p : ℝ)) = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 4 / (p : ℝ))]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    have he₂ : (∑ p : P, 6 / (p : ℝ) ^ 2) = 6 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
        (fun p => 6 / (p : ℝ) ^ 2)]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
    rw [sum_sub_distrib, he₁, he₂] at hs
    have hsq := QfC P hP
    linarith
  calc
    _ ≤ Real.exp (-(∑ p : P, QaB (p : ℕ))) :=
      Qcg _ hν
    _ ≤ Real.exp (6 - 4 * ∑ p ∈ P, 1 / (p : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring
theorem QeM (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := Qcg (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh
theorem QeN (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp C * L ^ (-99 / 100 : ℝ) := by
  apply (QeM P hP).trans
  calc
    _ ≤ Real.exp (C - (99 / 100 : ℝ) * Real.log L) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hL, ← Real.exp_add]; congr 1; ring
theorem QdJ (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, 2 ≤ p) (L C : ℝ) (hL : 0 < L)
    (hprime : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ)) :
    (∏ p : P, (1 - QaB (p : ℕ))) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) := by
  apply (QdI P hP).trans
  calc
    _ ≤ Real.exp 6 * Real.exp (4 * C - (99 / 25 : ℝ) * Real.log L) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.rpow_def_of_pos hL, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def QaG : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma QbH (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QcB (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
lemma Qgo (y : ℝ) (hy : 0 ≤ y) :
    ((sievePrimesUpTo y).card : ℝ) ≤ y := by
  have hs : sievePrimesUpTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(QbH y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc : (sievePrimesUpTo y).card ≤ ⌊y⌋₊ := by
    simpa using card_le_card hs
  exact (show ((sievePrimesUpTo y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)
theorem QaG.rough_scale (hM : QaG) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      (99 / 100 : ℝ) * Real.log L - C ≤
        ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) ∧
      (∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ)) ≤
        (5 / 4 : ℝ) * Real.log L := by
  obtain ⟨C, hC⟩ := hM
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C, hC₀, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (4 * C + 1))] with L hL
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by linarith)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 4 * C + 1 ≤ Real.log L := by
    rw [← Real.log_exp (4 * C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hy : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
  have hm := abs_le.mp (hC (Real.exp (L ^ (99 / 100 : ℝ))) hy)
  rw [Real.log_exp, Real.log_rpow hLp] at hm
  constructor <;> linarith [Real.log_nonneg hL₁]
end TPC
end OAI
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
end Issue1584
namespace Mertens
open _root_.Real Erdos970.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log
lemma Qbv {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert! MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem QcC {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    QcC ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, QcC]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem QcD (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma QbL :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma Qbq :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Qcb :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma QcE :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Qb6 :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Qcb Qbq QcE
private lemma Qd9 :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Qcb Qbq QcE]
  ring_nf
private lemma QgB :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact QbL.summable_of_integrableOn_Ioi_zero Qb6 Qbq
private lemma Qgv :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact QbL.tsum_add_one_le_integral Qb6 Qbq
  _ = _ := by
    exact Qd9
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact QgB.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [Qgv]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem Qgw {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ Qgw  hx⟩
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma QbI {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qbv hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← QbI (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← QbI (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← QbI (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem Qbn {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem Qbi {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (Qbn c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma Qeb {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma Qed {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem Qb5 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Qbn c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
end LogZetaInteg
end
section
open MeasureTheory Set
end
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem Qgz (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qbv (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qbv (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [QcD]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qbv (Nat.le_floor (by grind)) (by simp), ← sum_filter, QcD]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Qeb hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (Qbi (by rfl)) (Qbi hx)]
      ring
  · exact Qed hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact Qbi (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qbn (-2 - E₁) hx)
            (Qbi hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := Qb5 (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qbi hx)
            (Qbn (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := Qb5 (log 4 + 4) hx
    grw [this]
    grind
theorem QgA : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [Qgz]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant
noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
end Mertens
end Erdos970
namespace OAI
namespace TPC
open Finset
lemma Qgp (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem Qe8 : QaG := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.QgA
  refine ⟨C, fun x hx => ?_⟩
  rw [Qgp]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def QaP (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)
noncomputable def Qcd (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, Qcd one p
noncomputable def Qbg (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  QaP one x \ E
noncomputable def Qa5 (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Qbg E one x, Real.log p
def Qaj : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
lemma Qeq (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ QaP one x, Real.log p := by
  simp [modFiveTheta, QaP, Qcd, sum_filter]
lemma Qep {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ QaP one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2
lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
lemma Qdf (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |Qa5 E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [Qeq]
  have he : Qa5 E one x -
      (∑ p ∈ QaP one x, Real.log p) =
      -(∑ p ∈ QaP one x ∩ E, Real.log p) := by
    unfold Qa5 Qbg
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : QaP one x ∩ E ⊆ QaP one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => log_nat_nonneg p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => log_nat_nonneg p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qax (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem Qc6 (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (Qax c b - α * b) -
      f a * (Qax c a - α * a) -
      ∫ t in a..b, deriv f t * (Qax c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * Qax c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * Qax c b - f a * Qax c a -
      ∫ t in a..b, deriv f t * Qax c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (Qax c t - α * t)) =
      (∫ t in a..b, deriv f t * Qax c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x
def Qam {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x
noncomputable def Qa1 {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if Qam E S x then 1 else 0
noncomputable def QaU {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * Qa1 P E j x
lemma Qdn {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    Qa1 P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => Qam E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [Qam]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold Qa1
  rw [← sum_filter, hfilter]
  simp
lemma QcF {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaU P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [QaU, Qdn]
lemma QbO {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]
lemma Qcr (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))
lemma QbK (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
lemma Qdm (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [QbK]
  | succ k =>
      rw [Qcr k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity
lemma QeK (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [QbK]
  | succ k =>
      rw [Qcr k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem QcQ {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ QaU P E (2 * r) x := by
  rw [QcF, QbO]
  simpa using Qdm (P.filter (fun i => E i x)).card r
theorem QcR {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaU P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [QcF, QbO]
  simpa using QeK (P.filter (fun i => E i x)).card r
lemma QgF {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaU P E (2 * r + 1) x =
      QaU P E (2 * r) x - Qa1 P E (2 * r + 1) x := by
  unfold QaU
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring
theorem QcT {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaU P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        Qa1 P E (2 * r + 1) x := by
  have hh := QcR P E r x
  rw [QgF] at hh
  linarith
noncomputable def Qa2 {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (Qam E S)
noncomputable def QaN {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * Qa2 μ P E j
lemma QbM {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (Qa1 P E j) = Qa2 μ P E j := by
  unfold Qa1 Qa2 FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
lemma QbN {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (QaU P E r) = QaN μ P E r := by
  unfold QaU QaN FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (Qa1 P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [QbM]
theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ QaN μ P E (2 * r) := by
  rw [← QbN]
  exact μ.average_mono (QcQ P E r)
theorem QcS {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    QaN μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      Qa2 μ P E (2 * r + 1) := by
  rw [← QbN, ← QbM]
  have hh := μ.average_mono (QcT P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh
noncomputable def Qa9 {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S
lemma QgG {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (Qam E S) -
        ν.probability (Qam F S)| ≤ err S) :
    QaN μ P E r ≤ QaN ν P F r +
      Qa9 P err r := by
  have heq : QaN μ P E r - QaN ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (Qam E S) -
          ν.probability (Qam F S)) := by
    simp only [QaN, Qa2, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : QaN μ P E r - QaN ν P F r ≤
      Qa9 P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (Qam E S) -
          ν.probability (Qam F S))| := le_abs_self _
      _ = |μ.probability (Qam E S) -
          ν.probability (Qam F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem QcU {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (Qam E S) -
        ν.probability (Qam F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      Qa2 ν P F (2 * r + 1) + Qa9 P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := QgG μ ν P E F (2 * r) err herr
  have h₃ := QcS ν P F r
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def QaA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma Qdh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (QaA μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, QaA, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qbm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (QaA μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  unfold probability
  calc
    _ = (QaA μ).average
        (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := Qdh μ
      (fun i x => if E i x then (1 : ℝ) else 0)
lemma Qfk {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E := by
  have hsum : μ.probability E + μ.probability (fun x => ¬E x) = 1 := by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x, μ.weight x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith
lemma QbU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (S : Finset ι) :
    (QaA μ).probability (Qam (fun i x => E i (x i)) S) =
      ∏ i ∈ S, (μ i).probability (E i) := by
  have he : Qam (fun i (x : ∀ i, A i) => E i (x i)) S =
      (fun (x : ∀ i, A i) => ∀ i, i ∈ S → E i (x i)) := rfl
  rw [he, Qbm μ (fun i a => i ∈ S → E i a)]
  have hi (i : ι) : (μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1 := by
    by_cases h : i ∈ S
    · simp [h]
    · simp [probability, h]
  simp only [hi]
  simp
lemma Qdi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (QaA μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i, (1 - (μ i).probability (E i)) := by
  have he : avoidsEvents univ (fun i (x : ∀ i, A i) => E i (x i)) =
      (fun (x : ∀ i, A i) => ∀ i, ¬E i (x i)) := by funext x; simp [avoidsEvents]
  rw [he, Qbm μ (fun i a => ¬E i a)]
  simp only [Qfk]
end FiniteLaw
noncomputable def Qaw {ι : Type*} (P : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ i ∈ S, a i
lemma QdY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (P : Finset ι) (j : ℕ) :
    Qa2 (FiniteLaw.QaA μ) P
      (fun i x => E i (x i)) j = Qaw P
        (fun i => (μ i).probability (E i)) j := by
  simp only [Qa2, Qaw,
    FiniteLaw.QbU]
theorem Qdk {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    Qaw P a j ≤ Real.exp (t * ∑ i ∈ P, a i) / t ^ j := by
  have hm : t ^ j * Qaw P a j =
      ∑ S ∈ P.powersetCard j, ∏ i ∈ S, t * a i := by
    unfold Qaw
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
  have hsub : P.powersetCard j ⊆ P.powerset := by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb : t ^ j * Qaw P a j ≤ Real.exp (t * ∑ i ∈ P, a i) := by
    rw [hm]
    calc
      _ ≤ ∑ S ∈ P.powerset, ∏ i ∈ S, t * a i := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro S hS _
        exact prod_nonneg (fun i hi => mul_nonneg ht.le
          (ha i ((mem_powerset.mp hS) hi)))
      _ = ∏ i ∈ P, (1 + t * a i) := (prod_one_add P).symm
      _ ≤ ∏ i ∈ P, Real.exp (t * a i) := by
        apply prod_le_prod
        · intro i hi
          exact add_nonneg zero_le_one (mul_nonneg ht.le (ha i hi))
        · intro i _
          linarith [Real.add_one_le_exp (t * a i)]
      _ = Real.exp (∑ i ∈ P, t * a i) := (Real.exp_sum P _).symm
      _ = _ := by rw [mul_sum]
  exact (le_div_iff₀ (pow_pos ht j)).mpr (by simpa [mul_comm] using hb)
lemma Qdl {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) :
    Qaw P a j ≤ Real.exp (2 * ∑ i ∈ P, a i) / (2 : ℝ) ^ j :=
  Qdk P a ha j 2 (by norm_num)
theorem QbW {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hmass : (∑ i ∈ P, a i) ≤ 5 * Real.log L)
    (hj : 220 * Real.log L ≤ (j : ℝ)) :
    Qaw P a j ≤ L ^ (-100 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  apply (Qdl P a ha j).trans
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
    ← Real.exp_sub, Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder : 110 * Real.log L ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ = (220 * Real.log L) * (1 / 2 : ℝ) := by ring
      _ ≤ (j : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith
theorem Qb1 {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (actual : FiniteLaw α) (E : ι → α → Prop)
    (laws : ∀ i, FiniteLaw (A i)) (bad : ∀ i, A i → Prop)
    (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ (univ : Finset ι).powerset, S.card ≤ 2 * r →
      |actual.probability (Qam E S) -
        ∏ i ∈ S, (laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i, (1 - (laws i).probability (bad i))) +
      Qaw univ (fun i => (laws i).probability (bad i)) (2 * r + 1) +
      Qa9 univ err (2 * r) := by
  have hh := QcU actual (FiniteLaw.QaA laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.QbU]
      exact herr S hS hcard)
  simpa only [FiniteLaw.Qdi, QdY] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qcp {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)
noncomputable def sieveCubeCRT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) :
    (ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) ≃
      (∀ i, ZMod (s i) × ZMod (s i) × ZMod (s i)) where
  toFun x i := (ZMod.prodEquivPi s hcop x.1 i,
    ZMod.prodEquivPi s hcop x.2.1 i, ZMod.prodEquivPi s hcop x.2.2 i)
  invFun y := ((ZMod.prodEquivPi s hcop).symm (fun i => (y i).1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.1),
    (ZMod.prodEquivPi s hcop).symm (fun i => (y i).2.2))
  left_inv x := by
    apply Prod.ext
    · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.1
    · apply Prod.ext
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.1
      · exact (ZMod.prodEquivPi s hcop).symm_apply_apply x.2.2
  right_inv y := by
    funext i
    apply Prod.ext
    · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).1)) i
    · apply Prod.ext
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.1)) i
      · exact congrFun ((ZMod.prodEquivPi s hcop).apply_symm_apply (fun i => (y i).2.2)) i
lemma QgX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.QaA (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.QaA, one_div,
    prod_inv_distrib, Nat.cast_prod]
lemma QgT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (x : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i)) :
    (Qaq (∏ i, s i)).weight x =
      (FiniteLaw.QaA (fun i => Qaq (s i))).weight
        (sieveCubeCRT s hcop x) := by
  simp only [Qaq, FiniteLaw.product, uniformZModLaw,
    FiniteLaw.QaA, prod_mul_distrib, one_div, prod_inv_distrib, Nat.cast_prod]
theorem Qgk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.QaA (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.Qcp _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (QgX s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.Qbm
      (fun i => uniformZModLaw (s i)) E
theorem Qgi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    (Qaq (∏ i, s i)).probability
      (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)) =
      ∏ i, (Qaq (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.QaA (fun i => Qaq (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.Qcp _ _ (sieveCubeCRT s hcop)
        (QgT s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.Qbm
      (fun i => Qaq (s i)) E
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
lemma QcG {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qas (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]
lemma QcH {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Qas α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, Qas, ← mul_sum, uniformAverage]
  ring
lemma Qbo {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (Qan A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [Qee]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm
lemma QgS {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (f : (ZMod D × ZMod D × ZMod D) → ℝ) :
    (Qas (Fin N × Fin N × Fin N)).average
      (fun j => f (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).average f := by
  let μ₁ := Qan A.1 N (NeZero.pos N)
  let μ₂ := Qan A.2.1 N (NeZero.pos N)
  let μ₃ := Qan A.2.2 N (NeZero.pos N)
  have h₃ (i j : Fin N) :
      uniformAverage (fun k : Fin N => f (A.1 + (i.val : ZMod D),
        A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D))) =
      μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z)) :=
    (Qbo A.2.2 N (NeZero.pos N)
      (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))).symm
  have h₂ (i : Fin N) :
      uniformAverage (fun j : Fin N =>
        μ₃.average (fun z => f (A.1 + (i.val : ZMod D), A.2.1 + (j.val : ZMod D), z))) =
      μ₂.average (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z))) :=
    (Qbo A.2.1 N (NeZero.pos N)
      (fun y => μ₃.average (fun z => f (A.1 + (i.val : ZMod D), y, z)))).symm
  have hprod (i : Fin N) := QcG
    (fun (j k : Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (j.val : ZMod D), A.2.2 + (k.val : ZMod D)))
  rw [QcH, QcG
    (fun (i : Fin N) (jk : Fin N × Fin N) => f (A.1 + (i.val : ZMod D),
      A.2.1 + (jk.1.val : ZMod D), A.2.2 + (jk.2.val : ZMod D)))]
  simp_rw [hprod, h₃, h₂]
  change _ = (μ₁.product (μ₂.product μ₃)).average f
  rw [FiniteLaw.average_product]
  simp_rw [FiniteLaw.average_product]
  exact (Qbo A.1 N (NeZero.pos N)
    (fun x => μ₂.average (fun y => μ₃.average (fun z => f (x, y, z))))).symm
lemma QgU {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D × ZMod D × ZMod D)
    (E : (ZMod D × ZMod D × ZMod D) → Prop) :
    (Qas (Fin N × Fin N × Fin N)).probability
      (fun j => E (A.1 + (j.1.val : ZMod D),
        A.2.1 + (j.2.1.val : ZMod D), A.2.2 + (j.2.2.val : ZMod D))) =
      (residueCubeLaw A N (NeZero.pos N)).probability E :=
  QgS A (fun z => if E z then 1 else 0)
theorem Qgj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i) × ZMod (∏ i, s i) × ZMod (∏ i, s i))
    (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) :
    |(Qas (Fin N × Fin N × Fin N)).probability
        (fun j => ∀ i, E i (sieveCubeCRT s hcop
          (A.1 + (j.1.val : ZMod (∏ i, s i)),
            A.2.1 + (j.2.1.val : ZMod (∏ i, s i)),
            A.2.2 + (j.2.2.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (Qaq (s i)).probability (E i)| ≤
      3 * (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [QgU A (fun x => ∀ i, E i (sieveCubeCRT s hcop x i)),
    ← Qgi s hcop E]
  exact QfJ A N (NeZero.pos N) _
lemma QgV {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (Qas (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (Qan A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [QcH, Qbo]
lemma Qef {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(Qan A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := Qb2 (Qan A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := Qbp A N hN
  change |(Qan A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * QaI (Qan A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
theorem Qgl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(Qas (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [QgV A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← Qgk s hcop E]
  exact Qef A N (NeZero.pos N) _
lemma Qgm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (a b c : ℕ) (i : ι) :
    sieveCubeCRT s hcop (a, b, c) i =
      ((a : ZMod (s i)), (b : ZMod (s i)), (c : ZMod (s i))) := by
  simp [sieveCubeCRT, ZMod.prodEquivPi_apply,
    ZMod.cast_natCast (dvd_prod_of_mem s (mem_univ i))]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcx {ι : Type*} [DecidableEq ι]
    (s : ι → ℕ) (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (S : Finset ι) :
    Pairwise (fun i j : S => (s i).Coprime (s j)) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem Qgt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (S : Finset ι) :
    |(Qas (Fin N)).probability
        (Qam (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S) -
      ∏ i ∈ S, (uniformZModLaw (s i)).probability (E i)| ≤
        (∏ i ∈ S, (s i : ℝ)) / N := by
  let q : S → ℕ := fun i => s i
  have hc := Qcx s hcop S
  have hmap (j : Fin N) (i : S) :
      ZMod.prodEquivPi q hc ((A : ZMod (∏ i, q i)) + (j.val : ZMod (∏ i, q i))) i =
        ((A + j.val : ℕ) : ZMod (s i)) := by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply, map_natCast]
  have hh := Qgl q hc (A : ZMod (∏ i, q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N => ∀ i : S, E i ((A + j.val : ℕ) : ZMod (s i))) =
      Qam (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S := by
    funext j
    simp only [Qam, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformZModLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  exact hh
theorem Qgs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) (S : Finset ι) :
    |(Qas (Fin N × Fin N × Fin N)).probability
        (Qam (fun i (j : Fin N × Fin N × Fin N) => E i
          (((A.1 + j.1.val : ℕ) : ZMod (s i)),
            ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
            ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) S) -
      ∏ i ∈ S, (Qaq (s i)).probability (E i)| ≤
        3 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ) := by
  let q : S → ℕ := fun i => s i
  have hc := Qcx s hcop S
  have hmap (j : Fin N × Fin N × Fin N) (i : S) :
      sieveCubeCRT q hc
        ((A.1 : ZMod (∏ i, q i)) + (j.1.val : ZMod (∏ i, q i)),
          (A.2.1 : ZMod (∏ i, q i)) + (j.2.1.val : ZMod (∏ i, q i)),
          (A.2.2 : ZMod (∏ i, q i)) + (j.2.2.val : ZMod (∏ i, q i))) i =
        (((A.1 + j.1.val : ℕ) : ZMod (s i)),
          ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))) := by
    simp only [← Nat.cast_add]
    exact Qgm q hc _ _ _ i
  have hh := Qgj q hc
    ((A.1 : ZMod (∏ i, q i)), (A.2.1 : ZMod (∏ i, q i)), (A.2.2 : ZMod (∏ i, q i))) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N × Fin N × Fin N => ∀ i : S, E i
      (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) =
      Qam (fun i (j : Fin N × Fin N × Fin N) => E i
        (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i)))) S := by
    funext j
    simp only [Qam, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (Qaq (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdj {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    Qaw P a j ≤ ((P.card : ℝ) * Y) ^ j := by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j, Y ^ j := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
      have hh : (∏ i ∈ S, a i) ≤ ∏ _i ∈ S, Y := by
        exact prod_le_prod (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const, hcard] using hh
    _ = (P.card.choose j : ℝ) * Y ^ j := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) ^ j * Y ^ j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _ := (mul_pow _ _ _).symm
lemma QgE {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), Qaw P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := Qdj P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
lemma Qgn {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    Qa9 P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), Qaw P a j := by
  simp only [Qa9, Qaw, mul_sum]
theorem QcA {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    Qa9 P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [Qgn]
  exact (mul_le_mul_of_nonneg_left (QgE P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (Qas (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        Qaw univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := Qb1 (Qas (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (Qgt s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using QcA univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)
theorem QdB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N]
    (E : ∀ i, (ZMod (s i) × ZMod (s i) × ZMod (s i)) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (Qas (Fin N × Fin N × Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N × Fin N × Fin N) => E i
        (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
          ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))) ≤
      (∏ i, (1 - (Qaq (s i)).probability (E i))) +
        Qaw univ
          (fun i => (Qaq (s i)).probability (E i)) (2 * r + 1) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := Qb1 (Qas (Fin N × Fin N × Fin N))
    (fun i (j : Fin N × Fin N × Fin N) => E i
      (((A.1 + j.1.val : ℕ) : ZMod (s i)), ((A.2.1 + j.2.1.val : ℕ) : ZMod (s i)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (s i))))
    (fun i => Qaq (s i)) E r
    (fun S => 3 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ))
    (fun S _ _ => Qgs s hcop A N E S)
  apply hh.trans
  gcongr
  simpa only [card_univ] using QcA univ (fun i => (s i : ℝ))
    Y 3 hY (by norm_num) (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def avoidsPrimeSet (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬p ∣ n
def Qa3 (P : Finset ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  avoidsPrimeSet P x.1 ∧ avoidsPrimeSet P x.2.1 ∧ avoidsPrimeSet P x.2.2 ∧
    ∀ p ∈ P, ¬(p : ℤ) ∣ (x.1 : ℤ) + x.2.1 - x.2.2
lemma Qcl (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
lemma QbP (P : Finset ℕ) (n : ℕ) :
    avoidsPrimeSet P n ↔ ∀ p : P, (n : ZMod (p : ℕ)) ≠ 0 := by
  simp only [avoidsPrimeSet, Subtype.forall, ne_eq, ZMod.natCast_eq_zero_iff]
lemma QdK (P : Finset ℕ)
    [∀ p : P, NeZero (p : ℕ)] (x : ℕ × ℕ × ℕ) :
    Qa3 P x ↔ ∀ p : P,
      ¬fourFormBad ((x.1 : ZMod (p : ℕ)), (x.2.1 : ZMod (p : ℕ)),
        (x.2.2 : ZMod (p : ℕ))) := by
  have hlast (p : P) :
      ((x.1 : ZMod (p : ℕ)) + (x.2.1 : ZMod (p : ℕ)) - (x.2.2 : ZMod (p : ℕ)) = 0) ↔
      (p : ℤ) ∣ (x.1 : ℤ) + x.2.1 - x.2.2 := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using
      ZMod.intCast_zmod_eq_zero_iff_dvd ((x.1 : ℤ) + x.2.1 - x.2.2) (p : ℕ)
  simp only [Qa3, QbP,
    fourFormBad, not_or, hlast, forall_and, Subtype.forall]
theorem Qf5 (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A N : ℕ) [NeZero N] (r : ℕ) (L C Y : ℝ) (hL : 1 ≤ L) (hY : 0 ≤ Y)
    (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log L)
    (hr : 220 * Real.log L ≤ (2 * r + 1 : ℕ)) :
    (Qas (Fin N)).probability (fun j => avoidsPrimeSet P (A + j.val)) ≤
      Real.exp C * L ^ (-99 / 100 : ℝ) + L ^ (-100 : ℝ) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := QdC (fun p : P => (p : ℕ)) (Qcl P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => avoidsPrimeSet P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, QbP]
  simp only [he, QeL, Fintype.card_coe] at hh
  have hsum : (∑ p : P, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))]
    exact hupper
  have ht := QbW (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) L hL hsum hr
  have hp := QeN P (fun p hp => (hP p hp).two_le)
    L C (zero_lt_one.trans_le hL) hlower
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  exact hh.trans (by gcongr)
theorem Qf2 (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A : ℕ × ℕ × ℕ) (N : ℕ) [NeZero N] (r : ℕ) (L C Y : ℝ)
    (hL : 1 ≤ L) (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y)
    (hlower : (99 / 100 : ℝ) * Real.log L - C ≤ ∑ p ∈ P, 1 / (p : ℝ))
    (hupper : (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L)
    (hr : 220 * Real.log L ≤ (2 * r + 1 : ℕ)) :
    (Qas (Fin N × Fin N × Fin N)).probability (fun j =>
      Qa3 P (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) ≤
      Real.exp (4 * C + 6) * L ^ (-99 / 25 : ℝ) + L ^ (-100 : ℝ) +
        3 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := QdB (fun p : P => (p : ℕ)) (Qcl P hP)
    A N (fun _ => fourFormBad) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N × Fin N × Fin N =>
      fourFormBad (((A.1 + j.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.1 + j.2.1.val : ℕ) : ZMod (p : ℕ)),
        ((A.2.2 + j.2.2.val : ℕ) : ZMod (p : ℕ)))) =
      (fun j => Qa3 P
        (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, QdK]
  change _ ≤ (∏ p : P, (1 - QaB (p : ℕ))) +
    Qaw univ (fun p : P => QaB (p : ℕ)) (2 * r + 1) + _ at hh
  rw [he] at hh
  simp only [Fintype.card_coe] at hh
  have hsum : (∑ p : P, QaB (p : ℕ)) ≤ 5 * Real.log L := by
    calc
      _ ≤ ∑ p : P, 4 / (p : ℝ) :=
        sum_le_sum (fun p _ => (Qb3 (p : ℕ)).2)
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := by
        rw [← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
          (fun p => 4 / (p : ℝ))]
        simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      _ ≤ _ := by linarith
  have ht := QbW (univ : Finset P)
    (fun p => QaB (p : ℕ)) (fun p _ => QdF _)
    (2 * r + 1) L hL hsum hr
  have hp := QdJ P (fun p hp => (hP p hp).two_le)
    L C (zero_lt_one.trans_le hL) hlower
  exact hh.trans (by gcongr)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qdw (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (K * L ^ (99 / 100 : ℝ) * Real.log L - L ^ (199 / 200 : ℝ)) ≤
        L ^ (-100 : ℝ) := by
  have hden : 0 < K + 100 := by linarith
  have hs := (isLittleO_log_rpow_atTop
    (show 0 < (1 / 200 : ℝ) by norm_num)).bound (show 0 < 1 / (K + 100) by positivity)
  filter_upwards [eventually_ge_atTop 1, hs] with L hL hsL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hsL
  have hc : Real.log L * (K + 100) ≤ L ^ (1 / 200 : ℝ) := by
    apply (le_div_iff₀ hden).mp
    convert! hsL using 1
    ring
  have hm := mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg hLp.le (99 / 100 : ℝ))
  have he : L ^ (1 / 200 : ℝ) * L ^ (99 / 100 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hm
  have hx : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlogx : 100 * Real.log L ≤ 100 * L ^ (99 / 100 : ℝ) * Real.log L := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ 100 * Real.log L by positivity)
    nlinarith only [hh]
  rw [Real.rpow_def_of_pos hLp (-100 : ℝ)]
  apply Real.exp_le_exp.mpr
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qgr (X T C C₀ B : ℝ) (R : ℕ)
    (hX : 1 ≤ X) (hT : 1 ≤ T) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hBexp : B ≤ Real.exp (3 * X)) (hR : (R : ℝ) ≤ C * T) :
    C₀ * (R + 1 : ℕ) * B ^ R ≤ Real.exp ((C₀ + 4 * C) * X * T) := by
  have hXT : 1 ≤ X * T := by nlinarith
  have hpow : B ^ R ≤ Real.exp ((R : ℝ) * (3 * X)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB hBexp R
  have hRexp : (R + 1 : ℕ) ≤ Real.exp (R : ℝ) := by
    exact_mod_cast Real.add_one_le_exp (R : ℝ)
  have hCexp : C₀ ≤ Real.exp C₀ := by linarith [Real.add_one_le_exp C₀]
  calc
    _ ≤ Real.exp C₀ * Real.exp (R : ℝ) * Real.exp ((R : ℝ) * (3 * X)) := by
      gcongr
    _ = Real.exp (C₀ + (R : ℝ) + (R : ℝ) * (3 * X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₀ : C₀ ≤ C₀ * (X * T) := by nlinarith
      have h₁ : (R : ℝ) ≤ C * X * T := by
        have hh := mul_le_mul_of_nonneg_left hX (mul_nonneg hC (by linarith : 0 ≤ T))
        nlinarith
      have h₂ := mul_le_mul_of_nonneg_right hR (show 0 ≤ 3 * X by linarith)
      nlinarith
lemma Qgq (X Y n : ℝ) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (_hn : 0 ≤ n) (hnY : n ≤ Y) (hYexp : Y ≤ Real.exp X) :
    n * Y + 1 ≤ Real.exp (3 * X) := by
  have he : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have he₂ : 1 ≤ Real.exp (2 * X) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp X * Real.exp X + 1 := by
      gcongr
      exact hnY.trans hYexp
    _ = Real.exp (2 * X) + 1 := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * X) * Real.exp X := by nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
theorem QbZ (C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y n : ℝ) (N R : ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      (R : ℝ) ≤ C * Real.log L →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      C₀ / (N : ℝ) * (R + 1 : ℕ) * (n * Y + 1) ^ R ≤ L ^ (-100 : ℝ) := by
  have hK : 0 ≤ C₀ + 4 * C + 1 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    Qdw (C₀ + 4 * C + 1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hXT : 1 ≤ L ^ (99 / 100 : ℝ) * Real.log L := by nlinarith
  have hnum := Qgr (L ^ (99 / 100 : ℝ)) (Real.log L) C C₀
    (n * Y + 1) R hX hlog hC hC₀ (by positivity)
    (Qgq _ _ _ hX hY hn hnY hYexp) hR
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hdiv : (1 / (N : ℝ)) ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) by positivity)
    have hc : (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) *
        ((1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ))) = 1 := by
      calc
        _ = Real.exp (-(L ^ (199 / 200 : ℝ))) *
            Real.exp (L ^ (199 / 200 : ℝ)) := by ring
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hc] at hh
    nlinarith only [hh]
  calc
    _ = (C₀ * (R + 1 : ℕ) * (n * Y + 1) ^ R) * (1 / (N : ℝ)) := by ring
    _ ≤ Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
        (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) := by gcongr
    _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
        Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
          Real.exp (-(L ^ (199 / 200 : ℝ))) := by
      have he : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) := by
        linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ) * Real.log L)]
      calc
        _ = 2 * (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
            Real.exp (-(L ^ (199 / 200 : ℝ)))) := by ring
        _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
            (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
              Real.exp (-(L ^ (199 / 200 : ℝ)))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = Real.exp ((C₀ + 4 * C + 1) * L ^ (99 / 100 : ℝ) * Real.log L -
        L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := hsmall
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdx (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]
lemma Qei (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
theorem Qaj.log_error (hP : Qaj) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFiveTheta one x - modFiveDensity one * x| ≤ K * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨24 * C / c ^ 4, by positivity, fun one x hx => ?_⟩
  apply (h one x hx).trans
  have hh := mul_le_mul_of_nonneg_left (Qdx c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert! hh using 1
  ring
theorem Qaj.Qdg (hP : Qaj) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |Qa5 E one x - modFiveDensity one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => log_nat_nonneg p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (Qei x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| + D := by
      calc
        _ = |(modFiveTheta one x - modFiveDensity one * x) +
            (Qa5 E one x - modFiveTheta one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (Qdf E one x)
    _ ≤ K * x / Real.log x ^ 2 + 2 * D * x / Real.log x ^ 2 :=
      add_le_add (h one x hx) hd
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma QbF {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
lemma Qcs (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |reciprocalLog x * E| ≤ K / Real.log x := by
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [abs_mul, abs_of_nonneg (by unfold reciprocalLog; positivity)]
  calc
    _ ≤ reciprocalLog x * (K * x / Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_left hE (by unfold reciprocalLog; positivity)
    _ = K / Real.log x ^ 3 := by unfold reciprocalLog; field_simp
    _ ≤ K / Real.log x := by
      apply div_le_div_of_nonneg_left hK hlp
      nlinarith [sq_nonneg (Real.log x - 1)]
lemma QfA (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv reciprocalLog x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(QbF hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]
theorem QfB (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qax c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog n * c n) -
      α * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 4 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hb1 : 1 < b := ha1.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hla : 1 ≤ Real.log a := by
    simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ reciprocalLog x :=
    fun x hx => (QbF (hx1 x hx)).differentiableAt
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 :=
    fun x hx => (zero_lt_one.trans (hx1 x hx)).ne'
  have hln : ∀ x ∈ Set.Icc a b, Real.log x ≠ 0 :=
    fun x hx => (Real.log_pos (hx1 x hx)).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hdf : ContinuousOn (deriv reciprocalLog) (Set.Icc a b) := by
    apply ContinuousOn.congr (f := fun x => -(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2))
    · exact (hclog.add continuousOn_const).neg.div
        ((continuousOn_id.pow 2).mul (hclog.pow 2))
        (fun x hx => mul_ne_zero (pow_ne_zero 2 (hxn x hx)) (pow_ne_zero 2 (hln x hx)))
    · intro x hx
      exact (QbF (hx1 x hx)).deriv
  have hAbel := Qc6 c α a b ha0.le hab reciprocalLog hf hdf
  rw [show (∫ t in a..b, reciprocalLog t) =
      Real.log (Real.log b) - Real.log (Real.log a) from
    integral_inv_div_log ha1 hb1] at hAbel
  have hg : IntervalIntegrable (fun x : ℝ => 2 * K * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ hxn).div (hclog.pow 2)
      (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (2 * K)
  have hi : |∫ x in a..b, deriv reciprocalLog x * (Qax c x - α * x)| ≤
      2 * K / Real.log a := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact QfA K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := Qcs K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := Qcs K b _ hK (zero_lt_one.trans hb1)
    (hlx b ⟨hab, le_rfl⟩) (hE b ⟨hab, le_rfl⟩)
  have hBA : K / Real.log b ≤ K / Real.log a :=
    div_le_div_of_nonneg_left hK hlap (Real.log_le_log ha0 hab)
  rw [hAbel]
  calc
    _ ≤ |reciprocalLog b * (Qax c b - α * b)| +
        |reciprocalLog a * (Qax c a - α * a)| +
        |∫ t in a..b, deriv reciprocalLog t * (Qax c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ K / Real.log a + K / Real.log a + 2 * K / Real.log a :=
      add_le_add (add_le_add (hB.trans hBA) hA) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators ComplexConjugate
open MeasureTheory
noncomputable def Qak {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ S, coefficient i * fourier (frequency i) θ
theorem QbA {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) :
    Continuous (Qak S frequency coefficient) := by
  unfold Qak
  exact continuous_finsetSum S (fun i _ =>
    continuous_const.mul (fourier (frequency i)).continuous)
theorem Qd7 (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), fourier n θ ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h
theorem Qd3 (n : ℤ) :
    Integrable (fun θ : AddCircle (1 : ℝ) => fourier n θ)
      AddCircle.haarAddCircle := by
  simpa only [smul_eq_mul, mul_one] using
    (integrable_const (1 : ℂ) (μ := (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))).fourier_smul n
theorem Qb7 {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) :
    (∫ θ, Qak S frequency coefficient θ ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S, if frequency i = 0 then coefficient i else 0 := by
  classical
  unfold Qak
  rw [integral_finsetSum S (fun i _ =>
    (Qd3 (frequency i)).const_mul (coefficient i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, Qd7]
  split_ifs <;> simp_all
theorem Qcf {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (θ : AddCircle (1 : ℝ)) :
    ‖Qak S frequency coefficient θ‖ ≤ ∑ i ∈ S, ‖coefficient i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_refl]
theorem QbB {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) (θ : AddCircle (1 : ℝ)) :
    Qak S f a θ * Qak T g b θ =
      Qak (S ×ˢ T) (fun i => f i.1 + g i.2)
        (fun i => a i.1 * b i.2) θ := by
  classical
  simp only [Qak, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_add]
  ring
theorem QdL {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) (θ : AddCircle (1 : ℝ)) :
    conj (Qak S f a θ) =
      Qak S (fun i => -f i) (fun i => conj (a i)) θ := by
  simp only [Qak, map_sum, map_mul, fourier_neg]
theorem Qd8 {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) :
    (∫ θ, Qak S f a θ * Qak T g b θ
        ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S ×ˢ T, if f i.1 + g i.2 = 0 then a i.1 * b i.2 else 0 := by
  simp_rw [QbB]
  exact Qb7 _ _ _
theorem Qb9 {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) :
    (∫ θ, ‖Qak S f a θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S ×ˢ S, if f i.1 = f i.2 then (a i.1 * conj (a i.2)).re else 0 := by
  classical
  have hc : ((∫ θ, ‖Qak S f a θ‖ ^ 2
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ i ∈ S ×ˢ S, if f i.1 = f i.2 then a i.1 * conj (a i.2) else 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', QdL]
    rw [Qd8]
    apply Finset.sum_congr rfl
    intro i _
    simp only [add_neg_eq_zero]
  have hr := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.re_sum, apply_ite, Complex.zero_re] using hr
theorem Qea {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (a : ι → ℂ) :
    (∫ θ, ‖Qak S f a θ‖ ^ 4 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ (S ×ˢ S) ×ˢ (S ×ˢ S),
        if f i.1.1 + f i.1.2 = f i.2.1 + f i.2.2 then
          (a i.1.1 * a i.1.2 * conj (a i.2.1 * a i.2.2)).re else 0 := by
  have h := Qb9 (S ×ˢ S)
    (fun i => f i.1 + f i.2) (fun i => a i.1 * a i.2)
  convert! h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by
    dsimp only
    rw [← QbB, norm_mul]
    ring
noncomputable def Qal (Z : Finset ℕ) (h : ℕ) : AddCircle (1 : ℝ) → ℂ :=
  Qak Z (fun z => (h : ℤ) * z) (fun z => (z : ℂ)⁻¹)
theorem QeA (Z : Finset ℕ) (h : ℕ) (D : ℝ)
    (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ)) (θ : AddCircle (1 : ℝ)) :
    ‖Qal Z h θ‖ ≤ Z.card / D := by
  apply (Qcf Z _ _ θ).trans
  calc
    _ ≤ ∑ _z ∈ Z, D⁻¹ := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_inv, Complex.norm_natCast]
      exact inv_anti₀ hD (hZ z hz)
    _ = _ := by simp [div_eq_mul_inv]
theorem QfW (Z : Finset ℕ) (h : ℕ) (hh : 0 < h) :
    (∫ θ, ‖Qal Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
          (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2),
        (i.1.1 : ℝ)⁻¹ * (i.1.2 : ℝ)⁻¹ * (i.2.1 : ℝ)⁻¹ * (i.2.2 : ℝ)⁻¹ := by
  rw [Qal, Qea, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hrel : (h : ℤ) * (i.1.1 : ℤ) + (h : ℤ) * i.1.2 =
      (h : ℤ) * i.2.1 + (h : ℤ) * i.2.2 ↔ i.1.1 + i.1.2 = i.2.1 + i.2.2 := by
    rw [← mul_add, ← mul_add, mul_right_inj' (show (h : ℤ) ≠ 0 by exact_mod_cast hh.ne')]
    exact_mod_cast Iff.rfl
  simp only [hrel]
  split_ifs
  · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.conj_ofReal, Complex.ofReal_re]
    ring
  · rfl
theorem QfX (Z : Finset ℕ) (h : ℕ) (hh : 0 < h)
    (D : ℝ) (hD : 0 < D) (hZ : ∀ z ∈ Z, D ≤ (z : ℝ)) :
    (∫ θ, ‖Qal Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      (((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
        (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2)).card * (D⁻¹) ^ 4 := by
  rw [QfW Z h hh]
  calc
    _ ≤ ∑ _i ∈ ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter
        (fun i => i.1.1 + i.1.2 = i.2.1 + i.2.2), (D⁻¹) ^ 4 := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
      have h₁ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.1).1)
      have h₂ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.1).2)
      have h₃ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.2).1)
      have h₄ := inv_anti₀ hD (hZ _ (Finset.mem_product.mp hm.2).2)
      calc
        _ ≤ D⁻¹ * D⁻¹ * D⁻¹ * D⁻¹ := by gcongr
        _ = _ := by ring
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qat (f : ℕ → ℂ) (D v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  Qak (Icc 1 D) (fun m => (m : ℤ)) (fun m => f (v + m))
noncomputable def QaH (g : ℕ → ℂ) (Q v : ℕ) :
    AddCircle (1 : ℝ) → ℂ :=
  Qak (Icc 1 Q) (fun a => -(a : ℤ)) (fun a => g (v + a))
theorem Qga (f g : ℕ → ℂ) (Z : Finset ℕ) (D h v : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, Qal Z h θ * Qat f D v θ *
      QaH g ((2 * h + 1) * D) v θ ∂AddCircle.haarAddCircle) =
      ∑ z ∈ Z, (z : ℂ)⁻¹ * ∑ m ∈ Icc 1 D, f (v + m) * g (v + m + h * z) := by
  unfold Qal Qat QaH
  simp_rw [QbB]
  rw [Qb7]
  simp only [sum_product]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmD : m ≤ D := (mem_Icc.mp hm).2
  have ha : m + h * z ∈ Icc 1 ((2 * h + 1) * D) := by
    simp only [mem_Icc]
    constructor
    · omega
    · nlinarith [Nat.mul_le_mul_left h (hZ z hz)]
  rw [sum_eq_single (m + h * z)]
  · have he : (h : ℤ) * z + m + -(↑(m + h * z) : ℤ) = 0 := by
      push_cast
      ring
    rw [if_pos he]
    rw [show v + (m + h * z) = v + m + h * z by omega]
    ring
  · intro a _ hne
    have he : ¬((h : ℤ) * z + m + -(a : ℤ) = 0) := by
      intro hh
      apply hne
      exact_mod_cast (show (a : ℤ) = m + h * z by linarith)
    exact if_neg he
  · exact fun hnot => False.elim (hnot ha)
theorem QgC (f g : ℕ → ℂ) (Z : Finset ℕ)
    (D h Y : ℕ) (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∑ v ∈ range Y, ∫ θ,
      Qal Z h θ * Qat f D (v + 1) θ *
      QaH g ((2 * h + 1) * D) (v + 1) θ
        ∂AddCircle.haarAddCircle) =
      ∑ m ∈ Icc 1 D, ∑ v ∈ range Y, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
  simp_rw [Qga f g Z D h _ hZ, mul_sum]
  calc
    _ = ∑ v ∈ range Y, ∑ m ∈ Icc 1 D, ∑ z ∈ Z,
        (z : ℂ)⁻¹ * (f (v + 1 + m) * g (v + 1 + m + h * z)) := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    _ = _ := sum_comm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
private lemma Qbf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma Qc9 (F G : AddCircle (1 : ℝ) → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    (∫ θ, ‖F θ‖ * ‖G θ‖ ∂AddCircle.haarAddCircle) ≤
      Real.sqrt (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hf : MemLp F (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : MemLp G (ENNReal.ofReal (2 : ℝ)) AddCircle.haarAddCircle :=
    hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mul_norm_le_Lp_mul_Lq
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hf hg
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hh
private lemma QdN {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) +
        (Bmax * Gmax * K / ε ^ 4) * ‖B θ‖ ^ 4 := by
  let A (θ : AddCircle (1 : ℝ)) := ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖
  let C : ℝ := Bmax * Gmax * K / ε ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases ht : ‖B θ‖ ≤ ε
  · calc
      _ ≤ ∑ v ∈ S, ε * (‖F v θ‖ * ‖G v θ‖) := by
        apply sum_le_sum
        intro v _
        calc
          _ = ‖B θ‖ * (‖F v θ‖ * ‖G v θ‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ht
            (mul_nonneg (norm_nonneg (F v θ)) (norm_nonneg (G v θ)))
      _ = ε * A θ := by simp only [A, mul_sum]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (by positivity))
  · have hs : (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤ Bmax * Gmax * K := by
      calc
        _ ≤ ∑ v ∈ S, Bmax * Gmax * ‖F v θ‖ := by
          apply sum_le_sum
          intro v hv
          have hh := mul_le_mul (hBbound θ) (hGbound v hv θ)
            (norm_nonneg _) hBmax
          calc
            _ = (‖B θ‖ * ‖G v θ‖) * ‖F v θ‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hh (norm_nonneg (F v θ))
        _ = Bmax * Gmax * ∑ v ∈ S, ‖F v θ‖ := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hFsum θ) (mul_nonneg hBmax hGmax)
    have hp : ε ^ 4 ≤ ‖B θ‖ ^ 4 :=
      pow_le_pow_left₀ hε.le (le_of_lt (lt_of_not_ge ht)) 4
    have hc : Bmax * Gmax * K ≤ C * ‖B θ‖ ^ 4 := by
      dsimp [C]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hε 4)).mpr
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hBmax hGmax) hK)
    exact hs.trans (hc.trans (le_add_of_nonneg_left (mul_nonneg hε.le
      (sum_nonneg (fun v _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))))
private lemma QeD {ι : Type*} (S : Finset ι)
    (U : ι → AddCircle (1 : ℝ) → ℂ) (hU : ∀ v ∈ S, Continuous (U v)) :
    ‖∑ v ∈ S, ∫ θ, U v θ ∂AddCircle.haarAddCircle‖ ≤
      ∫ θ, ∑ v ∈ S, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
  calc
    _ ≤ ∑ v ∈ S, ‖∫ θ, U v θ ∂AddCircle.haarAddCircle‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ S, ∫ θ, ‖U v θ‖ ∂AddCircle.haarAddCircle := by
      exact sum_le_sum (fun v _ => norm_integral_le_integral_norm (U v))
    _ = _ := by
      rw [integral_finsetSum S (f := fun v θ => ‖U v θ‖)
        (fun v hv => (Qbf (U v) (hU v hv)).norm)]
private lemma Qda {ι : Type*} (S : Finset ι)
    (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hF : ∀ v ∈ S, Continuous (F v)) (hG : ∀ v ∈ S, Continuous (G v)) :
    (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) ≤
      ∑ v ∈ S, Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
        Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  rw [integral_finsetSum S (f := fun v θ => ‖F v θ‖ * ‖G v θ‖)
    (fun v hv => Qbf _ ((hF v hv).norm.mul (hG v hv).norm))]
  exact sum_le_sum (fun v hv => Qc9 _ _ (hF v hv) (hG v hv))
private lemma Qc8
    (P A B : AddCircle (1 : ℝ) → ℝ) (hP : Continuous P) (hA : Continuous A)
    (hB : Continuous B) (ε C : ℝ) (hpoint : ∀ θ, P θ ≤ ε * A θ + C * B θ) :
    (∫ θ, P θ ∂AddCircle.haarAddCircle) ≤
      ε * (∫ θ, A θ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, B θ ∂AddCircle.haarAddCircle := by
  have hl : Integrable (fun θ => ε * A θ) AddCircle.haarAddCircle :=
    (Qbf _ hA).const_mul _
  have hr : Integrable (fun θ => C * B θ) AddCircle.haarAddCircle :=
    (Qbf _ hB).const_mul _
  calc
    _ ≤ ∫ θ, ε * A θ + C * B θ ∂AddCircle.haarAddCircle :=
      integral_mono (Qbf _ hP) (hl.add hr) hpoint
    _ = _ := by rw [integral_add hl hr, integral_const_mul, integral_const_mul]
private lemma Qdb {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v)) (ε C : ℝ)
    (hpoint : ∀ θ, (∑ v ∈ S, ‖B θ‖ * ‖F v θ‖ * ‖G v θ‖) ≤
      ε * (∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖) + C * ‖B θ‖ ^ 4) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * (∫ θ, ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖ ∂AddCircle.haarAddCircle) +
        C * ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  have hnorm := QeD S
    (fun v θ => B θ * F v θ * G v θ)
    (fun v hv => (hB.mul (hF v hv)).mul (hG v hv))
  apply hnorm.trans
  apply Qc8
    (fun θ => ∑ v ∈ S, ‖B θ * F v θ * G v θ‖)
    (fun θ => ∑ v ∈ S, ‖F v θ‖ * ‖G v θ‖)
    (fun θ => ‖B θ‖ ^ 4)
    (continuous_finsetSum S (fun v hv => ((hB.mul (hF v hv)).mul (hG v hv)).norm))
    (continuous_finsetSum S (fun v hv => (hF v hv).norm.mul (hG v hv).norm))
    (hB.norm.pow 4) ε C
  intro θ
  simpa only [norm_mul] using hpoint θ
theorem QdO {ι : Type*} (S : Finset ι)
    (B : AddCircle (1 : ℝ) → ℂ) (F G : ι → AddCircle (1 : ℝ) → ℂ)
    (hB : Continuous B) (hF : ∀ v ∈ S, Continuous (F v))
    (hG : ∀ v ∈ S, Continuous (G v))
    (ε Bmax Gmax K : ℝ) (hε : 0 < ε)
    (hBmax : 0 ≤ Bmax) (hGmax : 0 ≤ Gmax) (hK : 0 ≤ K)
    (hBbound : ∀ θ, ‖B θ‖ ≤ Bmax)
    (hGbound : ∀ v ∈ S, ∀ θ, ‖G v θ‖ ≤ Gmax)
    (hFsum : ∀ θ, (∑ v ∈ S, ‖F v θ‖) ≤ K) :
    ‖∑ v ∈ S, ∫ θ, B θ * F v θ * G v θ ∂AddCircle.haarAddCircle‖ ≤
      ε * ∑ v ∈ S,
        Real.sqrt (∫ θ, ‖F v θ‖ ^ 2 ∂AddCircle.haarAddCircle) *
          Real.sqrt (∫ θ, ‖G v θ‖ ^ 2 ∂AddCircle.haarAddCircle) +
      (Bmax * Gmax * K / ε ^ 4) *
        ∫ θ, ‖B θ‖ ^ 4 ∂AddCircle.haarAddCircle := by
  apply (Qdb S B F G hB hF hG ε
    (Bmax * Gmax * K / ε ^ 4)
    (QdN S B F G ε Bmax Gmax K hε hBmax hGmax hK
      hBbound hGbound hFsum)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Qda S F G hF hG) hε.le) le_rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
lemma Qd6 {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S) :
    (∫ θ, ‖Qak S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ i ∈ S, ‖coefficient i‖ ^ 2 := by
  rw [Qb9, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp only [ite_true, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j hj hji
    have hf : frequency i ≠ frequency j := fun he => hji (hinj hi hj he).symm
    exact if_neg hf
  · exact fun hnot => False.elim (hnot hi)
lemma Qb8 {ι : Type*} (S : Finset ι)
    (frequency : ι → ℤ) (coefficient : ι → ℂ) (hinj : Set.InjOn frequency S)
    (hbound : ∀ i ∈ S, ‖coefficient i‖ ≤ 1) :
    (∫ θ, ‖Qak S frequency coefficient θ‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ S.card := by
  rw [Qd6 S frequency coefficient hinj]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hh := hbound i hi
      have hn := norm_nonneg (coefficient i)
      nlinarith
    _ = _ := by simp
lemma Qde (f : ℕ → ℂ) (D v : ℕ) :
    Continuous (Qat f D v) := QbA _ _ _
lemma Qdd (g : ℕ → ℂ) (Q v : ℕ) :
    Continuous (QaH g Q v) := QbA _ _ _
lemma norm_backwardWindowPolynomial_le (g : ℕ → ℂ) (hg : OneBounded g) (Q v : ℕ)
    (θ : AddCircle (1 : ℝ)) : ‖QaH g Q v θ‖ ≤ Q := by
  apply (Qcf _ _ _ θ).trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 Q, (1 : ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha1 := (mem_Icc.mp ha).1
      exact hg _ (by omega)
    _ = _ := by simp
lemma Qd5 (f : ℕ → ℂ) (hf : OneBounded f)
    (D v : ℕ) :
    (∫ θ, ‖Qat f D v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ D := by
  have hi : Set.InjOn (fun m : ℕ => (m : ℤ)) (Icc 1 D) := by
    intro a _ b _ he
    change (a : ℤ) = (b : ℤ) at he
    exact_mod_cast he
  have hb : ∀ m ∈ Icc 1 D, ‖f (v + m)‖ ≤ 1 := by
    intro m hm
    have hm1 := (mem_Icc.mp hm).1
    exact hf _ (by omega)
  simpa only [Qat, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using Qb8 (Icc 1 D)
      (fun m : ℕ => (m : ℤ)) (fun m => f (v + m)) hi hb
lemma Qd4 (g : ℕ → ℂ) (hg : OneBounded g)
    (Q v : ℕ) :
    (∫ θ, ‖QaH g Q v θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ Q := by
  have hi : Set.InjOn (fun a : ℕ => -(a : ℤ)) (Icc 1 Q) := by
    intro a _ b _ he
    exact_mod_cast neg_injective he
  have hb : ∀ a ∈ Icc 1 Q, ‖g (v + a)‖ ≤ 1 := by
    intro a ha
    have ha1 := (mem_Icc.mp ha).1
    exact hg _ (by omega)
  simpa only [QaH, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_id] using Qb8 (Icc 1 Q)
      (fun a : ℕ => -(a : ℤ)) (fun a => g (v + a)) hi hb
lemma QdM (m : ℕ) (θ : ℝ) :
    fourier (m : ℤ) (θ : AddCircle (1 : ℝ)) = Qag θ m := by
  rw [fourier_coe_apply]
  unfold Qag
  congr 1
  push_cast
  ring
lemma QdD (f : ℕ → ℂ) (D v : ℕ) (θ : ℝ) :
    Qat f D v (θ : AddCircle (1 : ℝ)) = shortWindowSum f D θ v := by
  unfold Qat Qak
  simp_rw [QdM]
  simpa only [Nat.zero_add, Nat.add_assoc, shortWindowSum] using
    (sum_Icc_shift (fun m => f (v + m) * Qag θ m) 0 D)
noncomputable def Qab (f : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (n : ℕ) : ℂ := if (n : ZMod l) = a then f n else 0
lemma OneBounded.Qab {f : ℕ → ℂ} (hf : OneBounded f)
    (l : ℕ) [NeZero l] (a : ZMod l) : OneBounded (Qab f l a) := by
  intro n hn
  unfold TPC.Qab
  split_ifs
  · exact hf n hn
  · simp
theorem Qfr (f : ℕ → ℂ) (D Y l : ℕ)
    [NeZero l] (a : ZMod l) (K : ℝ)
    (hK : ∀ α, QaZ f (Y + 1) D α ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range Y,
      ‖Qat (Qab f l a) D (v + 1) θ‖) ≤ K := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  calc
    _ = ∑ v ∈ range Y, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
        if (n : ZMod l) = a then f n * Qag α n else 0‖ := by
      apply sum_congr rfl
      intro v _
      rw [QdD, ← QeC,
        Qbu]
      simp only [Qab, ite_mul, zero_mul]
    _ ≤ K := Qfq f D Y l a α K hK
theorem QaF.progression_window_polynomials
    (hMRT : QaF) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y D l : ℕ), 10 ≤ D → D ≤ Y + 1 →
      ∀ [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ range Y,
          ‖Qat (Qab liouville l a) D (v + 1) θ‖) ≤
          C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro Y D l hD hDY _ a θ
  exact Qfr liouville D Y l a _
    (fun α => hbound (Y + 1) D hD hDY α) θ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qem (F : ℕ → ℂ) (hF : OneBounded F)
    (H k : ℕ) (α : ℝ) : ‖Qau F H α k‖ ≤ H := by
  rw [Qbu]
  calc
    _ ≤ ∑ n ∈ Icc (k + 1) (k + H), ‖F n * Qag α n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k + 1) (k + H), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Qce, mul_one]
      exact hF n (by have hh := (mem_Icc.mp hn).1; omega)
    _ = H := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      congr 1
      omega
lemma Qel (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) : QaZ F X H α ≤ (X : ℝ) * H := by
  rw [Qcy]
  calc
    _ ≤ ∑ _k ∈ range X, (H : ℝ) :=
      sum_le_sum (fun k _ => Qem F hF H k α)
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qb4 : 0 < Real.log (Real.log (10:ℝ)) := by
  apply Real.log_pos
  have hh := Real.log_lt_log (Real.exp_pos 1)
    (show Real.exp 1 < (10:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh
lemma QdW {B : ℝ} (hB : 10 ≤ B) {H : ℕ}
    (hH : 10 ≤ H) (hHB : (H:ℝ) ≤ B) :
    1 ≤ (Real.log B/Real.log (Real.log (10:ℝ)))*
      (Real.log (Real.log (H:ℝ))/Real.log H) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : 0 < (H:ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  have hlH : 0 < Real.log (H:ℝ) := Real.log_pos (by linarith)
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hc := Qb4
  have hLH : Real.log (10:ℝ) ≤ Real.log (H:ℝ) := Real.log_le_log (by norm_num) hHr
  have hLL : Real.log (Real.log (10:ℝ)) ≤ Real.log (Real.log (H:ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) hLH
  have hlogHB : Real.log (H:ℝ) ≤ Real.log B := Real.log_le_log hH0 hHB
  have hr : Real.log (Real.log (10:ℝ))/Real.log B ≤
      Real.log (Real.log (H:ℝ))/Real.log H :=
    (div_le_div_of_nonneg_left hc.le hlH hlogHB).trans
      (div_le_div_of_nonneg_right hLL hlH.le)
  have hh := mul_le_mul_of_nonneg_left hr (div_pos hlB hc).le
  have he : (Real.log B/Real.log (Real.log (10:ℝ)))*
      (Real.log (Real.log (10:ℝ))/Real.log B) = 1 := by field_simp
  rwa [he] at hh
lemma QdX (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) {B : ℝ} (hB : 10 ≤ B) (hH : 10 ≤ H) (hHB : (H:ℝ) ≤ B) (α : ℝ) :
    QaZ F X H α ≤
      (Real.log B/Real.log (Real.log (10:ℝ)))*X*H*
        (Real.log (Real.log (H:ℝ))/Real.log H) := by
  have hh := mul_le_mul_of_nonneg_right (QdW hB hH hHB)
    (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg H) : (0:ℝ)≤ X*H)
  calc
    _ ≤ (X:ℝ)*H := Qel F hF X H α
    _ ≤ _ := by convert! hh using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbC {H : ℕ} (hH : 10 ≤ H) :
    1 ≤ Real.log (H:ℝ) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hh := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ (H:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh
lemma Qet {X H : ℕ} (hH : 10 ≤ H) (hHX : H ≤ X) :
    0 ≤ mrtShortError X H := by
  have hLH := QbC hH
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold mrtShortError
  exact add_nonneg
    (div_nonneg (Real.log_nonneg hLH) (by linarith))
    (Real.rpow_nonneg (Real.log_nonneg hX1) _)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem Qes (hMRT : QcK)
    (hdistance : ∃ K : ℝ, 0≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ q : ℕ, 0< q → (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤ X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K ≤
          squaredDistance liouville (characterTwist χ t) X) :
    QaF := by
  obtain ⟨C,hC,hmean⟩ := hMRT
  obtain ⟨K,hK,hd⟩ := hdistance
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    (hd.and (hlog.eventually (eventually_ge_atTop (1:ℝ))))
  let B : ℝ := max 10 (X₀:ℝ)
  let D : ℝ := Real.log B/Real.log (Real.log (10:ℝ))
  have hB : 10≤ B := le_max_left _ _
  have hD : 0≤ D := div_nonneg (Real.log_nonneg (by linarith))
    Qb4.le
  refine ⟨C*(Real.exp (K/20)+1)+D+1,by positivity,?_⟩
  intro X H hH hHX α
  have hδ := Qet hH hHX
  have hratio : 0≤ Real.log (Real.log (H:ℝ))/Real.log H :=
    div_nonneg (Real.log_nonneg (QbC hH)) (by
      have hh := QbC hH
      linarith)
  by_cases hX : X₀≤ X
  · obtain ⟨hXdist,hLX⟩ := hX₀ X hX
    let M := (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K
    have hdist : QbJ liouville X H M := by
      intro q hq hqQ χ t ht
      apply hXdist q hq _ χ t ht
      exact hqQ.trans (min_le_left _ _)
    have heq : Real.exp (-M/20) =
        Real.exp (K/20)*(Real.log (X:ℝ))^(-1/200:ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0< Real.log (X:ℝ)),← Real.exp_add]
      congr 1
      dsimp [M]
      ring
    have hp : (Real.log (X:ℝ))^(-1/200:ℝ) ≤
        (Real.log (X:ℝ))^(-1/700:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hLX (by norm_num)
    have herr : Real.exp (-M/20)+mrtShortError X H ≤
        (Real.exp (K/20)+1)*mrtShortError X H := by
      rw [heq]
      have hh := mul_le_mul_of_nonneg_left hp (Real.exp_pos (K/20)).le
      have hr : (Real.log (X:ℝ))^(-1/700:ℝ) ≤ mrtShortError X H := by
        unfold mrtShortError
        linarith
      have hh' := mul_le_mul_of_nonneg_left hr (Real.exp_pos (K/20)).le
      nlinarith
    have hm := hmean X H hH hHX liouville Qeg
      Qbc M hdist α
    calc
      _ ≤ C*(H:ℝ)*X*((Real.exp (K/20)+1)*mrtShortError X H) :=
        hm.trans (mul_le_mul_of_nonneg_left herr (by positivity))
      _ = (C*(Real.exp (K/20)+1))*(H:ℝ)*X*mrtShortError X H := by ring
      _ ≤ _ := by gcongr; linarith
  · have hHB : (H:ℝ)≤ B := by
      apply le_trans _ (le_max_right _ _)
      exact_mod_cast hHX.trans (le_of_not_ge hX)
    have hm := QdX liouville Qbc
      X H hB hH hHB α
    have hr : Real.log (Real.log (H:ℝ))/Real.log H ≤ mrtShortError X H := by
      unfold mrtShortError
      exact le_add_of_nonneg_right (Real.rpow_nonneg
        (Real.log_nonneg (show (1:ℝ)≤ X by exact_mod_cast (show 1≤ X by omega))) _)
    calc
      _ ≤ D*(X:ℝ)*H*mrtShortError X H :=
        hm.trans (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = D*(H:ℝ)*X*mrtShortError X H := by ring
      _ ≤ _ := by gcongr; nlinarith [Real.exp_pos (K/20)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
namespace FiniteLaw
variable [Fintype A]
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbb (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p ∧ p ∉ E then Real.log p else 0
lemma QeY (E : Finset ℕ) (one : Bool) (x : ℝ) :
    Qax (Qbb E one) x =
      Qa5 E one x := by
  unfold Qax Qa5 Qbg
    QaP Qbb
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : ModFivePrime one p <;> by_cases he : p ∈ E <;> simp [h, he]
noncomputable def QaK (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)
lemma Qen {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ QaK E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [QaK, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto
lemma Qeo (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ QaK E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog p * Qbb E one p := by
  rw [QaK, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [if_pos hs]
    unfold Qbb
    rw [if_pos hs]
    unfold reciprocalLog
    field_simp
  · simp [Qbb, hs]
theorem Qaj.band_error (hP : Qaj) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ QaK E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          modFiveDensity one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.Qdg E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [Qeo]
  have hh := QfB (Qbb E one) (modFiveDensity one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [QeY]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh
theorem Qaj.Qc4 (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ QaK E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ QaK E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨K, hK, h⟩ := hP.band_error E
  refine ⟨max 1 (8 * K / W), le_max_left _ _, fun A hA => ?_⟩
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hB : A ≤ A * Real.exp (6 * W) := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 6 * W)) hA0.le
    simpa only [mul_one] using hh
  have hmass := h true A (A * Real.exp (6 * W)) hA1 hB
  have he : Real.log (A * Real.exp (6 * W)) - Real.log A = 6 * W := by
    rw [Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he] at hmass
  have hsmall : 4 * K / A ≤ W / 2 := by
    have hh := (div_le_iff₀ hW).mp ((le_max_right 1 (8 * K / W)).trans hA)
    apply (div_le_iff₀ hA0).mpr
    nlinarith [hh]
  have hh := abs_le.mp hmass
  norm_num [modFiveDensity] at hh
  simp only [one_div]
  constructor <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qad (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def Qav (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  QaK E true (Real.exp (Qad A W i))
    (Real.exp (Qad A W (i + 1)))
noncomputable def Qah (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  Qbg E false (Real.exp L)
lemma Qcn (A W : ℝ) : Qad A W 0 = A := by
  simp [Qad]
lemma Qcm (A W : ℝ) (i : ℕ) :
    Qad A W (i + 1) = Qad A W i * Real.exp (6 * W) := by
  unfold Qad
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring
lemma Qbj (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (Qad A W) := by
  intro i j hij
  unfold Qad
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
lemma QaV {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ Qav E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      Qad A W i < Real.log p ∧
      Real.log p ≤ Qad A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (Qen (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi
lemma Qc0 (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (Qav E A W i) (Qav E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := QaV hpi
  have hj := QaV hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := Qbj A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := Qbj A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]
lemma Qc5 (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (Qav E A W i) (Qah E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (QaV hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc
lemma QcZ {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) {J i p : ℕ} (hi : i < J)
    (hL : Qad A W J ≤ L) (hp : p ∈ Qav E A W i) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  have hh := QaV hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A < Real.log p := by
    have hmono := Qbj A W hA hW (Nat.zero_le i)
    rw [Qcn] at hmono
    exact hmono.trans_lt hh.2.2.2.1
  have hhi : Real.log p ≤ L := hh.2.2.2.2.trans
    ((Qbj A W hA hW (Nat.succ_le_of_lt hi)).trans hL)
  constructor
  · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hhi
lemma Qfb (A W : ℝ) (hA : 0 < A) (hW : 1 ≤ W) (J : ℕ) :
    (∑ i ∈ range J, Qad A W (i + 1)) < 2 * Qad A W J := by
  have hratio : 2 ≤ Real.exp (6 * W) := by
    linarith [Real.add_one_le_exp (6 * W)]
  induction J with
  | zero => simp [Qad, hA]
  | succ J ih =>
    have he : 0 ≤ Qad A W J := by unfold Qad; positivity
    have hstep : 2 * Qad A W J ≤ Qad A W (J + 1) := by
      rw [Qcm]
      nlinarith [mul_le_mul_of_nonneg_right hratio he]
    rw [sum_range_succ]
    linarith
lemma Qc1 {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qad A W J ≤ L)
    (p : Fin J → ℕ) (hp : ∀ i : Fin J, p i ∈ Qav E A W i.val) :
    Real.log ((∏ i, p i : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (QaV (hp i)).1.ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ i : Fin J, Qad A W (i.val + 1) :=
      sum_le_sum (fun i _ => (QaV (hp i)).2.2.2.2)
    _ = ∑ i ∈ range J, Qad A W (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Qad A W (i + 1)) J
    _ < 2 * Qad A W J := Qfb A W hA hW J
    _ ≤ 2 * L := by linarith
theorem Qaj.Qc7 (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (Qav E A W i).Nonempty ∧
      W ≤ (∑ p ∈ Qav E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ Qav E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.Qc4 E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ Qad A W i := by
    calc
      A₀ ≤ A := hA
      _ = Qad A W 0 := (Qcn A W).symm
      _ ≤ _ := Qbj A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (Qad A W i) hlower
  rw [← Qcm] at hh
  change W ≤ (∑ p ∈ Qav E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ Qav E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
  refine ⟨?_, hh⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hh
  linarith [hh.1]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QaX {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ Qah E L) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp hp).1).2.1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaQ (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))
lemma QeV (Q : Finset ℕ) : 0 < QaQ Q := by
  apply prod_pos
  intro p _
  positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeU (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) :
    QaQ Q =
      ∑ q ∈ QaC Q, (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  unfold QaQ
  rw [prod_coe_sort Q (fun p : ℕ => 1 + 4 / (p : ℝ))]
  simpa only [prod_const] using
    (QfS Q hQ (fun _ => (4 : ℝ))).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaa (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QeS (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    Qah E L = Qah E 1 ∪
      QaK E false (Real.exp 1) (Real.exp L) := by
  have hfloor : ⌊Real.exp 1⌋₊ ≤ ⌊Real.exp L⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr hL)
  ext p
  constructor
  · intro hp
    obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpL⟩ := mem_Icc.mp hp
    apply mem_union.mpr
    by_cases hsmall : p ≤ ⌊Real.exp 1⌋₊
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hsmall⟩, hprime⟩, he⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hprime, he⟩)
  · intro hp
    apply Finset.mem_sdiff.mpr
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp, hprime⟩ := mem_filter.mp hp
      obtain ⟨hp0, hp1⟩ := mem_Icc.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hp1.trans hfloor⟩, hprime⟩, he⟩
    · obtain ⟨hp, hprime, he⟩ := mem_filter.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, (mem_Ioc.mp hp).2⟩, hprime⟩, he⟩
lemma QeT (E : Finset ℕ) (L : ℝ) :
    Disjoint (Qah E 1)
      (QaK E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega
theorem Qaj.QeW (hP : Qaj) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ Qah E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.band_error E
  refine ⟨(∑ p ∈ Qah E 1, 1 / (p : ℝ)) + 4 * K,
    add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [QeS E L hL, sum_union (QeT E L)]
  have hb := (abs_le.mp (hband false 1 L le_rfl hL)).2
  norm_num [modFiveDensity] at hb
  simp only [one_div]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qao (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma Qek (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ Qao L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [Qao, mem_Icc, Int.le_floor, le_div_iff₀ hη]
lemma QeO (L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η) :
    ((Qao L η).card : ℝ) ≤ 100 * L / η + 1 := by
  have hf : 0 ≤ ⌊100 * L / η⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc : ((Qao L η).card : ℝ) = (⌊100 * L / η⌋ : ℝ) + 1 := by
    have hh := Int.card_Icc_of_le 0 ⌊100 * L / η⌋
      (show (0 : ℤ) ≤ ⌊100 * L / η⌋ + 1 by omega)
    simp only [sub_zero] at hh
    change ((Icc (0 : ℤ) ⌊100 * L / η⌋).card : ℝ) = _
    exact_mod_cast hh
  rw [hc]
  linarith [Int.floor_le (100 * L / η)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaT (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ Qao L η, ∑ d ∈ D, ∑ q ∈ QaC Q,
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
noncomputable def Qap (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma QbE (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    Qad (L ^ (199 / 200 : ℝ)) W (Qap W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qap W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold Qad
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * Qap W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp
lemma Qdu (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Qap W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold Qap
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
theorem Qaj.QbX (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ Qap W L ∧
      Qad (L ^ (199 / 200 : ℝ)) W (Qap W L) ≤ L ∧
      ∀ i : ℕ, (Qav E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ Qav E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ Qav E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.Qc7 E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Qdu W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, QbE W L hWp hL,
    hmass (L ^ (199 / 200 : ℝ)) hA⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace PrimeSlotData
variable {R N : ℕ}
end PrimeSlotData
namespace CrudeWordCode
variable {R N : ℕ}
def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)
end CrudeWordCode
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
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def familyCenter (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) : ℝ :=
  ∏ i, ((if (value i (x i) : ℤ) ∣ offset i (x i) + n then 1 else 0) - (value i (x i) : ℝ)⁻¹)
noncomputable def familyTuple (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma QdA (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) :
    (familyTuple value x).primeFactors = univ.image (fun i => value i (x i)) := by
  classical
  have hprod : (∏ p ∈ univ.image (fun i => value i (x i)), p) = familyTuple value x := by
    rw [prod_image]
    · rfl
    · exact fun i _ j _ hij => hinj hij
  rw [← hprod]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hprime i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qdz (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) (n : ℤ) :
    familyCenter value (fun _ _ => 0) x n = centeredTuple (familyTuple value x).primeFactors n := by
  classical
  rw [QdA value hprime x hinj, centeredTuple, prod_image]
  · simp only [familyCenter, zero_add]
  · exact fun i _ j _ hij => hinj hij
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcw {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
theorem Qco {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun x : (j : Fin J) → P j => ∏ j, (x j).val) := by
  intro x y he
  change (∏ j, (x j).val) = (∏ j, (y j).val) at he
  funext j
  apply Subtype.ext
  have hp := hprime j _ (x j).property
  have hd : (x j).val ∣ ∏ l, (y l).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun l => (x l).val) (mem_univ j)
  obtain ⟨l, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun l => (y l).val)).mp hd
  have hv : (x j).val = (y l).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime l _ (y l).property)).mp hdiv
  have hjl : j = l := by
    by_contra hne
    exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne)))
      (x j).property (hv.symm ▸ (y l).property)
  subst l
  exact hv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaE {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
lemma Qc2 {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qad A W J ≤ L)
    {d : ℕ} (hd : d ∈ QaE (fun j : Fin J => Qav E A W j)) :
    0 < d ∧ Real.log d ≤ 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ => (QaV (x j).property).1.pos
  · exact (Qc1 hA hW hL
      (fun j => (x j).val) (fun j => (x j).property)).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def primeTuplePool {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P
lemma Qcc {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ primeTuplePool P ↔ ∃ j, p ∈ P j := by
  simp only [primeTuplePool, mem_biUnion, mem_univ, true_and]
lemma Qbd (S : Finset ℕ) :
    Qaa S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold Qaa
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))
lemma Qe7 {S T : Finset ℕ} (hST : S ⊆ T) :
    Qaa S ≤ Qaa T := by
  rw [Qbd, Qbd]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
lemma Qfc {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Qaa (primeTuplePool P) = ∑ j, Qaa (P j) := by
  simp only [Qbd, primeTuplePool]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)
lemma QfR (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ QaC Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree
noncomputable def Qaz (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (QaC Q).filter (fun q => q.primeFactors.card ≤ M)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qbx (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qbx
variable {R T : ℕ} {P Q : Finset ℕ}
noncomputable def weight (e : Qbx R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
end Qbx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qae (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := Qav E A W j.val
noncomputable def QaJ (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (Qae E A W J)
lemma Qbe (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ Qae E A W J j) : p.Prime :=
  (QaV hp).1
lemma Qbz (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (Qae E A W J j) (Qae E A W J l) :=
  Qc0 E A W hA hW
    (fun he => hne (Fin.ext he.symm))
lemma QcW (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (QaJ E A W J) (Qah E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := Qcc.mp hp
  exact (disjoint_left.mp (Qc5 E A W L j.val)) hj hq
lemma QbR (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    Qae E A W J j ⊆ QaJ E A W J := by
  intro p hp
  exact Qcc.mpr ⟨j, hp⟩
lemma QeR (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ Qah E L) : (p : ℝ) ≤ Real.exp L :=
  Qep (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QcX (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Qaa (QaJ E A W J) =
      ∑ j : Fin J, Qaa (Qae E A W J j) :=
  Qfc _ (Qbz E A W J hA hW)
lemma QcY (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ Qaa (Qae E A W J j) ∧
        Qaa (Qae E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ Qaa (QaJ E A W J) ∧
      Qaa (QaJ E A W J) ≤ J * (2 * W) := by
  rw [QcX E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp
lemma Qfa (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (Qap W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qap W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
theorem Qaj.Qds (hP : Qaj)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      Qaa (Qah E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.QeW E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [Qbd]
  linarith [hm L hL]
theorem Qaj.Qdo (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qap W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ Qaa (Qae E A W J j) ∧
        Qaa (Qae E A W J j) ≤ 2 * W ∧
        Qaa (Qae E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ Qaa (QaJ E A W J) ∧
      Qaa (QaJ E A W J) ≤ Real.log L / 600 ∧
      Qaa (QaJ E A W J) ≤ L ^ (2 : ℕ) ∧
      Qaa (Qah E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.QbX E W hW,
    hP.Qds E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := Qap W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ Qaa (Qae E A W J j) ∧
        Qaa (Qae E A W J j) ≤ 2 * W := by
    simpa only [Qbd, Qae, A] using (hs.2.2 j.val).2
  have hp := QcY E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ Qaa (QaJ E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : Qaa (QaJ E A W J) ≤ Real.log L / 600 := by
    have hb := Qfa W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : Qaa (QaJ E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (Qe7 (QbR E A W J j)).trans hpoolpoly
lemma QbT (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : Qad A W J ≤ L)
    {d : ℕ} (hd : d ∈ QaE (Qae E A W J)) :
    d ≤ ⌊Real.exp (2 * L)⌋₊ := by
  have hb := Qc2 hA hW hL hd
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hb.1
  simpa only [Real.exp_log hdpos] using Real.exp_le_exp.mpr hb.2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QcI {α : Type*} [Fintype α] [Nonempty α]
    (E : α → Prop) : (Qas α).probability E =
      ((univ.filter E).card : ℝ) / Fintype.card α := by
  simp only [FiniteLaw.probability, FiniteLaw.average, Qas, ← mul_sum,
    sum_boole]
  ring
noncomputable def Qa8 (P : Finset ℕ) (A N : ℕ) : Finset (Fin N) :=
  univ.filter (fun j => avoidsPrimeSet P (A + j.val))
noncomputable def QaY (P : Finset ℕ) (A : ℕ × ℕ × ℕ) (N : ℕ) :
    Finset (Fin N × Fin N × Fin N) :=
  univ.filter (fun j => Qa3 P
    (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val))
lemma QfZ (P : Finset ℕ) (A N : ℕ) [NeZero N] :
    (Qa8 P A N).card = (N : ℝ) *
      (Qas (Fin N)).probability (fun j => avoidsPrimeSet P (A + j.val)) := by
  rw [QcI]
  simp only [Fintype.card_fin, Qa8]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN]
lemma QfV (P : Finset ℕ) (A : ℕ × ℕ × ℕ) (N : ℕ)
    [NeZero N] :
    (QaY P A N).card = (N : ℝ) ^ 3 *
      (Qas (Fin N × Fin N × Fin N)).probability
        (fun j => Qa3 P
          (A.1 + j.1.val, A.2.1 + j.2.1.val, A.2.2 + j.2.2.val)) := by
  rw [QcI]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, QaY]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN]
theorem Qgd (P Z : Finset ℕ) (A N : ℕ)
    (hZ : ∀ z ∈ Z, A ≤ z ∧ z < A + N ∧ avoidsPrimeSet P z) :
    Z.card ≤ (Qa8 P A N).card := by
  let offset (z : Z) : Fin N := ⟨(z : ℕ) - A, by
    have hz := hZ z z.property
    omega⟩
  let f : Z → Qa8 P A N := fun z => ⟨offset z, by
    have hz := hZ z z.property
    simp only [Qa8, mem_filter, mem_univ, true_and]
    change avoidsPrimeSet P (A + ((z : ℕ) - A))
    rw [Nat.add_sub_of_le hz.1]
    exact hz.2.2⟩
  have hf : Function.Injective f := by
    intro z w he
    have hv := congrArg (fun t : Qa8 P A N => (t : Fin N).val) he
    have hz := hZ z z.property
    have hw := hZ w w.property
    apply Subtype.ext
    change (z : ℕ) - A = (w : ℕ) - A at hv
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
noncomputable def Qba (Z : Finset ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
lemma Qej {Z : Finset ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)}
    (hq : q ∈ Qba Z) :
    q.1.1 ∈ Z ∧ q.1.2 ∈ Z ∧ q.2.1 ∈ Z ∧ q.2.2 ∈ Z ∧
      q.1.1 + q.1.2 = q.2.1 + q.2.2 := by
  simpa only [Qba, mem_filter, mem_product, and_assoc] using hq
theorem Qf0 (P Z : Finset ℕ) (A N : ℕ)
    (hZ : ∀ z ∈ Z, A ≤ z ∧ z < A + N ∧ avoidsPrimeSet P z) :
    (Qba Z).card ≤ (QaY P (A, A, A) N).card := by
  let Q := Qba Z
  have hq (q : Q) := Qej q.property
  let off (z : ℕ) (hz : z ∈ Z) : Fin N := ⟨z - A, by have := hZ z hz; omega⟩
  let f : Q → QaY P (A, A, A) N := fun q =>
    ⟨(off q.val.1.1 (hq q).1, off q.val.1.2 (hq q).2.1,
        off q.val.2.1 (hq q).2.2.1), by
      have h₁ := hZ q.val.1.1 (hq q).1
      have h₂ := hZ q.val.1.2 (hq q).2.1
      have h₃ := hZ q.val.2.1 (hq q).2.2.1
      have h₄ := hZ q.val.2.2 (hq q).2.2.2.1
      simp only [QaY, mem_filter, mem_univ, true_and]
      change Qa3 P
        (A + (q.val.1.1 - A), A + (q.val.1.2 - A), A + (q.val.2.1 - A))
      rw [Nat.add_sub_of_le h₁.1, Nat.add_sub_of_le h₂.1, Nat.add_sub_of_le h₃.1]
      refine ⟨h₁.2.2, h₂.2.2, h₃.2.2, ?_⟩
      intro p hp hd
      have he : (q.val.1.1 : ℤ) + q.val.1.2 - q.val.2.1 = q.val.2.2 := by
        have := (hq q).2.2.2.2
        omega
      rw [he] at hd
      exact h₄.2.2 p hp (Int.natCast_dvd_natCast.mp hd)⟩
  have hf : Function.Injective f := by
    intro q r he
    have he₁ := congrArg (fun t : QaY P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).1).val) he
    have he₂ := congrArg (fun t : QaY P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).2.1).val) he
    have he₃ := congrArg (fun t : QaY P (A, A, A) N =>
      ((t : Fin N × Fin N × Fin N).2.2).val) he
    change q.val.1.1 - A = r.val.1.1 - A at he₁
    change q.val.1.2 - A = r.val.1.2 - A at he₂
    change q.val.2.1 - A = r.val.2.1 - A at he₃
    have hq₁ := (hZ q.val.1.1 (hq q).1).1
    have hq₂ := (hZ q.val.1.2 (hq q).2.1).1
    have hq₃ := (hZ q.val.2.1 (hq q).2.2.1).1
    have hr₁ := (hZ r.val.1.1 (hq r).1).1
    have hr₂ := (hZ r.val.1.2 (hq r).2.1).1
    have hr₃ := (hZ r.val.2.1 (hq r).2.2.1).1
    have hqe := (hq q).2.2.2.2
    have hre := (hq r).2.2.2.2
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext <;> omega
    · apply Prod.ext <;> omega
  simpa only [Q, Fintype.card_coe] using Fintype.card_le_of_injective f hf
theorem QfY (P Z : Finset ℕ) (D h : ℕ) [NeZero D]
    (hh : 0 < h) (L U V : ℝ)
    (hZ : ∀ z ∈ Z, D ≤ z ∧ z < D + D ∧ avoidsPrimeSet P z)
    (h₁ : (Qas (Fin D)).probability
      (fun j => avoidsPrimeSet P (D + j.val)) ≤ U * L ^ (-99 / 100 : ℝ))
    (h₄ : (Qas (Fin D × Fin D × Fin D)).probability
      (fun j => Qa3 P
        (D + j.1.val, D + j.2.1.val, D + j.2.2.val)) ≤ V * L ^ (-99 / 25 : ℝ)) :
    (∀ θ, ‖Qal Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ)) ∧
      (∫ θ, ‖Qal Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * L ^ (-99 / 25 : ℝ) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hzr (z : ℕ) (hz : z ∈ Z) : (D : ℝ) ≤ z := by exact_mod_cast (hZ z hz).1
  have hc : (Z.card : ℝ) ≤ (D : ℝ) * (U * L ^ (-99 / 100 : ℝ)) := by
    calc
      _ ≤ ((Qa8 P D D).card : ℝ) := by
        exact_mod_cast Qgd P Z D D hZ
      _ = _ := QfZ P D D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hD.le
  have hq : ((Qba Z).card : ℝ) ≤
      (D : ℝ) ^ 3 * (V * L ^ (-99 / 25 : ℝ)) := by
    calc
      _ ≤ ((QaY P (D, D, D) D).card : ℝ) := by
        exact_mod_cast Qf0 P Z D D hZ
      _ = _ := QfV P (D, D, D) D
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  constructor
  · intro θ
    apply (QeA Z h (D : ℝ) hD hzr θ).trans
    exact (div_le_iff₀ hD).mpr (by nlinarith only [hc])
  · calc
      _ ≤ ((Qba Z).card : ℝ) * ((D : ℝ)⁻¹) ^ 4 :=
        QfX Z h hh (D : ℝ) hD hzr
      _ ≤ ((D : ℝ) ^ 3 * (V * L ^ (-99 / 25 : ℝ))) * ((D : ℝ)⁻¹) ^ 4 :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
theorem QaG.rough_fourier (hM : QaG) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (D h : ℕ), (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D → 0 < h →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      (∀ θ, ‖Qal Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ)) ∧
      (∫ θ, ‖Qal Z h θ‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
        V / (D : ℝ) * L ^ (-99 / 25 : ℝ) := by
  obtain ⟨C, hC, hprime⟩ := hM.rough_scale
  refine ⟨Real.exp C + 2, Real.exp (4 * C + 6) + 2, by positivity, by positivity, ?_⟩
  filter_upwards [hprime, eventually_ge_atTop (Real.exp 1),
    QbZ 1002 1 (by norm_num) zero_le_one,
    QbZ 1002 3 (by norm_num) (by norm_num)] with
    L hprimeL hL hb₁ hb₃
  intro D h hD hh Z hZ
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hDp : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hDN : 0 < D := by exact_mod_cast hDp
  let : NeZero D := ⟨hDN.ne'⟩
  let Y := Real.exp (L ^ (99 / 100 : ℝ))
  let P := sievePrimesUpTo Y
  let r := ⌈500 * Real.log L⌉₊
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := QbH Y p hp
  have hmax (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ Y := QcB Y hY p hp
  have hcard : (P.card : ℝ) ≤ Y := Qgo Y hY
  have hrlo : 220 * Real.log L ≤ (2 * r + 1 : ℕ) := by
    have hr : 500 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hrhi : (2 * r : ℕ) ≤ (1002 : ℝ) * Real.log L := by
    have hr : (r : ℝ) < 500 * Real.log L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have he₁ := hb₁ Y P.card D (2 * r) hY (Nat.cast_nonneg _) hcard le_rfl hrhi hD
  have he₃ := hb₃ Y P.card D (2 * r) hY (Nat.cast_nonneg _) hcard le_rfl hrhi hD
  have hup : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    have hp := hprimeL.2
    change (∑ p ∈ P, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L at hp
    linarith
  have hprob₁ := Qf5 P hP D D r L C Y hL₁ hY hmax
    hprimeL.1 hup hrlo
  have hprob₃ := Qf2 P hP (D, D, D) D r L C Y hL₁ hY hmax
    hprimeL.1 hprimeL.2 hrlo
  have hpower₁ : L ^ (-100 : ℝ) ≤ L ^ (-99 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hpower₃ : L ^ (-100 : ℝ) ≤ L ^ (-99 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  apply QfY P Z D h hh L (Real.exp C + 2)
    (Real.exp (4 * C + 6) + 2) hZ
  · exact hprob₁.trans (by nlinarith only [he₁, hpower₁])
  · exact hprob₃.trans (by nlinarith only [he₃, hpower₃])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaS (f g : ℕ → ℂ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (z : ℂ)⁻¹ * (f n * g (n + h * z))
noncomputable def QaR (f g : ℕ → ℂ) (Z : Finset ℕ) (h Y : ℕ) : ℂ :=
  positivePrefix (QaS f g Z h) Y / (Y : ℂ)
lemma QeB (f g : ℕ → ℂ) (hf : OneBounded f) (hg : OneBounded g)
    (Z : Finset ℕ) (h n : ℕ) (hn : 0 < n) :
    ‖QaS f g Z h n‖ ≤ ∑ z ∈ Z, (z : ℝ)⁻¹ := by
  have hh := QeF Z (fun z => (z : ℂ)⁻¹)
    (fun z => h * z) f g hf hg 1 0 n hn
  simpa only [QcJ, QaS, Nat.mod_one, ite_true,
    norm_inv, Complex.norm_natCast] using hh
lemma QgD (f g : ℕ → ℂ) (Z : Finset ℕ) (D h Y : ℕ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    QaM (QaS f g Z h) Y D =
      (D : ℂ)⁻¹ * ∑ v ∈ range Y, ∫ θ,
        Qal Z h θ * Qat f D (v + 1) θ *
          QaH g ((2 * h + 1) * D) (v + 1) θ
            ∂AddCircle.haarAddCircle := by
  unfold QaM
  congr 1
  calc
    _ = ∑ m ∈ Icc 1 D,
        positivePrefix (fun n => QaS f g Z h (n + m)) Y := by
      simpa only [Nat.zero_add] using (sum_Icc_shift
        (fun m => positivePrefix (fun n => QaS f g Z h (n + m)) Y) 0 D).symm
    _ = _ := by
      rw [QgC f g Z D h Y hZ]
      rfl
lemma rough_window_energy_sum_bound (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (D Q Y : ℕ) :
    (∑ v ∈ range Y,
      Real.sqrt (∫ θ, ‖Qat f D (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle) *
      Real.sqrt (∫ θ, ‖QaH g Q (v + 1) θ‖ ^ 2
        ∂AddCircle.haarAddCircle)) ≤ (Y : ℝ) * (Real.sqrt D * Real.sqrt Q) := by
  calc
    _ ≤ ∑ _v ∈ range Y, Real.sqrt (D : ℝ) * Real.sqrt Q := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul
        (Real.sqrt_le_sqrt (Qd5 f hf D (v + 1)))
        (Real.sqrt_le_sqrt (Qd4 g hg Q (v + 1)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp
theorem Qf1 (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖Qal Z h θ‖ ≤ U)
    (hV : (∫ θ, ‖Qal Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖Qat f D (v + 1) θ‖) ≤ K) :
    ‖∑ v ∈ range Y, ∫ θ,
      Qal Z h θ * Qat f D (v + 1) θ *
        QaH g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤
      ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V := by
  have hh := QdO (range Y) (Qal Z h)
    (fun v => Qat f D (v + 1))
    (fun v => QaH g ((2 * h + 1) * D) (v + 1))
    (QbA _ _ _)
    (fun v _ => Qde f D (v + 1))
    (fun v _ => Qdd g ((2 * h + 1) * D) (v + 1))
    ε U ((2 * h + 1) * D) K hε hU (by positivity) hK hB
    (fun v _ θ => by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        norm_backwardWindowPolynomial_le g hg ((2 * h + 1) * D) (v + 1) θ) hF
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hε.le
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      rough_window_energy_sum_bound f g hf hg D ((2 * h + 1) * D) Y
  · exact mul_le_mul_of_nonneg_left hV (by positivity)
lemma QeG (f g : ℕ → ℂ)
    (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) (W : ℝ)
    (hW : ‖∑ v ∈ range Y, ∫ θ,
      Qal Z h θ * Qat f D (v + 1) θ *
        QaH g ((2 * h + 1) * D) (v + 1) θ
          ∂AddCircle.haarAddCircle‖ ≤ W) :
    ‖QaM (QaS f g Z h) Y D / (Y : ℂ)‖ ≤
      W / ((Y : ℝ) * D) := by
  rw [QgD f g Z D h Y hZ,
    norm_div, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ (D : ℝ)⁻¹ * W / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hYr.le
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
theorem Qf9 (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D)
    (ε U V K : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hB : ∀ θ, ‖Qal Z h θ‖ ≤ U)
    (hV : (∫ θ, ‖Qal Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V)
    (hF : ∀ θ, (∑ v ∈ range Y, ‖Qat f D (v + 1) θ‖) ≤ K) :
    ‖QaR f g Z h Y‖ ≤
      2 * (D : ℝ) / Y * (∑ z ∈ Z, (z : ℝ)⁻¹) +
      (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * h + 1) * D))) +
        (U * ((2 * h + 1) * D) * K / ε ^ 4) * V) / ((Y : ℝ) * D) := by
  let u := QaS f g Z h
  have he := Qex u Y D hY hD
    (∑ z ∈ Z, (z : ℝ)⁻¹) (sum_nonneg (fun z _ => by positivity))
    (fun n hn => QeB f g hf hg Z h n hn)
  have hc := QeG f g Z D h Y hD hY hZ _
    (Qf1 f g hf hg Z D h Y ε U V K hε hU hK hB hV hF)
  calc
    ‖QaR f g Z h Y‖ = ‖QaM u Y D / (Y : ℂ) -
        (QaM u Y D - positivePrefix u Y) / (Y : ℂ)‖ := by
      congr 1
      dsimp [QaR, u]
      ring
    _ ≤ ‖QaM u Y D / (Y : ℂ)‖ +
        ‖(QaM u Y D - positivePrefix u Y) / (Y : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add hc he
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qdp :
    ∀ᶠ L : ℝ in atTop, 4 * Real.log L ≤ L ^ (39 / 200 : ℝ) := by
  have hh := (isLittleO_log_rpow_atTop
    (show 0 < (39 / 200 : ℝ) by norm_num)).bound (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1, hh] with L hL h
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at h
  linarith
theorem Qdr :
    ∀ᶠ L : ℝ in atTop, ∀ X D : ℕ,
      (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) ≤ Real.log D →
      Real.log D ≤ 2 * L → L ^ (560 : ℝ) ≤ Real.log X →
      mrtShortError X D ≤ 2 * L ^ (-4 / 5 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qdp] with L hL hlog hsmall
  intro X D hDlower hDupper hXlower
  have hLp : 0 < L := by linarith
  have hDlog : 0 < Real.log (D : ℝ) :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLp _)).trans_le hDlower
  have hloglog : Real.log (Real.log (D : ℝ)) ≤ 2 * Real.log L := by
    have hh := Real.log_le_log hDlog hDupper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLp.ne'] at hh
    have htwo : Real.log 2 ≤ 1 := by
      have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hfirst : Real.log (Real.log (D : ℝ)) / Real.log D ≤ L ^ (-4 / 5 : ℝ) := by
    calc
      _ ≤ (2 * Real.log L) / Real.log D := div_le_div_of_nonneg_right hloglog hDlog.le
      _ ≤ (2 * Real.log L) / ((1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDlower
      _ = (4 * Real.log L) / L ^ (199 / 200 : ℝ) := by ring
      _ ≤ L ^ (39 / 200 : ℝ) / L ^ (199 / 200 : ℝ) :=
        div_le_div_of_nonneg_right hsmall (by positivity)
      _ = L ^ (-4 / 5 : ℝ) := by rw [← Real.rpow_sub hLp]; norm_num
  have hsecond : (Real.log (X : ℝ)) ^ (-1 / 700 : ℝ) ≤ L ^ (-4 / 5 : ℝ) := by
    calc
      _ ≤ (L ^ (560 : ℝ)) ^ (-1 / 700 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLp _) hXlower (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hLp.le]; norm_num
  exact add_le_add hfirst hsecond |>.trans_eq (by ring)
theorem Qdq :
    ∀ᶠ L : ℝ in atTop, ∀ X D : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ X →
      mrtShortError X D ≤ 2 * L ^ (-4 / 5 : ℝ) := by
  have hsmall := (tendsto_rpow_atTop
    (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (2 * Real.log 2))
  have hlarge := (tendsto_rpow_atTop
    (show 0 < (440 : ℝ) by norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, Qdr, hsmall, hlarge]
    with L hL hscale hs hl
  intro X D hDlower hDupper hXlower
  have hLp : 0 < L := by linarith
  have hDp : (0 : ℝ) < D :=
    (mul_pos (by norm_num) (Real.exp_pos _)).trans_le hDlower
  apply hscale X D
  · have hh := Real.log_le_log (show (0 : ℝ) < (1 / 2 : ℝ) *
        Real.exp (L ^ (199 / 200 : ℝ)) by positivity) hDlower
    rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] at hh
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hhalf] at hh
    linarith
  · have hh := Real.log_le_log hDp hDupper
    simpa only [Real.log_exp] using hh
  · have hh := Real.log_le_log (Real.exp_pos _) hXlower
    rw [Real.log_exp] at hh
    have hp : (1 / 2 : ℝ) * L ^ (1000 : ℝ) ≥ L ^ (560 : ℝ) := by
      have he : L ^ (1000 : ℝ) = L ^ (560 : ℝ) * L ^ (440 : ℝ) := by
        rw [← Real.rpow_add hLp]
        norm_num
      rw [he]
      nlinarith [Real.rpow_pos_of_pos hLp (560 : ℝ)]
    exact hp.trans hh
theorem QaF.progression_window_scale (hMRT : QaF) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (Y D l : ℕ),
      1 ≤ Y → 10 ≤ D → D ≤ Y + 1 →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y + 1 : ℕ) →
      ∀ [NeZero l] (a : ZMod l) (θ : AddCircle (1 : ℝ)),
        (∑ v ∈ Finset.range Y,
          ‖Qat (Qab liouville l a) D (v + 1) θ‖) ≤
            C * Y * D * L ^ (-4 / 5 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hMRT.progression_window_polynomials
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [Qdq, eventually_ge_atTop 1]
    with L hscale hL
  intro Y D l hY hD hDY hDlower hDupper hYlower _ a θ
  have he := hscale (Y + 1) D hDlower hDupper hYlower
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hLp : 0 < L := by linarith
  calc
    _ ≤ C * (D : ℝ) * (Y + 1 : ℕ) * mrtShortError (Y + 1) D :=
      hbound Y D l hD hDY a θ
    _ ≤ C * (D : ℝ) * (Y + 1 : ℕ) * (2 * L ^ (-4 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ C * (D : ℝ) * (2 * Y) * (2 * L ^ (-4 / 5 : ℝ)) := by
      have hy : ((Y + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qf8 (Z : Finset ℕ) (h : ℕ) (U : ℝ)
    (hU : ‖Qal Z h 0‖ ≤ U) :
    (∑ z ∈ Z, (z : ℝ)⁻¹) ≤ U := by
  have he : Qal Z h 0 = ((∑ z ∈ Z, (z : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [Qal, Qak, fourier_eval_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [he, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg (fun z _ => by positivity))] at hU
  exact hU
lemma Qgf (D h : ℕ) :
    Real.sqrt (D : ℝ) * Real.sqrt ((2 * (h : ℝ) + 1) * D) ≤
      (2 * (h : ℝ) + 1) * D := by
  have ht : (D : ℝ) ≤ (2 * (h : ℝ) + 1) * D := by
    nlinarith [show (0 : ℝ) ≤ (h : ℝ) * D by positivity]
  calc
    _ ≤ Real.sqrt ((2 * (h : ℝ) + 1) * D) *
        Real.sqrt ((2 * (h : ℝ) + 1) * D) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _)
    _ = _ := by rw [← pow_two, Real.sq_sqrt (by positivity)]
lemma Qf3 (L : ℝ) (hL : 0 < L) :
    L ^ (-99 / 100 : ℝ) * L ^ (-4 / 5 : ℝ) * L ^ (-99 / 25 : ℝ) /
        (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ (-31 / 20 : ℝ) := by
  have hp : (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ) = L ^ ((-21 / 20 : ℝ) * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  rw [hp, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_sub hL]
  norm_num
lemma Qf7 (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (ε * ((Y : ℝ) * (Real.sqrt D * Real.sqrt ((2 * (h : ℝ) + 1) * D)))) /
      ((Y : ℝ) * D) ≤ (2 * (h : ℝ) + 1) * ε := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ (ε * ((Y : ℝ) * ((2 * (h : ℝ) + 1) * D))) / ((Y : ℝ) * D) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Qgf D h) hYr.le) hε)
        (mul_pos hYr hDr).le
    _ = _ := by field_simp
lemma Qf4 (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (L U V K : ℝ) (hL : 0 < L) :
    (((U * L ^ (-99 / 100 : ℝ)) * ((2 * (h : ℝ) + 1) * D) *
        (K * Y * D * L ^ (-4 / 5 : ℝ)) / (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) *
        (V / D * L ^ (-99 / 25 : ℝ))) / ((Y : ℝ) * D) =
      (2 * (h : ℝ) + 1) * U * V * K * L ^ (-31 / 20 : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hpow : L ^ (-21 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  calc
    _ = ((2 * (h : ℝ) + 1) * U * V * K) *
        (L ^ (-99 / 100 : ℝ) * L ^ (-4 / 5 : ℝ) * L ^ (-99 / 25 : ℝ) /
          (L ^ (-21 / 20 : ℝ)) ^ (4 : ℕ)) := by
      field_simp
    _ = _ := by rw [Qf3 L hL]
theorem Qgb (f g : ℕ → ℂ) (hf : OneBounded f)
    (hg : OneBounded g) (Z : Finset ℕ) (D h Y : ℕ) (hD : 0 < D) (hY : 0 < Y)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) (L U V K : ℝ)
    (hL : 1 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hendpoint : (D : ℝ) / Y ≤ L ^ (-21 / 20 : ℝ))
    (hB : ∀ θ, ‖Qal Z h θ‖ ≤ U * L ^ (-99 / 100 : ℝ))
    (hfourth : (∫ θ, ‖Qal Z h θ‖ ^ 4
      ∂AddCircle.haarAddCircle) ≤ V / D * L ^ (-99 / 25 : ℝ))
    (hF : ∀ θ, (∑ v ∈ range Y, ‖Qat f D (v + 1) θ‖) ≤
      K * Y * D * L ^ (-4 / 5 : ℝ)) :
    ‖QaR f g Z h Y‖ ≤
      (2 * U + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K) *
        L ^ (-21 / 20 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hmass : (∑ z ∈ Z, (z : ℝ)⁻¹) ≤ U := by
    apply (Qf8 Z h _ (hB 0)).trans
    have hp : L ^ (-99 / 100 : ℝ) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hL (show (-99 / 100 : ℝ) ≤ 0 by norm_num)
    exact (mul_le_mul_of_nonneg_left hp hU).trans_eq (mul_one U)
  have he : 2 * (D : ℝ) / Y * (∑ z ∈ Z, (z : ℝ)⁻¹) ≤
      2 * U * L ^ (-21 / 20 : ℝ) := by
    calc
      _ = 2 * ((D : ℝ) / Y) * (∑ z ∈ Z, (z : ℝ)⁻¹) := by ring
      _ ≤ 2 * L ^ (-21 / 20 : ℝ) * U :=
        mul_le_mul (mul_le_mul_of_nonneg_left hendpoint (by norm_num)) hmass
          (sum_nonneg (fun z _ => by positivity)) (by positivity)
      _ = _ := by ring
  have hraw := Qf9 f g hf hg Z D h Y hD hY hZ
    (L ^ (-21 / 20 : ℝ)) (U * L ^ (-99 / 100 : ℝ))
    (V / D * L ^ (-99 / 25 : ℝ)) (K * Y * D * L ^ (-4 / 5 : ℝ))
    (Real.rpow_pos_of_pos hLp _) (by positivity) (by positivity) hB hfourth hF
  have hlow := Qf7 D h Y hD hY
    (L ^ (-21 / 20 : ℝ)) (Real.rpow_nonneg hLp.le _)
  have hhigh := Qf4 D h Y hD hY L U V K hLp
  have hgap : L ^ (-31 / 20 : ℝ) ≤ L ^ (-21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  apply hraw.trans
  rw [add_div, hhigh]
  have ht := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ (2 * (h : ℝ) + 1) * U * V * K by positivity)
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qgc (L : ℝ) (hL : 10 ≤ L) (D Y : ℕ)
    (hD : (D : ℝ) ≤ Real.exp (2 * L))
    (hY : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Y) :
    (D : ℝ) / Y ≤ L ^ (-21 / 20 : ℝ) := by
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hYp : (0 : ℝ) < Y := (Real.exp_pos _).trans_le hY
  have hp : L ^ (2 : ℝ) ≤ L ^ (1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hsq : (10 : ℝ) * L ≤ L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hL hLp.le
    nlinarith only [hh]
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hgap : 2 * L - (1 / 2 : ℝ) * L ^ (1000 : ℝ) ≤
      Real.log L * (-21 / 20 : ℝ) := by
    norm_num only [Real.rpow_two] at hp
    nlinarith only [hp, hsq, hlog, hL]
  calc
    _ ≤ Real.exp (2 * L) / Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) :=
      div_le_div₀ (Real.exp_pos _).le hD (Real.exp_pos _) hY
    _ = Real.exp (2 * L - (1 / 2 : ℝ) * L ^ (1000 : ℝ)) := (Real.exp_sub _ _).symm
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hLp (-21 / 20 : ℝ)]
      exact Real.exp_le_exp.mpr hgap
theorem Qdv :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D → 10 ≤ D := by
  have hg := ((Real.tendsto_exp_atTop.comp
    (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num))).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)).eventually (eventually_ge_atTop 10)
  filter_upwards [hg] with L hL
  intro D hD
  exact_mod_cast hL.trans hD
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qf6 (hM : QaG)
    (hMRT : QaF) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ Y D l : ℕ,
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
      (D : ℝ) ≤ Real.exp (2 * L) →
      Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Y →
      ∀ [NeZero l] (a : ZMod l) (Z : Finset ℕ),
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖QaR (Qab liouville l a) liouville Z h Y‖ ≤
        C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hFourier⟩ := hM.rough_fourier
  obtain ⟨K, hK, hWindow⟩ := hMRT.progression_window_scale
  let C := 2 * U + (2 * (h : ℝ) + 1) + (2 * (h : ℝ) + 1) * U * V * K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hFourier, hWindow, Qdv,
    eventually_ge_atTop 10] with L hFourierL hWindowL hLowerL hL
  intro Y D l hDlower hDupper hYlower _ a Z hZ
  have hL₁ : 1 ≤ L := by linarith
  have hD₁₀ : 10 ≤ D := hLowerL D hDlower
  have hYp : (0 : ℝ) < Y := (Real.exp_pos _).trans_le hYlower
  have hYN : 0 < Y := by exact_mod_cast hYp
  have hratio := Qgc L hL D Y hDupper hYlower
  have hrat₁ : (D : ℝ) / Y ≤ 1 := hratio.trans (by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hL₁ (show (-21 / 20 : ℝ) ≤ 0 by norm_num))
  have hDY : D ≤ Y := by exact_mod_cast (div_le_one hYp).mp hrat₁
  have hYplus : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y + 1 : ℕ) :=
    hYlower.trans (by exact_mod_cast Nat.le_succ Y)
  obtain ⟨hB, hFourth⟩ := hFourierL D h hDlower hh Z hZ
  exact Qgb (Qab liouville l a) liouville
    (Qbc.Qab l a) Qbc Z D h Y
    (by omega) hYN (fun z hz => by have := (hZ z hz).2.1; omega)
    L U V K hL₁ hU.le hV.le hK.le hratio hB hFourth
    (fun θ => hWindowL Y D l (by omega) hD₁₀ (by omega)
      hDlower hDupper hYplus a θ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qfx (hM : QaG)
    (hMRT : QaF) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y l : ℕ), Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y : ℝ) →
      ∀ [NeZero l] (a : ZMod l) (M τ : ℝ), 0 < τ → τ < 2 →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖QaR (Qab liouville l a) liouville Z h Y‖ ≤
        C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := Qf6 hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro Y l hY _ a M τ hτ hτtwo Z hZ
  by_cases hz : Z.Nonempty
  · obtain ⟨z, hz⟩ := hz
    have hzdata := hZ z hz
    have hzm : 0 < τ * M := (Real.exp_pos _).trans_le (hzdata.2.2.1.trans hzdata.2.1)
    have hMpos : 0 < M := by
      rcases mul_pos_iff.mp hzm with hpos | hneg
      · exact hpos.2
      · linarith [hneg.1]
    have hceil : (Nat.ceil M : ℝ) ≤ z := by exact_mod_cast Nat.ceil_le.mpr hzdata.1
    have hlow : (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ Nat.ceil M := by
      have hMc : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      nlinarith [hzdata.2.1, hzdata.2.2.1]
    have hupp : (Nat.ceil M : ℝ) ≤ Real.exp (2 * L) := hceil.trans hzdata.2.2.2.1
    apply hb Y (Nat.ceil M) l hlow hupp hY a Z
    intro z hz
    have hzD : Nat.ceil M ≤ z := Nat.ceil_le.mpr (hZ z hz).1
    have hMceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hzupper : (z : ℝ) < 2 * (Nat.ceil M : ℝ) := by
      nlinarith [(hZ z hz).2.1]
    have hzupperNat : z < Nat.ceil M + Nat.ceil M := by
      have ht : z < 2 * Nat.ceil M := by exact_mod_cast hzupper
      omega
    exact ⟨hzD, hzupperNat, (hZ z hz).2.2.2.2⟩
  · have he : Z = ∅ := not_nonempty_iff_eq_empty.mp hz
    subst Z
    simp only [QaR, QaS, sum_empty, positivePrefix, sum_const_zero,
      zero_div, norm_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hL) _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qgx (l : ℕ) [NeZero l] (Z : Finset ℕ)
    (F : ZMod l → ℕ → ℂ) :
    (∑ r : ZMod l, ∑ z ∈ Z.filter (fun z : ℕ => (z : ZMod l) = r), F r z) =
      ∑ z ∈ Z, F (z : ZMod l) z := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp
noncomputable def Qbk (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  ∑ z ∈ Z, (z : ℂ)⁻¹ *
    (Qab liouville l (b * (z : ZMod l)) n * liouville (n + h * z))
noncomputable def QbG (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h Y : ℕ) : ℂ :=
  positivePrefix (Qbk l b Z h) Y / (Y : ℂ)
lemma QfO (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h n : ℕ) :
    Qbk l b Z h n =
      ∑ r : ZMod l, QaS (Qab liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h n := by
  exact (Qgx l Z (fun r z => (z : ℂ)⁻¹ *
    (Qab liouville l (b * r) n * liouville (n + h * z)))).symm
lemma QfN (l : ℕ) [NeZero l] (b : ZMod l)
    (Z : Finset ℕ) (h Y : ℕ) :
    QbG l b Z h Y =
      ∑ r : ZMod l, QaR (Qab liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h Y := by
  simp only [QbG, positivePrefix, QfO,
    QaR]
  rw [sum_comm, sum_div]
theorem Qfw (hM : QaG)
    (hMRT : QaF) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y l : ℕ), Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (Y : ℝ) →
      ∀ [NeZero l] (b : ZMod l) (M τ : ℝ), 0 < τ → τ < 2 →
      ∀ Z : Finset ℕ,
      (∀ z ∈ Z, M ≤ (z : ℝ) ∧ (z : ℝ) ≤ τ * M ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.exp (2 * L) ∧
        avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖QbG l b Z h Y‖ ≤ (l : ℝ) * C * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := Qfx hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro Y l hY _ b M τ hτ hτtwo Z hZ
  rw [QfN]
  calc
    _ ≤ ∑ r : ZMod l, ‖QaR (Qab liouville l (b * r))
        liouville (Z.filter (fun z : ℕ => (z : ZMod l) = r)) h Y‖ := norm_sum_le _ _
    _ ≤ ∑ _r : ZMod l, C * L ^ (-21 / 20 : ℝ) := by
      apply sum_le_sum
      intro r _
      exact hb Y l hY (b * r) M τ hτ hτtwo _ (fun z hz => hZ z (mem_filter.mp hz).1)
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qe5 (F : ℕ → ℂ) (N : ℕ) (E : ℝ)
    (hF : ‖positivePrefix F N / (N : ℂ)‖ ≤ E) :
    ‖positivePrefix F N‖ ≤ (N : ℝ) * E := by
  by_cases hN : N = 0
  · simp [hN, positivePrefix]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [norm_div, Complex.norm_natCast] at hF
  have ht := (div_le_iff₀ hNp).mp hF
  nlinarith only [ht]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgY (l : ℕ) (b : ZMod l) (u z v : ℕ)
    (hu : IsUnit (u : ZMod l)) :
    ((u * v : ℕ) : ZMod l) = b * ((u * z : ℕ) : ZMod l) ↔
      (v : ZMod l) = b * (z : ZMod l) := by
  simp only [Nat.cast_mul]
  rw [show b * ((u : ZMod l) * z) = (u : ZMod l) * (b * z) by ring,
    hu.mul_right_inj]
lemma Qeh (u v z h : ℕ) (hu : 0 < u) :
    liouville (u * v) * liouville (u * v + h * (u * z)) =
      liouville v * liouville (v + h * z) := by
  rw [show u * v + h * (u * z) = u * (v + h * z) by ring]
  simp only [liouville_mul]
  calc
    _ = liouville u ^ 2 * (liouville v * liouville (v + h * z)) := by ring
    _ = _ := by rw [liouville_sq hu.ne', one_mul]
lemma Qca (l : ℕ) [NeZero l] (b : ZMod l)
    (u v z h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) :
    Qab liouville l (b * ((u * z : ℕ) : ZMod l)) (u * v) *
        liouville (u * v + h * (u * z)) =
      Qab liouville l (b * (z : ZMod l)) v * liouville (v + h * z) := by
  simp only [Qab, QgY l b u z v hunit]
  split_ifs
  · exact Qeh u v z h hu
  · simp only [zero_mul]
noncomputable def Qbs (l : ℕ) [NeZero l] (b : ZMod l)
    (u : ℕ) (Z : Finset ℕ) (h n : ℕ) : ℂ :=
  Qaf u n * ∑ z ∈ Z, (z : ℂ)⁻¹ *
    (Qab liouville l (b * ((u * z : ℕ) : ZMod l)) n *
      liouville (n + h * (u * z)))
lemma QeX (l : ℕ) [NeZero l] (b : ZMod l)
    (u : ℕ) (Z : Finset ℕ) (h X : ℕ) (hu : 0 < u)
    (hunit : IsUnit (u : ZMod l)) :
    positivePrefix (Qbs l b u Z h) X =
      positivePrefix (Qbk l b Z h) (X / u) := by
  unfold Qbs
  rw [QbV _ u X hu]
  congr 1
  funext v
  apply sum_congr rfl
  intro z _
  rw [Qca l b u v z h hu hunit]
lemma Qeu (a b n : ℕ) (hab : a.Coprime b) :
    Qaf a n * Qaf b n =
      Qaf (a * b) n := by
  have he : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [Qaf, he]
  split_ifs <;> simp_all
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qe3 (f : ℕ → ℂ) (hf : OneBounded f)
    (N M : ℕ) (hNM : N ≤ M) :
    ‖positivePrefix f M - positivePrefix f N‖ ≤ (M - N : ℕ) := by
  have he : positivePrefix f M = positivePrefix f N +
      positivePrefix (fun n => f (N + n)) (M - N) := by
    unfold positivePrefix
    have hs := sum_range_add (fun n => f (n + 1)) N (M - N)
    rw [Nat.add_sub_of_le hNM] at hs
    simpa only [Nat.add_assoc] using hs
  rw [he, add_sub_cancel_left]
  simpa only [mul_one] using Qbr (fun n => f (N + n)) (M - N) 1
    (fun n hn => hf _ (by omega))
lemma Qfz (f : ℕ → ℂ) (hf : OneBounded f) (X Y : ℝ)
    (hY : 0 < Y) (hYX : Y ≤ X) :
    ‖positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ)‖ ≤
      2 * (X - Y) / X + 1 / X := by
  have hX : 0 < X := hY.trans_le hYX
  have hNM : ⌊Y⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hYX
  have hN : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY.le
  have hM : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX.le
  have hlow := Nat.lt_floor_add_one Y
  have hdiff : ((⌊X⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ X - Y + 1 := by
    rw [Nat.cast_sub hNM]
    linarith
  have hnormN : ‖positivePrefix f ⌊Y⌋₊‖ ≤ (⌊Y⌋₊ : ℝ) := by
    simpa only [mul_one] using Qbr f ⌊Y⌋₊ 1 hf
  have hnorm : ‖positivePrefix f ⌊Y⌋₊‖ ≤ Y := hnormN.trans hN
  have hinv : 0 ≤ 1 / Y - 1 / X := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hY hYX)
  have he : positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ) =
      positivePrefix f ⌊Y⌋₊ * (((1 / Y - 1 / X : ℝ) : ℂ)) -
        (positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊) / (X : ℂ) := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖positivePrefix f ⌊Y⌋₊ * (((1 / Y - 1 / X : ℝ) : ℂ))‖ +
        ‖(positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊) / (X : ℂ)‖ := norm_sub_le _ _
    _ = ‖positivePrefix f ⌊Y⌋₊‖ * (1 / Y - 1 / X) +
        ‖positivePrefix f ⌊X⌋₊ - positivePrefix f ⌊Y⌋₊‖ / X := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
    _ ≤ Y * (1 / Y - 1 / X) + (X - Y + 1) / X := by
      exact add_le_add (mul_le_mul_of_nonneg_right hnorm hinv)
        (div_le_div_of_nonneg_right
          ((Qe3 f hf _ _ hNM).trans hdiff) hX.le)
    _ = _ := by field_simp; ring
lemma Qfy (f : ℕ → ℂ) (hf : OneBounded f) (X Y η : ℝ)
    (hX : 0 < X) (_hη : 0 ≤ η) (hYlow : X * Real.exp (-η) ≤ Y) (hYX : Y ≤ X) :
    ‖positivePrefix f ⌊Y⌋₊ / (Y : ℂ) - positivePrefix f ⌊X⌋₊ / (X : ℂ)‖ ≤
      2 * η + 1 / X := by
  have hY : 0 < Y := (mul_pos hX (Real.exp_pos _)).trans_le hYlow
  apply (Qfz f hf X Y hY hYX).trans
  have hexp : 1 - η ≤ Real.exp (-η) := by
    have he := Real.add_one_le_exp (-η)
    linarith
  have hy : X - Y ≤ X * η := by nlinarith
  have hd : (X - Y) / X ≤ η := (div_le_iff₀ hX).mpr (by nlinarith)
  calc
    _ = 2 * ((X - Y) / X) + 1 / X := by ring
    _ ≤ _ := by linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaW (l : ℕ) [NeZero l] (b : ZMod l)
    (u h n : ℕ) : ℂ :=
  Qaf u n *
    (Qab liouville l (b * (u : ZMod l)) n * liouville (n + h * u))
lemma QdQ (l : ℕ) [NeZero l] (b : ZMod l)
    (u h N : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) :
    positivePrefix (QaW l b u h) N =
      positivePrefix (fun n => Qab liouville l b n * liouville (n + h)) (N / u) := by
  unfold QaW
  rw [QbV _ u N hu]
  congr 1
  funext v
  simpa only [Nat.cast_one, mul_one] using Qca l b u v 1 h hu hunit
lemma Qfo (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) :
    OneBounded (fun n => Qab liouville l b n * liouville (n + h)) := by
  intro n hn
  dsimp only [Qab]
  split_ifs
  · rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (Qbc n hn)
        (Qbc (n + h) (by omega)) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · simp only [zero_mul, norm_zero, zero_le_one]
lemma QdR (l : ℕ) [NeZero l] (b : ZMod l)
    (u h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l)) (T : ℝ) (hT : 0 < T) :
    positivePrefix (QaW l b u h) ⌊T⌋₊ / (T : ℂ) =
      (1 / (u : ℂ)) *
        (positivePrefix (fun n => Qab liouville l b n * liouville (n + h))
          ⌊T / u⌋₊ / ((T / u : ℝ) : ℂ)) := by
  rw [QdQ l b u h _ hu hunit, Nat.floor_div_natCast]
  push_cast
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
lemma QdP (l : ℕ) [NeZero l] (b : ZMod l)
    (u h : ℕ) (hu : 0 < u) (hunit : IsUnit (u : ZMod l))
    (X T η : ℝ) (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : X * Real.exp (-η) ≤ T / u) (hhi : T / u ≤ X) :
    ‖positivePrefix (QaW l b u h) ⌊T⌋₊ / (T : ℂ) -
      (1 / (u : ℂ)) *
        (positivePrefix (fun n => Qab liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤ (1 / (u : ℝ)) * (2 * η + 1 / X) := by
  have hY : 0 < T / u := (mul_pos hX (Real.exp_pos _)).trans_le hlo
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hT : 0 < T := by
    rcases div_pos_iff.mp hY with hp | hn
    · exact hp.1
    · linarith [hn.2]
  rw [QdR l b u h hu hunit T hT, ← mul_sub, norm_mul]
  have hc := Qfy _ (Qfo l b h)
    X (T / u) η hX hη hlo hhi
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdV {ι : Type*} (l : ℕ) [NeZero l] (b : ZMod l)
    (h : ℕ) (U : Finset ι) (u : ι → ℕ) (weight : ι → ℝ)
    (hweight : ∀ i ∈ U, 0 ≤ weight i) (hu : ∀ i ∈ U, 0 < u i)
    (hunit : ∀ i ∈ U, IsUnit (u i : ZMod l)) (X T η : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : ∀ i ∈ U, X * Real.exp (-η) ≤ T / u i)
    (hhi : ∀ i ∈ U, T / u i ≤ X) :
    ‖(∑ i ∈ U, (weight i : ℂ) *
        (positivePrefix (QaW l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) *
        (positivePrefix (fun n => Qab liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      (∑ i ∈ U, weight i / (u i : ℝ)) * (2 * η + 1 / X) := by
  let F := positivePrefix
    (fun n => Qab liouville l b n * liouville (n + h)) ⌊X⌋₊ / (X : ℂ)
  have he : (∑ i ∈ U, (weight i : ℂ) *
      (positivePrefix (QaW l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) * F =
      ∑ i ∈ U, (weight i : ℂ) *
        ((positivePrefix (QaW l b (u i) h) ⌊T⌋₊ / (T : ℂ)) -
          (1 / (u i : ℂ)) * F) := by
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ U, weight i * ((1 / (u i : ℝ)) * (2 * η + 1 / X)) := by
      apply sum_le_sum
      intro i hiU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight i hiU)]
      exact mul_le_mul_of_nonneg_left
        (QdP l b (u i) h (hu i hiU) (hunit i hiU) X T η hX hη
          (hlo i hiU) (hhi i hiU)) (hweight i hiU)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qar (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
lemma QcL (q : ℕ) : 0 ≤ Qar q := by
  unfold Qar
  positivity
def Qa0 (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qby (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (η X : ℝ) (hX : 0 < X) (j : ℤ)
    (hb : Qa0 η (Real.log d) j q) :
    X * Real.exp (-η) ≤ (X * Real.exp ((j : ℝ) * η)) / (d * q : ℕ) ∧
      (X * Real.exp ((j : ℝ) * η)) / (d * q : ℕ) ≤ X := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.mul_pos hd hq
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hdR.ne' hqR.ne']
    ring
  have hl : Real.exp ((j : ℝ) * η) ≤ (d * q : ℕ) := by
    calc
      _ ≤ Real.exp (Real.log (d * q : ℕ)) := Real.exp_le_exp.mpr (by rw [hlog]; exact hb.1)
      _ = _ := Real.exp_log hu
  have hh : (d * q : ℕ) ≤ Real.exp (((j : ℝ) + 1) * η) := by
    calc
      _ = Real.exp (Real.log (d * q : ℕ)) := (Real.exp_log hu).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hlog]; exact hb.2.le)
  constructor
  · apply (le_div_iff₀ hu).mpr
    have he : Real.exp (-η) * Real.exp (((j : ℝ) + 1) * η) =
        Real.exp ((j : ℝ) * η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ (X * Real.exp (-η)) * Real.exp (((j : ℝ) + 1) * η) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [mul_assoc, he]
  · apply (div_le_iff₀ hu).mpr
    exact mul_le_mul_of_nonneg_left hl hX.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qay (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    Qa0 η (Real.log d) j q
lemma QeH (L η : ℝ) (j : ℤ) (d q : ℕ)
    (he : Qay L η j d q) : Qa0 η (Real.log d) j q := he.2.2.2
lemma QeJ (D Q : Finset ℕ) (hD : ∀ d ∈ D, 0 < d)
    (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (hL : 1 ≤ L) :
    (∑ j ∈ Qao L η, ∑ d ∈ D,
      ∑ q ∈ Qaz Q ⌊100 * Real.log L⌋₊,
        if Qay L η j d q then
          Qar q / (d * q : ℕ) else 0) =
      QaT D Q L η := by
  unfold QaT Qaz
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d hd
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  have hqp := Qbt Q hQ hq
  have hr : q.primeFactors.card ≤ ⌊100 * Real.log L⌋₊ ↔
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (hD d hd).ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne'
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hd0 hq0]
    ring
  simp only [hr, Qay, hD d hd, hqp, true_and, Qa0,
    Qar, hlog]
  split_ifs <;> simp_all
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa6 (D R : Finset ℕ) (L η : ℝ) (j : ℤ) : Finset (ℕ × ℕ) :=
  (D ×ˢ R).filter (fun e => Qay L η j e.1 e.2)
noncomputable def Qa4 (D R : Finset ℕ) (L η : ℝ) (j : ℤ) : ℝ :=
  ∑ e ∈ Qa6 D R L η j, Qar e.2 / (e.1 * e.2 : ℕ)
noncomputable def QaO (D R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ e ∈ Qa6 D R L η j, (Qar e.2 : ℂ) *
    (positivePrefix (QaW l b (e.2 * e.1) h) ⌊T⌋₊ / (T : ℂ))
lemma QdS (D R : Finset ℕ) (L η X : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod l)) :
    ‖QaO D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
      (Qa4 D R L η j : ℂ) *
        (positivePrefix (fun n => Qab liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      Qa4 D R L η j * (2 * η + 1 / X) := by
  have he (e : ℕ × ℕ) (he : e ∈ Qa6 D R L η j) :
      e.1 ∈ D ∧ e.2 ∈ R ∧ Qay L η j e.1 e.2 := by
    simpa only [Qa6, mem_filter, mem_product, and_assoc] using he
  have hb := QdV l b h (Qa6 D R L η j)
    (fun e => e.2 * e.1) (fun e => Qar e.2)
    (fun e _ => QcL e.2)
    (fun e he' => Nat.mul_pos (he e he').2.2.2.1 (he e he').2.2.1)
    (fun e he' => hunit e.1 (he e he').1 e.2 (he e he').2.1)
    X (X * Real.exp ((j : ℝ) * η)) η hX hη
    (fun e he' => by
      simpa only [Nat.mul_comm] using (Qby e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).1)
    (fun e he' => by
      simpa only [Nat.mul_comm] using (Qby e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).2)
  simpa only [QaO, Qa4, Nat.mul_comm] using hb
lemma QeI (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η : ℝ) (hL : 1 ≤ L) :
    (∑ j ∈ Qao L η,
      Qa4 D (Qaz Q ⌊100 * Real.log L⌋₊) L η j) =
      QaT D Q L η := by
  simp only [Qa4, Qa6, sum_filter, sum_product]
  exact QeJ D Q hD hQ L η hL
theorem QdU (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η X : ℝ) (hL : 1 ≤ L) (hX : 0 < X) (hη : 0 ≤ η)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D, ∀ q ∈ Qaz Q ⌊100 * Real.log L⌋₊,
      IsUnit ((q * d : ℕ) : ZMod l)) :
    ‖(∑ j ∈ Qao L η,
        QaO D (Qaz Q ⌊100 * Real.log L⌋₊) L η j l b h
          (X * Real.exp ((j : ℝ) * η))) -
      (QaT D Q L η : ℂ) *
        (positivePrefix (fun n => Qab liouville l b n * liouville (n + h))
          ⌊X⌋₊ / (X : ℂ))‖ ≤
      QaT D Q L η * (2 * η + 1 / X) := by
  let R := Qaz Q ⌊100 * Real.log L⌋₊
  let F := positivePrefix
    (fun n => Qab liouville l b n * liouville (n + h)) ⌊X⌋₊ / (X : ℂ)
  have hm := QeI D Q hD hQ L η hL
  have he : (∑ j ∈ Qao L η,
      QaO D R L η j l b h (X * Real.exp ((j : ℝ) * η))) -
      (QaT D Q L η : ℂ) * F =
      ∑ j ∈ Qao L η,
        (QaO D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
          (Qa4 D R L η j : ℂ) * F) := by
    rw [← hm]
    push_cast
    rw [sum_sub_distrib, sum_mul]
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ j ∈ Qao L η,
        ‖QaO D R L η j l b h (X * Real.exp ((j : ℝ) * η)) -
          (Qa4 D R L η j : ℂ) * F‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Qao L η,
        Qa4 D R L η j * (2 * η + 1 / X) :=
      sum_le_sum (fun j _ => QdS D R L η X hX hη j l b h hunit)
    _ = _ := by rw [← sum_mul, hm]
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qbh (n : ℤ) : ℂ := liouville n.toNat
lemma Qd2 (n : ℕ) : Qbh n = liouville n := by
  simp [Qbh]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcV (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ∈ Qaz (Qah E L) ⌊100 * Real.log L⌋₊) :
    (q : ℝ) ≤ Real.exp (100 * L ^ 2) := by
  have hr := (mem_filter.mp hq).1
  have hsq := QfR (Qah E L)
    (fun _ hp => QaX hp) hr
  have hpool := QfQ (Qah E L)
    (fun _ hp => QaX hp) hr
  have hdeg : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    (show (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) by
      exact_mod_cast (mem_filter.mp hq).2).trans
        (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL)))
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _p ∈ q.primeFactors, Real.exp L :=
      prod_le_prod (fun p _ => Nat.cast_nonneg p)
        (fun p hp => QeR E L (hpool hp))
    _ = Real.exp ((q.primeFactors.card : ℝ) * L) := by
      rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
def Qa7 (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qfn (h l b d q : ℕ) (hh : 0 < h) (hd : 0 < d)
    (hq : 0 < q) (n : ℤ) :
    Qa7 h l b d n (n + (h * q * d : ℕ)) ↔
      Int.ModEq (l : ℤ) n (b * q * d : ℕ) := by
  constructor
  · rintro ⟨q', hf | hr⟩
    · have he : h * q * d = h * q' * d := by
        exact_mod_cast add_left_cancel hf.1
      have hq' : q = q' := Nat.eq_of_mul_eq_mul_left hh
        (Nat.eq_of_mul_eq_mul_right hd he)
      simpa only [← hq'] using hf.2
    · have hpos : (0 : ℤ) < (h * q * d : ℕ) := by positivity
      have hnneg : (0 : ℤ) ≤ (h * q' * d : ℕ) := by positivity
      omega
  · intro he
    exact ⟨q, Or.inl ⟨rfl, he⟩⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbw (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (Qar q * centeredTuple d.primeFactors n : ℝ) *
      Qbh n * Qbh m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbl {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ QaE P, ∑ q ∈ R,
    Qbw R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbQ (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := Qap W L
  let P := Qae E (L ^ (199 / 200 : ℝ)) W J
  let R := Qaz (Qah E L) ⌊100 * Real.log L⌋₊
  Qbl P R eligible h (Qa7 h l b) N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qd0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) :
    Function.Injective (fun x : (i : ι) → P i => ∏ i, (x i).val) := by
  intro x y he
  change (∏ i, (x i).val) = ∏ i, (y i).val at he
  funext i
  apply Subtype.ext
  have hp := hprime i _ (x i).property
  have hd : (x i).val ∣ ∏ j, (y j).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun j => (x j).val) (mem_univ i)
  obtain ⟨j, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (y j).val)).mp hd
  have hv : (x i).val = (y j).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime j _ (y j).property)).mp hdiv
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint i j (Ne.symm hne)) (x i).property
      (hv.symm ▸ (y j).property)
  subst j
  exact hv
noncomputable def primeTupleSlice {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J)) :
    Finset ℕ := univ.image (fun x : (i : I) → P i => ∏ i, (x i).val)
lemma Qfe {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) :
    Function.Injective (fun x : (i : I) → P i => ∏ i, (x i).val) :=
  Qd0 _ (fun i => hprime i)
    (fun i j hne => hdisjoint i j (fun he => hne (Subtype.ext he)))
lemma Qfh {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) {z : ℕ} (hz : z ∈ primeTupleSlice P I) :
    0 < z := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  exact prod_pos (fun i _ => (hprime i _ (x i).property).pos)
lemma Qfg {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) (H : ℝ)
    (hlarge : ∀ i, ∀ p ∈ P i, H ≤ (p : ℝ)) (hne : I.Nonempty)
    {z : ℕ} (hz : z ∈ primeTupleSlice P I) : H ≤ (z : ℝ) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  obtain ⟨i, hi⟩ := hne
  have hp : (x ⟨i, hi⟩).val ≤ ∏ j, (x j).val :=
    Nat.le_of_dvd (prod_pos (fun j _ => (hprime j _ (x j).property).pos))
      (dvd_prod_of_mem (fun j : I => (x j).val) (mem_univ (⟨i, hi⟩ : I)))
  exact (hlarge i _ (x ⟨i, hi⟩).property).trans (by exact_mod_cast hp)
lemma Qfi {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i j, j ≠ i → Disjoint (P i) (P j)) (F : ℕ → ℕ → ℂ) :
    (∑ x : (j : Fin J) → P j,
      F (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val)) =
      ∑ y : (j : {j // j ∉ I}) → P j, ∑ z ∈ primeTupleSlice P I,
        F (∏ j, (y j).val) z := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin J => j ∈ I) (fun j => P j)
  calc
    _ = ∑ xy : ((i : I) → P i) × ((j : {j // j ∉ I}) → P j),
        F (∏ j, (xy.2 j).val) (∏ i, (xy.1 i).val) := by
      simpa only [e, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk] using
        (e.sum_comp (fun xy => F (∏ j, (xy.2 j).val) (∏ i, (xy.1 i).val)))
    _ = ∑ y : (j : {j // j ∉ I}) → P j, ∑ x : (i : I) → P i,
        F (∏ j, (y j).val) (∏ i, (x i).val) := by
      rw [Fintype.sum_prod_type, sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [primeTupleSlice, sum_image]
      exact fun x _ y _ he => Qfe P I hprime hdisjoint he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdZ {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (I : Finset (Fin J)) (n : ℕ) :
    (∏ i ∈ I, Qaf (p i) n) =
      Qaf (∏ i ∈ I, p i) n := by
  have hi : ∀ i ∈ I, ∀ j ∈ I, p i = p j → i = j := fun _ _ _ _ he => hinj he
  have hp : ∀ r ∈ I.image p, r.Prime := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact hprime i
  calc
    _ = ∏ r ∈ I.image p, Qaf r n := (prod_image hi).symm
    _ = Qaf (∏ r ∈ I.image p, r) n :=
      Qev _ hp n
    _ = _ := by rw [prod_image hi]
lemma QgH {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p) (n : ℕ) :
    (∏ j, (Qaf (p j) n - 1 / (p j : ℂ))) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
          Qaf (∏ j : {j // j ∉ I}, p j) n := by
  rw [prod_sub]
  apply sum_congr rfl
  intro I _
  rw [QdZ p hprime hinj (univ \ I) n]
  have hI : (∏ i ∈ I, p i) = ∏ i : I, p i := prod_subtype I (by simp) p
  have hc : (∏ j ∈ univ \ I, p j) = ∏ j : {j // j ∉ I}, p j :=
    prod_subtype (univ \ I) (by simp) p
  rw [hc, prod_div_distrib]
  simp only [prod_const_one, ← Nat.cast_prod, hI]
  ring
lemma Qc3 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (x : (j : Fin J) → P j) (n : ℕ) :
    (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) =
      ∏ j, (Qaf (x j).val n - 1 / ((x j).val : ℂ)) := by
  have he : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) x (n : ℤ) =
      centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) := by
    simpa only [familyTuple] using Qdz
      (fun j (p : P j) => p.val) (fun j p => hprime j _ p.property) x
      (Qcw x hdisjoint) (n : ℤ)
  rw [← he]
  simp only [familyCenter, zero_add, Complex.ofReal_prod, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_natCast, Qaf, one_div,
    Int.natCast_dvd_natCast]
  apply prod_congr rfl
  intro j _
  split_ifs <;> simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qci (c : ℂ) (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun n => c * F n) X = c * positivePrefix F X := by
  simp only [positivePrefix, mul_sum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qai {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      ((∏ i : I, (x i).val : ℕ) : ℂ)⁻¹ *
        (Qaf (q * ∏ j : {j // j ∉ I}, (x j).val) n *
          (Qab liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
            liouville (n + h * (q * ∏ j, (x j).val))))
    else 0
lemma QgO {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    Qai P I q eligible l b h n =
      ∑ y : (j : {j // j ∉ I}) → P j,
        Qbs l b (q * ∏ j, (y j).val)
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h n := by
  let F : ℕ → ℕ → ℂ := fun t z =>
    if eligible (t * z) q then (z : ℂ)⁻¹ *
      (Qaf (q * t) n *
        (Qab liouville l (b * ((q * t * z : ℕ) : ZMod l)) n *
          liouville (n + h * (q * t * z)))) else 0
  have hs := Qfi P I hprime hdisjoint F
  have hleft : Qai P I q eligible l b h n =
      ∑ x : (j : Fin J) → P j,
        F (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val) := by
    apply sum_congr rfl
    intro x _
    have he : (∏ j : {j // j ∉ I}, (x j).val) * (∏ i : I, (x i).val) =
        ∏ j, (x j).val := by
      have hI := prod_coe_sort I (fun j : Fin J => (x j).val)
      have hIc := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
      rw [hI, hIc, ← prod_union sdiff_disjoint, sdiff_union_of_subset (subset_univ I)]
    dsimp only [F]
    simp only [mul_assoc, he]
  rw [hleft, hs]
  apply sum_congr rfl
  intro y _
  rw [Qbs, mul_sum, sum_filter]
  apply sum_congr rfl
  intro z _
  dsimp only [F]
  split_ifs
  · simp only [mul_assoc]
    ring
  · simp
lemma QgN {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (hq : 0 < q) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ)
    (hunit : ∀ y : (j : {j // j ∉ I}) → P j,
      IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l)) :
    positivePrefix (Qai P I q eligible l b h) X =
      ∑ y : (j : {j // j ∉ I}) → P j,
        positivePrefix (Qbk l b
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
          (X / (q * ∏ j, (y j).val)) := by
  simp only [positivePrefix, QgO P hprime hdisjoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact QeX l b _ _ h X
    (Nat.mul_pos hq (prod_pos fun j _ => (hprime j _ (y j).property).pos)) (hunit y)
lemma QgM {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l]
    (b : ZMod l) (h n : ℕ) :
    Qai P ∅ q eligible l b h n =
      ∑ x : (j : Fin J) → P j,
        if eligible (∏ j, (x j).val) q then
          Qaf (q * ∏ j, (x j).val) n *
            (Qab liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
              liouville (n + h * (q * ∏ j, (x j).val)))
        else 0 := by
  unfold Qai
  apply sum_congr rfl
  intro x _
  have he : (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, (x j).val) =
      ∏ j, (x j).val := (prod_subtype univ (by simp) (fun j => (x j).val)).symm
  simp only [Fintype.prod_empty, Nat.cast_one, inv_one, one_mul, he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgP {J : ℕ} (p : Fin J → ℕ)
    (hprime : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (q n : ℕ) (hcop : ∀ j, q.Coprime (p j)) (F : ℂ) :
    Qaf q n *
        (∏ j, (Qaf (p j) n - 1 / (p j : ℂ))) * F =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        ((-1 : ℂ) ^ I.card / ((∏ i : I, p i : ℕ) : ℂ)) *
          Qaf (q * ∏ j : {j // j ∉ I}, p j) n * F := by
  rw [QgH p hprime hinj n, mul_sum, sum_mul]
  apply sum_congr rfl
  intro I _
  have hc : q.Coprime (∏ j : {j // j ∉ I}, p j) :=
    Nat.coprime_prod_right_iff.mpr (fun j _ => hcop j)
  rw [← Qeu q _ n hc]
  ring
noncomputable def QaD {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l]
    (b : ZMod l) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      Qaf q n *
        (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) *
        (Qab liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
          liouville (n + h * (q * ∏ j, (x j).val)))
    else 0
lemma QgI {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    QaD P q eligible l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        (-1 : ℂ) ^ I.card * Qai P I q eligible l b h n := by
  simp only [QaD, Qai, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : eligible (∏ j, (x j).val) q
  · simp only [he, ite_true]
    rw [Qc3 P hprime hdisjoint]
    have hx := QgP (fun j => (x j).val)
      (fun j => hprime j _ (x j).property) (Qcw x hdisjoint)
      q n (fun j => hcop j _ (x j).property)
      (Qab liouville l (b * ((q * ∏ j, (x j).val : ℕ) : ZMod l)) n *
        liouville (n + h * (q * ∏ j, (x j).val)))
    apply hx.trans
    apply sum_congr rfl
    intro I _
    ring
  · simp only [he, ite_false, mul_zero, sum_const_zero]
lemma QgJ {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h n : ℕ) :
    QaD P q eligible l b h n - Qai P ∅ q eligible l b h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card * Qai P I q eligible l b h n := by
  rw [QgI P hprime hdisjoint q hcop eligible l b h n]
  let F : Finset (Fin J) → ℂ := fun I =>
    (-1 : ℂ) ^ I.card * Qai P I q eligible l b h n
  have he : (univ : Finset (Fin J)).powerset.filter Finset.Nonempty =
      (univ : Finset (Fin J)).powerset.erase ∅ := by
    ext I
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [he]
  change (∑ I ∈ (univ : Finset (Fin J)).powerset, F I) - _ =
    ∑ I ∈ (univ : Finset (Fin J)).powerset.erase ∅, F I
  rw [← sum_erase_add _ F (empty_mem_powerset _)]
  simp only [F, card_empty, pow_zero, one_mul, add_sub_cancel_right]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgQ (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h l b d q n : ℕ) [NeZero l] (hh : 0 < h) (hd : 0 < d) (hq : 0 < q)
    (hqR : q ∈ R) :
    Qbw R eligible h (Qa7 h l b) d q n
      ((n : ℤ) + (h * q * d : ℕ)) =
      if eligible d q then
        (Qar q : ℂ) * Qaf q n *
          (centeredTuple d.primeFactors (n : ℤ) : ℂ) *
          (Qab liouville l ((b : ZMod l) * ((q * d : ℕ) : ZMod l)) n *
            liouville (n + h * (q * d)))
      else 0 := by
  have hg : Qa7 h l b d (n : ℤ) ((n : ℤ) + (h * q * d : ℕ)) ↔
      (n : ZMod l) = (b : ZMod l) * ((q * d : ℕ) : ZMod l) := by
    rw [Qfn h l b d q hh hd hq]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]
  have hm : (n : ℤ) + (h * q * d : ℕ) = ((n + h * (q * d) : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [Qbw, hqR, and_true, hm, Qd2,
    Int.natCast_dvd_natCast, Complex.ofReal_mul]
  unfold Qaf Qab
  split_ifs <;> simp_all
  ring
lemma QgR {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (hR : ∀ q ∈ R, 0 < q) (eligible : ℕ → ℕ → Prop)
    (h l b N : ℕ) [NeZero l] (hh : 0 < h) :
    Qbl P R eligible h (Qa7 h l b) N =
      positivePrefix (fun n => ∑ q ∈ R, (Qar q : ℂ) *
        QaD P q eligible l (b : ZMod l) h n) N / (N : ℂ) := by
  unfold Qbl
  congr 2
  funext n
  rw [QaE, sum_image]
  · rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simp only [QaD, mul_sum]
    apply sum_congr rfl
    intro x _
    have hd : 0 < ∏ j, (x j).val := prod_pos (fun j _ => (hprime j _ (x j).property).pos)
    rw [QgQ R eligible h l b _ q n hh hd (hR q hq) hq]
    by_cases he : eligible (∏ j, (x j).val) q
    · simp only [he, ite_true]
      ring
    · simp only [he, ite_false, mul_zero]
  · intro x _ y _ hxy
    exact Qco hprime hdisjoint hxy
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qfj {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) {z p : ℕ}
    (hz : z ∈ primeTupleSlice P I) (hp : p.Prime) (hd : p ∣ z) :
    ∃ i ∈ I, p ∈ P i := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i : I => (x i).val)).mp hd
  have he : p = (x i).val := (Nat.prime_dvd_prime_iff_eq hp
    (hprime i _ (x i).property)).mp hi
  exact ⟨i, i.property, he.symm ▸ (x i).property⟩
lemma Qfd {J : ℕ} (P : Fin J → Finset ℕ) (I : Finset (Fin J))
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime) (y : ℝ) (hy : 0 ≤ y)
    (hlarge : ∀ i, ∀ p ∈ P i, y < (p : ℝ)) {z : ℕ}
    (hz : z ∈ primeTupleSlice P I) : avoidsPrimeSet (sievePrimesUpTo y) z := by
  intro p hp hd
  obtain ⟨i, _, hi⟩ := Qfj P I hprime hz
    (QbH y p hp) hd
  exact (not_lt_of_ge (QcB y hy p hp)) (hlarge i p hi)
lemma Qff {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hne : ∀ i, (P i).Nonempty) (B : ℝ)
    (hB : ∀ d ∈ QaE P, (d : ℝ) ≤ B)
    {z : ℕ} (hz : z ∈ primeTupleSlice P I) : (z : ℝ) ≤ B := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  let x' : (j : Fin J) → P j := fun j =>
    if hj : j ∈ I then x ⟨j, hj⟩ else ⟨(hne j).choose, (hne j).choose_spec⟩
  have he : (∏ i : I, (x i).val) = ∏ i : I, (x' i).val := by
    apply prod_congr rfl
    intro i _
    simp only [x', dif_pos i.property]
  have hd : (∏ i : I, (x i).val) ∣ ∏ j, (x' j).val := by
    rw [he, prod_coe_sort I (fun j : Fin J => (x' j).val)]
    exact prod_dvd_prod_of_subset I univ (fun j => (x' j).val) (subset_univ I)
  have hpos : 0 < ∏ j, (x' j).val := prod_pos fun j _ => (hprime j _ (x' j).property).pos
  have hle : (∏ i : I, (x i).val) ≤ ∏ j, (x' j).val := Nat.le_of_dvd hpos hd
  exact (show ((∏ i : I, (x i).val : ℕ) : ℝ) ≤ (∏ j, (x' j).val : ℕ) by
    exact_mod_cast hle).trans (hB _ (mem_image.mpr ⟨x', mem_univ _, rfl⟩))
lemma QfT {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hne : ∀ i, (P i).Nonempty) (B : ℝ)
    (hB : ∀ d ∈ QaE P, (d : ℝ) ≤ B)
    (y : (j : {j // j ∉ I}) → P j) : (∏ j, (y j).val : ℕ) ≤ B := by
  let x : (j : Fin J) → P j := fun j =>
    if hj : j ∉ I then y ⟨j, hj⟩ else ⟨(hne j).choose, (hne j).choose_spec⟩
  have he : (∏ j, (y j).val) = ∏ j : {j // j ∉ I}, (x j).val := by
    apply prod_congr rfl
    intro j _
    simp only [x, dif_pos j.property]
  have hs := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
  have hd : (∏ j, (y j).val) ∣ ∏ j, (x j).val := by
    rw [he, hs]
    exact prod_dvd_prod_of_subset (univ \ I) univ (fun j => (x j).val) (subset_univ _)
  have hpos : 0 < ∏ j, (x j).val := prod_pos fun j _ => (hprime j _ (x j).property).pos
  have hle := Nat.le_of_dvd hpos hd
  exact (show ((∏ j, (y j).val : ℕ) : ℝ) ≤ (∏ j, (x j).val : ℕ) by
    exact_mod_cast hle).trans (hB _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbD {α : Type*} (S : Finset α) (F : α → ℕ → ℂ) (X : ℕ) :
    positivePrefix (fun n => ∑ a ∈ S, F a n) X =
      ∑ a ∈ S, positivePrefix (F a) X := by
  unfold positivePrefix
  exact sum_comm
lemma QgK {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ) :
    (positivePrefix (QaD P q eligible l b h) X -
      positivePrefix (Qai P ∅ q eligible l b h) X) / (X : ℂ) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card *
          (positivePrefix (Qai P I q eligible l b h) X / (X : ℂ)) := by
  have hp : positivePrefix (fun n => QaD P q eligible l b h n -
      Qai P ∅ q eligible l b h n) X =
      positivePrefix (QaD P q eligible l b h) X -
        positivePrefix (Qai P ∅ q eligible l b h) X := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [← hp]
  simp_rw [QgJ P hprime hdisjoint q hcop eligible l b h]
  rw [QbD, sum_div]
  apply sum_congr rfl
  intro I _
  rw [Qci]
  ring
lemma Qdc {J : ℕ} (V : Fin J → ℝ) (hV : ∀ j, 1 ≤ V j)
    (I : Finset (Fin J)) : (∏ j : {j // j ∉ I}, V j) ≤ ∏ j, V j := by
  rw [← prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) V]
  exact prod_le_prod_of_subset_of_one_le (subset_univ _)
    (fun j _ => zero_le_one.trans (hV j)) (fun j _ _ => hV j)
lemma Qe0 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (hmass : ∀ j, 1 ≤ Qaa (P j))
    (Q : Finset ℕ) (weight : ℕ → ℝ) (hweight : ∀ q ∈ Q, 0 ≤ weight q)
    (hcop : ∀ q ∈ Q, ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (l : ℕ) [NeZero l] (b : ZMod l) (h X : ℕ)
    (E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ q ∈ Q, ∀ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
      ‖positivePrefix (Qai P I q eligible l b h) X / (X : ℂ)‖ ≤
        E * ((1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, Qaa (P j))) :
    ‖∑ q ∈ Q, (weight q : ℂ) *
      ((positivePrefix (QaD P q eligible l b h) X -
        positivePrefix (Qai P ∅ q eligible l b h) X) / (X : ℂ))‖ ≤
      E * (2 : ℝ) ^ J * (∑ q ∈ Q, weight q / (q : ℝ)) *
        ∏ j, Qaa (P j) := by
  let V := ∏ j, Qaa (P j)
  have hV : 0 ≤ V := prod_nonneg fun j _ => zero_le_one.trans (hmass j)
  have hc : (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
      (2 : ℝ) ^ J := by
    have hn := card_le_card (filter_subset (s := (univ : Finset (Fin J)).powerset)
      (p := Finset.Nonempty))
    simpa only [card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (show (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
        ((univ : Finset (Fin J)).powerset.card : ℝ) by exact_mod_cast hn)
  calc
    _ ≤ ∑ q ∈ Q, ‖(weight q : ℂ) *
        ((positivePrefix (QaD P q eligible l b h) X -
          positivePrefix (Qai P ∅ q eligible l b h) X) / (X : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, weight q * ((2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V)) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight q hq),
        QgK P hprime hdisjoint q (hcop q hq)]
      apply mul_le_mul_of_nonneg_left _ (hweight q hq)
      calc
        _ ≤ ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            ‖(-1 : ℂ) ^ I.card *
              (positivePrefix (Qai P I q eligible l b h) X / (X : ℂ))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            E * (1 / (q : ℝ)) * V := by
          apply sum_le_sum
          intro I hI
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          apply (hbound q hq I hI).trans
          have hv := Qdc (fun j => Qaa (P j)) hmass I
          dsimp only [V]
          calc
            _ = (E * (1 / (q : ℝ))) * ∏ j : {j // j ∉ I}, Qaa (P j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ (2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro q _
      dsimp only [V]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qe2 (p : Prop) (f : ℕ → ℂ) (N : ℕ) :
    positivePrefix (fun n => if p then f n else 0) N =
      if p then positivePrefix f N else 0 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false, positivePrefix, sum_const_zero]
lemma QdT {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) :
    QaO (QaE P) R L η j l b h T =
      ∑ q ∈ R, (Qar q : ℂ) *
        (positivePrefix (Qai P ∅ q (Qay L η j) l b h) ⌊T⌋₊ /
          (T : ℂ)) := by
  simp only [QaO, Qa6, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [QaE, sum_image]
  · have hf : Qai P ∅ q (Qay L η j) l b h =
        fun n => ∑ x : (i : Fin J) → P i,
          if Qay L η j (∏ i, (x i).val) q then
            QaW l b (q * ∏ i, (x i).val) h n else 0 := by
      funext n
      exact QgM P q (Qay L η j) l b h n
    rw [hf, QbD, sum_div, mul_sum]
    simp_rw [Qe2]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all only [zero_div, mul_zero]
  · intro x _ y _ hxy
    exact Qco hprime hdisjoint hxy
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qd1 {α : Type*} [Fintype α]
    (u : α → ℕ) (F : α → ℕ → ℂ) (X : ℕ) (E : ℝ)
    (hX : 0 < X) (hE : 0 ≤ E) (hu : ∀ a, 0 < u a)
    (hF : ∀ a, ‖positivePrefix (F a) (X / u a) / ((X / u a : ℕ) : ℂ)‖ ≤ E) :
    ‖(∑ a, positivePrefix (F a) (X / u a)) / (X : ℂ)‖ ≤
      E * ∑ a, 1 / (u a : ℝ) := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  rw [sum_div]
  calc
    _ ≤ ∑ a, ‖positivePrefix (F a) (X / u a) / (X : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a, E * (1 / (u a : ℝ)) := by
      apply sum_le_sum
      intro a _
      have hup : (0 : ℝ) < u a := by exact_mod_cast hu a
      have hb := Qe5 (F a) (X / u a) E (hF a)
      have hratio : ((X / u a : ℕ) : ℝ) ≤ (X : ℝ) / u a := Nat.cast_div_le
      have hp := hb.trans (mul_le_mul_of_nonneg_right hratio hE)
      rw [norm_div, Complex.norm_natCast]
      calc
        _ ≤ (((X : ℝ) / u a) * E) / X := div_le_div_of_nonneg_right hp hXp.le
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]
lemma QfU {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) :
    (∑ y : (j : {j // j ∉ I}) → P j,
      1 / ((q : ℝ) * ∏ j, ((y j).val : ℝ))) =
      (1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, Qaa (P j) := by
  calc
    _ = (1 / (q : ℝ)) *
        ∑ y : (j : {j // j ∉ I}) → P j, ∏ j, ((y j).val : ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [one_div, mul_inv_rev, prod_inv_distrib]
      ring
    _ = _ := by
      congr 1
      exact (Fintype.prod_sum (fun j : {j // j ∉ I} =>
        fun p : P j => (p.val : ℝ)⁻¹)).symm
theorem Qfv (hM : QaG)
    (hMRT : QaF) (h : ℕ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q X l : ℕ) [NeZero l],
      0 < q → 0 < X →
      ∀ (eligible : ℕ → ℕ → Prop) (b : ZMod l) (M : ℝ) (τ : ℝ),
      0 < τ → τ < 2 →
      (∀ y : (j : {j // j ∉ I}) → P j,
        IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l)) →
      (∀ y : (j : {j // j ∉ I}) → P j,
        Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤
          ((X / (q * ∏ j, (y j).val) : ℕ) : ℝ)) →
      (∀ y : (j : {j // j ∉ I}) → P j, ∀ z ∈ primeTupleSlice P I,
        eligible ((∏ j, (y j).val) * z) q →
          M / (q * ∏ j, ((y j).val : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ τ * (M / (q * ∏ j, ((y j).val : ℝ))) ∧
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) →
      ‖positivePrefix (Qai P I q eligible l b h) X / (X : ℂ)‖ ≤
        ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, Qaa (P j)) := by
  obtain ⟨C, hC, hb⟩ := Qfw hM hMRT h hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro J P hp hd I q X l _ hq hX eligible b M τ hτ hτtwo hunit hY hZ
  rw [QgN P hp hd I q hq eligible l b h X hunit]
  have hu (y : (j : {j // j ∉ I}) → P j) : 0 < q * ∏ j, (y j).val :=
    Nat.mul_pos hq (prod_pos fun j _ => (hp j _ (y j).property).pos)
  have he := Qd1
    (fun y : (j : {j // j ∉ I}) → P j => q * ∏ j, (y j).val)
    (fun y => Qbk l b
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
    X ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) hX (by positivity) hu
    (fun y => hb _ l (hY y) b (M / (q * ∏ j, ((y j).val : ℝ))) τ hτ hτtwo _
      (fun z hz => hZ y z (mem_filter.mp hz).1 (mem_filter.mp hz).2))
  simpa only [Nat.cast_mul, Nat.cast_prod, QfU] using he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qcv (S : Finset ℕ) (l : ℕ)
    (hcop : ∀ p ∈ S, p.Coprime l) {q : ℕ} (hq : q ∈ QaC S) :
    q.Coprime l := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  exact Nat.coprime_prod_left_iff.mpr (fun p hp => hcop p ((mem_powerset.mp hU) hp))
lemma QbS (E : Finset ℕ) (A W : ℝ) (J l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (j : Fin J) {p : ℕ} (hp : p ∈ Qae E A W J j) : p.Coprime l := by
  have hs := QaV hp
  exact hs.1.coprime_iff_not_dvd.mpr (fun hd => hs.2.2.1 (hE p hs.1 hd))
lemma Qch (E : Finset ℕ) (L : ℝ) (l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    {q : ℕ} (hq : q ∈ QaC (Qah E L)) : q.Coprime l := by
  apply Qcv _ l _ hq
  intro p hp
  exact (QaX hp).coprime_iff_not_dvd.mpr
    (fun hd => (mem_sdiff.mp hp).2 (hE p (QaX hp) hd))
lemma QeQ (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    {q : ℕ} (hq : q ∈ QaC (Qah E L))
    (j : Fin J) {p : ℕ} (hp : p ∈ Qae E A W J j) : q.Coprime p := by
  apply Qcv _ p _ hq
  intro r hr
  apply (Nat.coprime_primes (QaX hr)
    (Qbe E A W J j p hp)).mpr
  intro he
  subst r
  exact (disjoint_left.mp (QcW E A W L J))
    (QbR E A W J j hp) hr
lemma Qe1 (E : Finset ℕ) (A W L : ℝ) (J l : ℕ)
    (hE : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (I : Finset (Fin J)) {q : ℕ} (hq : q ∈ QaC (Qah E L))
    (y : (j : {j // j ∉ I}) → Qae E A W J j) :
    IsUnit ((q * ∏ j, (y j).val : ℕ) : ZMod l) := by
  apply (ZMod.isUnit_iff_coprime _ l).mpr
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Qch E L l hE hq,
      Nat.coprime_prod_left_iff.mpr (fun j _ =>
        QbS E A W J l hE j (y j).property)⟩
theorem Qaj.QbY (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qap W L
      let P := Qae E (L ^ (199 / 200 : ℝ)) W J
      (∀ j, (P j).Nonempty) ∧
      (∀ I : Finset (Fin J), I.Nonempty → ∀ z ∈ primeTupleSlice P I,
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ Real.exp (2 * L) ∧
          avoidsPrimeSet (sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ)))) z) := by
  filter_upwards [hP.QbX E W hW,
    eventually_ge_atTop (2 : ℝ)] with L hs hL
  dsimp only
  let J := Qap W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qae E A W J
  have hLp : 0 < L := by linarith
  have hA : 0 < A := Real.rpow_pos_of_pos hLp _
  have hendpoint := QbE W L (by linarith) (by linarith)
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := Qbe E A W J
  have hlarge (j : Fin J) (p : ℕ) (hp : p ∈ P j) : Real.exp A < (p : ℝ) :=
    (QcZ hA.le (by linarith) j.isLt hendpoint hp).1
  have hne (j : Fin J) : (P j).Nonempty := by
    by_contra hn
    have he : P j = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hm : W ≤ Qaa (P j) := by
      simpa only [Qbd, P, A, Qae] using (hs.2.2 j.val).2.1
    rw [he] at hm
    norm_num [Qaa] at hm
    linarith
  refine ⟨hne, ?_⟩
  intro I hI z hz
  have hy : Real.exp (L ^ (99 / 100 : ℝ)) < Real.exp A := by
    apply Real.exp_lt_exp.mpr
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  refine ⟨Qfg P I hp (Real.exp A) (fun j p hp => (hlarge j p hp).le) hI hz,
    Qff P I hp hne _ (fun d hd => ?_) hz,
    Qfd P I hp _ (Real.exp_pos _).le
      (fun j p hp => hy.trans (hlarge j p hp)) hz⟩
  exact (show (d : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by
    exact_mod_cast QbT E A W L J hA hW hendpoint hd).trans
      (Nat.floor_le (Real.exp_pos _).le)
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qdy (L T : ℝ) (u : ℕ) (hL : 1000 ≤ L)
    (hu : 0 < u) (hT : Real.exp (L ^ (1000 : ℝ)) ≤ T)
    (hupper : (u : ℝ) ≤ Real.exp (100 * L ^ 2 + 2 * L)) :
    Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ ((⌊T⌋₊ / u : ℕ) : ℝ) := by
  have hLp : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hp : L ^ (4 : ℕ) ≤ L ^ (1000 : ℝ) := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hLone (show (4 : ℝ) ≤ 1000 by norm_num)
  have hsq : (1000 : ℝ) ≤ L ^ 2 := by nlinarith
  have hfour : 1000 * L ^ 2 ≤ L ^ (4 : ℕ) := by
    calc
      _ ≤ (L ^ 2) * (L ^ 2) := mul_le_mul_of_nonneg_right hsq (sq_nonneg L)
      _ = _ := by ring
  have hgap : 3 ≤ (1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L) := by
    nlinarith
  have he : 4 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L)) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L))]
  let E := Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hup : (0 : ℝ) < u := by exact_mod_cast hu
  have huone : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hEu : 1 ≤ E * u := one_le_mul_of_one_le_of_one_le hE huone
  have hsmall : 4 * (E * u) ≤ T := by
    apply le_trans _ hT
    calc
      _ ≤ 4 * (E * Real.exp (100 * L ^ 2 + 2 * L)) := by gcongr
      _ = 4 * Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) + (100 * L ^ 2 + 2 * L)) := by
        congr 1
        exact (Real.exp_add _ _).symm
      _ ≤ Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) - (100 * L ^ 2 + 2 * L)) *
          Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ) + (100 * L ^ 2 + 2 * L)) := by
        exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hfloor : 2 * (E * u) ≤ (⌊T⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one T
    nlinarith
  have hdiv : (⌊T⌋₊ : ℝ) < (u : ℝ) * (((⌊T⌋₊ / u : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ ⌊T⌋₊ hu
  have hratio : 2 * E < ((⌊T⌋₊ / u : ℕ) : ℝ) + 1 := by
    apply (mul_lt_mul_iff_right₀ hup).mp
    nlinarith
  change E ≤ _
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QeZ (q t z : ℕ) (hq : 0 < q) (ht : 0 < t) (hz : 0 < z)
    (η : ℝ) (j : ℤ) (hbin : Qa0 η (Real.log (t * z : ℕ)) j q) :
    Real.exp ((j : ℝ) * η) / (q * t : ℕ) ≤ (z : ℝ) ∧
      (z : ℝ) ≤ Real.exp η * (Real.exp ((j : ℝ) * η) / (q * t : ℕ)) := by
  have hd := Nat.mul_pos ht hz
  have hc := Qby (t * z) q hd hq η 1 (by norm_num) j hbin
  have hu : (0 : ℝ) < (q * t : ℕ) := by exact_mod_cast Nat.mul_pos hq ht
  have hv : (0 : ℝ) < (t * z * q : ℕ) := by exact_mod_cast Nat.mul_pos hd hq
  simp only [one_mul] at hc
  constructor
  · apply (div_le_iff₀ hu).mpr
    have hh := (div_le_iff₀ hv).mp hc.2
    push_cast at hh ⊢
    nlinarith
  · have hh := (le_div_iff₀ hv).mp hc.1
    have he : Real.exp η * Real.exp (-η) = 1 := by
      rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos η).le
    have heq : Real.exp η * (Real.exp (-η) * (t * z * q : ℕ)) = (t * z * q : ℕ) := by
      rw [← mul_assoc, he, one_mul]
    rw [heq] at hm
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hu).mpr
    push_cast at hm ⊢
    nlinarith
theorem Qaj.Qdt (hP : Qaj)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qap W L
      let P := Qae E (L ^ (199 / 200 : ℝ)) W J
      ∀ (I : Finset (Fin J)) (q : ℕ),
      q ∈ Qaz (Qah E L) ⌊100 * Real.log L⌋₊ →
      ∀ (y : (j : {j // j ∉ I}) → P j) (T : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ T →
        Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤
          ((⌊T⌋₊ / (q * ∏ j, (y j).val) : ℕ) : ℝ) := by
  filter_upwards [hP.QbY E W hW,
    eventually_ge_atTop (1000 : ℝ)] with L hs hL
  dsimp only
  let J := Qap W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qae E A W J
  have hp := Qbe E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hend := QbE W L (by linarith) (by linarith)
  intro I q hq y T hT
  have hqp : 0 < q := Qbt _ (fun _ hp => QaX hp)
    (mem_filter.mp hq).1
  have htp : 0 < ∏ j, (y j).val := prod_pos fun j _ => (hp j _ (y j).property).pos
  have ht : ((∏ j, (y j).val : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
    apply QfT P I hp hs.1 _ _ y
    intro d hd
    exact (show (d : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by
      exact_mod_cast QbT E A W L J hA hW hend hd).trans
        (Nat.floor_le (Real.exp_pos _).le)
  have hqbound := QcV E L (by linarith) q hq
  apply Qdy L T _ hL (Nat.mul_pos hqp htp) hT
  calc
    _ = (q : ℝ) * ((∏ j, (y j).val : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.exp (100 * L ^ 2) * Real.exp (2 * L) :=
      mul_le_mul hqbound ht (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def tupleNonrawBin {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ q ∈ R, (weight q : ℂ) *
    ((positivePrefix (QaD P q eligible l b h) ⌊T⌋₊ -
      positivePrefix (Qai P ∅ q eligible l b h) ⌊T⌋₊) / (T : ℂ))
lemma QgL {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    ‖tupleNonrawBin P R weight eligible l b h T‖ ≤
      ‖∑ q ∈ R, (weight q : ℂ) *
        ((positivePrefix (QaD P q eligible l b h) ⌊T⌋₊ -
          positivePrefix (Qai P ∅ q eligible l b h) ⌊T⌋₊) / (⌊T⌋₊ : ℂ))‖ := by
  let F : ℕ → ℂ := fun q => (weight q : ℂ) *
    (positivePrefix (QaD P q eligible l b h) ⌊T⌋₊ -
      positivePrefix (Qai P ∅ q eligible l b h) ⌊T⌋₊)
  have hN : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
  have he (c : ℂ) : (∑ q ∈ R, (weight q : ℂ) *
      ((positivePrefix (QaD P q eligible l b h) ⌊T⌋₊ -
        positivePrefix (Qai P ∅ q eligible l b h) ⌊T⌋₊) / c)) =
        (∑ q ∈ R, F q) / c := by simp only [F, mul_div_assoc, sum_div]
  rw [tupleNonrawBin, he, he, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T), Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hN (Nat.floor_le (by linarith))
theorem Qft (hP : Qaj)
    (hM : QaG) (hMRT : QaF)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := Qap W L
      let P := Qae E (L ^ (199 / 200 : ℝ)) W J
      let Q := Qah E L
      let R := Qaz Q ⌊100 * Real.log L⌋₊
      ∀ (T : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ T →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (j : ℤ) (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → Qa0 η (Real.log d) j q) →
      ∀ b : ZMod l,
      ‖tupleNonrawBin P R Qar eligible l b h T‖ ≤
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * QaQ Q *
          ∏ i, Qaa (P i) := by
  obtain ⟨C, hC, hquant⟩ := Qfv hM hMRT h hh
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  refine ⟨(l : ℝ) * C, mul_pos hl hC, ?_⟩
  filter_upwards [hquant, hP.QbY E W hW,
    hP.Qdt E W hW,
    hP.Qdo E W hW, eventually_ge_atTop (1000 : ℝ)]
      with L hquant hs hw hm hL
  dsimp only
  let J := Qap W L
  let P := Qae E (L ^ (199 / 200 : ℝ)) W J
  let Q := Qah E L
  let R := Qaz Q ⌊100 * Real.log L⌋₊
  have hLp : 0 < L := by linarith
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := Qbe _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
    Qbz _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ i, 1 ≤ Qaa (P i) := fun i => (hm.2.1 i).1
  intro T hT η hη hηlog j eligible helig b
  have hTone : 1 ≤ T := (Real.one_le_exp (by positivity)).trans hT
  have hN : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr hTone
  have hqprime (q : ℕ) (hq : q ∈ R) : q ∈ QaC Q := (mem_filter.mp hq).1
  have hqb (q : ℕ) (hq : q ∈ R) : 0 < q :=
    Qbt Q (fun _ hp => QaX hp) (hqprime q hq)
  have hbound (q : ℕ) (hq : q ∈ R)
      (I : Finset (Fin J)) (hI : I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty) :
      ‖positivePrefix (Qai P I q eligible l b h) ⌊T⌋₊ / (⌊T⌋₊ : ℂ)‖ ≤
        ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, Qaa (P i)) := by
    apply hquant J P hp hd I q ⌊T⌋₊ l (hqb q hq) hN eligible b
      (Real.exp ((j : ℝ) * η)) (Real.exp η) (Real.exp_pos _)
      (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hηlog)
      (fun y => Qe1 E _ W L J l hEl I (hqprime q hq) y)
      (fun y => hw I q hq y T hT)
    intro y z hz he
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzp := Qfh P I hp hz
    have hwin := QeZ q _ z (hqb q hq) htp hzp η j (helig _ _ he)
    have hr := hs.2 I (mem_filter.mp hI).2 z hz
    exact ⟨by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.1,
      by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.2, hr.1, hr.2.1, hr.2.2⟩
  have hb := Qe0 P hp hd hmass R Qar
    (fun _ _ => by unfold Qar; positivity)
    (fun q hq i p hp => QeQ E _ W L J (hqprime q hq) i hp)
    eligible l b h ⌊T⌋₊ ((l : ℝ) * C * L ^ (-21 / 20 : ℝ)) (by positivity) hbound
  have hS : (∑ q ∈ R, Qar q / (q : ℝ)) ≤ QaQ Q := by
    rw [QeU Q (fun _ hp => QaX hp)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold Qar; positivity)
  apply (QgL P R Qar eligible l b h T hTone).trans
  apply hb.trans
  gcongr
  exact prod_nonneg fun i _ => zero_le_one.trans (hmass i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qe6 (f : ℕ → ℂ) (N : ℕ) (T : ℝ) :
    ((N : ℂ) / (T : ℂ)) * (positivePrefix f N / (N : ℂ)) =
      positivePrefix f N / (T : ℂ) := by
  by_cases hN : N = 0
  · subst N
    simp only [positivePrefix, range_zero, sum_empty, Nat.cast_zero, zero_div, mul_zero]
  · have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    field_simp
lemma QgZ {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (hR : ∀ q ∈ R, 0 < q) (L η : ℝ) (j : ℤ)
    (h l b : ℕ) [NeZero l] (hh : 0 < h) (T : ℝ) :
    ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
        Qbl P R (Qay L η j) h (Qa7 h l b) ⌊T⌋₊ -
      QaO (QaE P) R L η j l (b : ZMod l) h T =
        tupleNonrawBin P R Qar (Qay L η j)
          l (b : ZMod l) h T := by
  rw [QgR P hprime hdisjoint R hR _ h l b _ hh,
    Qe6, QdT P hprime hdisjoint]
  rw [QbD, sum_div]
  simp only [Qci, tupleNonrawBin, mul_div_assoc]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QeP (L η : ℝ) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1) :
    ((Qao L η).card : ℝ) ≤ 101 * L / η := by
  have hb := QeO L η (by linarith) hη
  have hratio : 1 ≤ L / η := (one_le_div hη).mpr (by linarith)
  have he : 101 * L / η = 100 * L / η + L / η := by ring
  rw [he]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma bin_cutoff_ge (L η X : ℝ) (hη : 0 < η) (hX : 0 ≤ X)
    (j : ℤ) (hj : j ∈ Qao L η) :
    X ≤ X * Real.exp ((j : ℝ) * η) := by
  have hj0 : (0 : ℝ) ≤ j := by
    exact_mod_cast ((Qek L η j hη).mp hj).1
  have he : 1 ≤ Real.exp ((j : ℝ) * η) := Real.one_le_exp (mul_nonneg hj0 hη.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hX
lemma QcP (L η C S V : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hη : 0 < η) (hηone : η ≤ 1)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (F : ℤ → ℂ)
    (hF : ∀ j ∈ Qao L η,
      ‖F j‖ ≤ C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) :
    ∑ j ∈ Qao L η, ‖F j‖ ≤
      (101 * C) * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * S * V := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ ∑ _j ∈ Qao L η,
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V :=
      sum_le_sum hF
    _ = ((Qao L η).card : ℝ) *
        (C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (101 * L / η) *
        (C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * S * V) :=
      mul_le_mul_of_nonneg_right (QeP L η hL hη hηone)
        (by positivity)
    _ = _ := by
      have hp : L * L ^ (-21 / 20 : ℝ) = L ^ (-1 / 20 : ℝ) := by
        calc
          _ = L ^ (1 : ℝ) * L ^ (-21 / 20 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ ((1 : ℝ) + (-21 / 20)) := (Real.rpow_add hLp _ _).symm
          _ = _ := by norm_num
      calc
        _ = (101 * C) * η⁻¹ * (2 : ℝ) ^ J *
            (L * L ^ (-21 / 20 : ℝ)) * S * V := by ring
        _ = _ := by rw [hp]
theorem Qfs (hP : Qaj)
    (hM : QaG) (hMRT : QaF)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := Qap W L
      let P := Qae E (L ^ (199 / 200 : ℝ)) W J
      let Q := Qah E L
      let R := Qaz Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j d q, eligible j d q → Qa0 η (Real.log d) j q) →
      ∀ b : ZMod l,
      ∑ j ∈ Qao L η,
        ‖tupleNonrawBin P R Qar (eligible j) l b h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * QaQ Q *
          ∏ i, Qaa (P i) := by
  obtain ⟨C, hC, hb⟩ := Qft hP hM hMRT h hh l E hEl W hW
  refine ⟨101 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  dsimp only
  intro X hX η hη hηlog eligible helig b
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hηone : η ≤ 1 := hηlog.le.trans hlog.le
  apply QcP L η C _ _ _ hL hη hηone hC.le
    (QeV _).le (prod_nonneg fun i _ => by unfold Qaa; positivity)
  intro j hj
  exact hb (X * Real.exp ((j : ℝ) * η))
    (hX.trans (bin_cutoff_ge L η X hη hXp.le j hj)) η hη hηlog j
      (eligible j) (helig j) b
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qcq (h l b : ℕ) [NeZero l] (X : ℝ) : ℂ :=
  positivePrefix (fun n => Qab liouville l (b : ZMod l) n * liouville (n + h))
    ⌊X⌋₊ / (X : ℂ)
noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    QbQ h l b E W L (Qay L η j) ⌊T⌋₊
theorem Qfu (hP : Qaj)
    (hM : QaG) (hMRT : QaF)
    (h : ℕ) (hh : 0 < h) (l : ℕ) [NeZero l] (E : Finset ℕ)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      ∀ X : ℝ, Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ η : ℝ, 0 < η → η < Real.log 2 → ∀ b : ℕ,
      let J := Qap W L
      let P := Qae E (L ^ (199 / 200 : ℝ)) W J
      let Q := Qah E L
      let S₀ := QaT (QaE P) Q L η
      ‖(∑ j ∈ Qao L η, canonicalRawBin h l b E W L η X j) -
          (S₀ : ℂ) * Qcq h l b X‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * QaQ Q *
          (∏ i, Qaa (P i)) + S₀ * (2 * η + 1 / X) := by
  obtain ⟨C, hC, hb⟩ := Qfs hP hM hMRT h hh l E hEl W hW
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro hL X hX η hη hηlog b
  dsimp only
  let J := Qap W L
  let P := Qae E (L ^ (199 / 200 : ℝ)) W J
  let Q := Qah E L
  let R := Qaz Q ⌊100 * Real.log L⌋₊
  let D := QaE P
  let S₀ := QaT D Q L η
  let bins := Qao L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let F := Qcq h l b X
  let raw := fun j => canonicalRawBin h l b E W L η X j
  let full := fun j => QaO D R L η j l (b : ZMod l) h (T j)
  let err := fun j => tupleNonrawBin P R Qar (Qay L η j)
    l (b : ZMod l) h (T j)
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := Qbe _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := Qbz _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hq : ∀ p ∈ Q, p.Prime := fun _ hp => QaX hp
  have hR : ∀ q ∈ R, 0 < q := fun q hq' =>
    Qbt Q hq (mem_filter.mp hq').1
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    exact prod_pos fun i _ => (hp i _ (x i).property).pos
  have hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod l) := by
    intro d hd' q hq'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    apply (ZMod.isUnit_iff_coprime _ l).mpr
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Qch E L l hEl (mem_filter.mp hq').1,
        Nat.coprime_prod_left_iff.mpr (fun i _ =>
          QbS E _ W J l hEl i (x i).property)⟩
  have hident (j : ℤ) : raw j - full j = err j :=
    QgZ P hp hd R hR L η j h l b hh (T j)
  have hsum : (∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j) = ∑ j ∈ bins, err j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hident j)
  have he := hb X hX η hη hηlog (Qay L η)
    (fun j d q he => QeH L η j d q he) (b : ZMod l)
  have hf := QdU D Q hD hq L η X hL
    ((Real.exp_pos _).trans_le hX) hη.le l (b : ZMod l) h hunit
  change ‖(∑ j ∈ bins, raw j) - (S₀ : ℂ) * F‖ ≤ _
  have ht := norm_add_le ((∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j))
    ((∑ j ∈ bins, full j) - (S₀ : ℂ) * F)
  rw [sub_add_sub_cancel, hsum] at ht
  exact ht.trans (add_le_add ((norm_sum_le _ _).trans he) hf)
end TPC
end OAI
open Finset Filter OAI.TPC
set_option maxHeartbeats 920000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1.H1 := by
  intro hd hm hP
  have hrepr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1.binData_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := Qap W L
    let P := Qae E (L ^ (199 / 200 : ℝ)) W J
    let Q := Qah E L
    (∑ j ∈ Qao L η, canonicalRawBin h l b E W L η X j,
     QaT (QaE P) Q L η,
     QaQ Q * ∏ i, Qaa (P i))) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1.binData_exists h l b E W L η X
      (@liouville) rfl
      (@QaC) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@QaP) rfl
      (@Qbg) rfl
      (@QaK) rfl
      (@Qad) rfl
      (@Qav) rfl
      (@Qah) rfl
      (@QaQ) rfl
      (@Qaa) rfl
      (@Qao) rfl
      (@QaT) rfl
      (@Qap) rfl
      (@centeredTuple) rfl
      (@QaE) rfl
      (@Qaz) rfl
      (@Qae) rfl
      (@Qar) rfl
      (@Qa0) rfl
      (@Qay) rfl
      (@Qbh) rfl
      (@Qa7) rfl
      (@Qbw) rfl
      (@Qbl) rfl
      (@QbQ) rfl
      (@canonicalRawBin) rfl
  try dsimp only
  rw [hrepr]
  intro h hh l hl S hS W hW
  obtain ⟨C,hC,hc⟩ := Qfu hP Qe8
    (Qes hm hd) h hh l S hS W hW
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with y hy hy1 X hX η hη hη' b
  have hc' := hy hy1 X hX η hη hη' b
  dsimp only at hc' ⊢
  rw [← mul_assoc _ (QaQ _) (∏ _, _)]
  exact hc'
