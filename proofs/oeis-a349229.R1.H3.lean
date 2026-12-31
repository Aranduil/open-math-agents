import OMAReductions.R_oeis_a349229_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
lemma Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β) (hi : Set.InjOn i s) (hs : s.image i ⊆ t)
    (h : ∀ x ∈ s, f x ≤ g (i x)) (hn : ∀ y ∈ t, y ∉ s.image i → 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs hn
namespace OAI
open scoped BigOperators
namespace TPC
def Multiplicative (f : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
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
noncomputable def Qaa (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)
noncomputable def Qac (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * Qaa α n
noncomputable def Qal (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖Qac b H α y‖
noncomputable def Qfd (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))
noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))
def QaY (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Qfd X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X
def Qct : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, QaY b X H M → ∀ α : ℝ,
        Qal b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qcf (b : ℕ → ℂ) (D : ℕ) (α : ℝ)
    (v : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (v : ℝ) (v + 1)) :
    Qac b D α y = Qac b D α v := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg v).trans hy.1
  have hf := Nat.floor_eq_on_Ico v y hy
  unfold Qac
  rw [Nat.floor_add_natCast hy0, hf, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D, Nat.floor_natCast]
lemma shortExponentialSum_unit_integrable (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    IntervalIntegrable (fun y => ‖Qac b D α y‖)
      volume (v : ℝ) (v + 1) := by
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => ‖Qac b D α v‖) volume (v : ℝ) (v + 1)).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le (by linarith : (v : ℝ) ≤ v + 1)] at hy
  exact congrArg norm (Qcf b D α v ⟨hy.1.le, hy.2⟩).symm
lemma Qdn (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    (∫ y in (v : ℝ)..(v + 1), ‖Qac b D α y‖) =
      ‖Qac b D α v‖ := by
  calc
    _ = ∫ _y in (v : ℝ)..(v + 1), ‖Qac b D α v‖ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro y hy
      exact congrArg norm (Qcf b D α v ⟨hy.1.le, hy.2⟩)
    _ = _ := by simp
theorem Qa9 (b : ℕ → ℂ) (X D : ℕ) (α : ℝ) :
    Qal b X D α =
      ∑ v ∈ range X, ‖Qac b D α v‖ := by
  unfold Qal
  symm
  calc
    _ = ∑ v ∈ range X, ∫ y in (v : ℝ)..((v + 1 : ℕ) : ℝ),
        ‖Qac b D α y‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Qdn b D α v).symm
    _ = _ := by
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => (n : ℝ)) (n := X)
          (fun v _ => by simpa only [Nat.cast_add, Nat.cast_one] using
            shortExponentialSum_unit_integrable b D α v))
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
lemma QaL (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qac b D α v =
      ∑ n ∈ Icc (v + 1) (v + D), b n * Qaa α n := by
  simp only [Qac, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D]
lemma Qbv (α : ℝ) (m n : ℕ) :
    Qaa α (m + n) = Qaa α m * Qaa α n := by
  unfold Qaa
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma QaP (α : ℝ) (n : ℕ) : ‖Qaa α n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
noncomputable def shortWindowSum (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ range D, b (v + m + 1) * Qaa α (m + 1)
lemma QgL (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qac b D α v = Qaa α v * shortWindowSum b D α v := by
  rw [QaL, sum_Icc_shift]
  unfold shortWindowSum
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [show v + m + 1 = v + (m + 1) by omega, Qbv]
  ring
lemma Qgd (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖Qac b D α v‖ = ‖shortWindowSum b D α v‖ := by
  rw [QgL, norm_mul, QaP, one_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qae (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbp (d n : ℕ) : ℂ := if d ∣ n then 1 else 0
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
lemma Qbq (F : ℕ → ℂ) (X : ℕ) :
    positivePrefix F X = ∑ n ∈ Icc 1 X, F n := by
  simpa only [Nat.zero_add, positivePrefix] using (sum_Icc_shift F 0 X).symm
theorem QcJ (F : ℕ → ℂ) (u X : ℕ) (hu : 0 < u) :
    positivePrefix (fun n => Qbp u n * F n) X =
      positivePrefix (fun z => F (u * z)) (X / u) := by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n), F n := by
      rw [Qbq, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : u ∣ n <;> simp only [Qbp, hn, ite_true, ite_false,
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
    _ = _ := (Qbq (fun z => F (u * z)) (X / u)).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbC (P : Finset ℕ) (n : ℕ) :
    Qae P n = (P.filter (fun p => p ∣ n)).card := by
  simp [Qae, sum_boole]
lemma Qc0 {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (n : ℕ) :
    Qae (insert p P) n =
      (if p ∣ n then 1 else 0) + Qae P n := by
  simp only [Qae, sum_insert hp]
lemma QbD {P : Finset ℕ} {p n : ℕ}
    (hp : p ∈ P) (hpn : p ∣ n) : 0 < Qae P n := by
  rw [QbC, card_pos]
  exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩
theorem QfI (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    Qae P (p * m) =
      (if p ∣ m then 0 else 1) + Qae P m := by
  have hc (n : ℕ) : Qae P n =
      (if p ∣ n then 1 else 0) + Qae (P.erase p) n := by
    conv_lhs => rw [← insert_erase hp]
    exact Qc0 (notMem_erase p P) n
  have he : Qae (P.erase p) (p * m) =
      Qae (P.erase p) m := by
    unfold Qae
    apply sum_congr rfl
    intro q hq
    have hq' := mem_erase.mp hq
    have hqprime := hP q hq'.2
    have hqp : ¬q ∣ p := by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul, hqp, false_or]
  rw [hc (p * m), hc m, he]
  simp only [dvd_mul_right, ite_true]
  split_ifs <;> omega
lemma QfO (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ P, if p ∣ n then F n / (Qae P n : ℂ) else 0) =
      if Qae P n = 0 then 0 else F n := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, ← QbC]
  by_cases hn : Qae P n = 0
  · simp [hn]
  · rw [if_neg hn]
    have hn' : (Qae P n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
theorem QfS (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (n : ℕ) :
    (if Qae P n = 0 then 0 else F n) =
      ∑ p ∈ P, if p ∣ n then
        F (p * (n / p)) /
          (((if p ∣ n / p then 0 else 1) + Qae P (n / p) : ℕ) : ℂ)
        else 0 := by
  rw [← QfO P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true]
    have he := Nat.mul_div_cancel' hpn
    have hc := QfI P hP hp (n / p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn, ite_false]
lemma Qfy {k : ℕ} (hk : 0 < k) :
    ‖(k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1C : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have he : (k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹ =
      ((1 / ((k : ℝ) * (k + 1)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
theorem QfR (P : Finset ℕ) {p m : ℕ}
    (hp : p ∈ P) (z : ℂ) :
    ‖z / (((if p ∣ m then 0 else 1) + Qae P m : ℕ) : ℂ) -
      z / ((Qae P m + 1 : ℕ) : ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0 := by
  by_cases hpm : p ∣ m
  · simp only [hpm, ite_true, zero_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul]
    have hk := QbD hp hpm
    exact (mul_le_mul_of_nonneg_left (Qfy hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm, ite_false, Nat.add_comm 1, sub_self, norm_zero, le_refl]
lemma Qb6 {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (∑ m ∈ Icc 1 N, if p ∣ m then (1 : ℝ) else 0) = (N / p : ℕ) := by
  have he := QcJ (fun _ => (1 : ℂ)) p N hp
  simp only [Qbq, Qbp, mul_one,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, apply_ite, Complex.one_re, Complex.zero_re,
    Complex.natCast_re] using hr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
def mrtTypical {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, ∃ p ∈ P j, p ∣ n
theorem Qfi {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime) {d : ℕ}
    (hd : mrtPrimeAvoids (J.biUnion P) d) (n : ℕ) :
    mrtTypical J P (d * n) ↔ mrtTypical J P n := by
  constructor
  · intro h j hj
    obtain ⟨p, hp, hpdn⟩ := h j hj
    refine ⟨p, hp, ?_⟩
    exact ((hP j hj p hp).dvd_mul.mp hpdn).resolve_left
      (hd p (mem_biUnion.mpr ⟨j, hj, hp⟩))
  · intro h j hj
    obtain ⟨p, hp, hpn⟩ := h j hj
    exact ⟨p, hp, dvd_mul_of_dvd_right hpn d⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
lemma Qfg {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {j : ι} (hj : j ∈ J) {n : ℕ} (hn : mrtTypical J P n) :
    0 < Qae (P j) n := by
  obtain ⟨p, hp, hpn⟩ := hn j hj
  exact QbD hp hpn
lemma Qfj {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    {p : ℕ} (hp : p ∈ P j) (m : ℕ) :
    mrtTypical J P (p * m) ↔ mrtTypical (J.erase j) P m := by
  have hnot (i : ι) (hi : i ∈ J.erase j) : p ∉ P i := by
    intro hpi
    exact Finset.disjoint_left.mp (hdis (mem_erase.mp hi).2 hj (mem_erase.mp hi).1)
      hpi hp
  have hd : mrtPrimeAvoids ((J.erase j).biUnion P) p := by
    intro q hq hqp
    obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
    have he : q = p := (Nat.prime_dvd_prime_iff_eq
      (hP i (mem_erase.mp hi).2 q hqi) (hP j hj p hp)).mp hqp
    exact hnot i hi (he ▸ hqi)
  have hmul := Qfi (J.erase j) P
    (fun i hi => hP i (mem_erase.mp hi).2) hd m
  constructor
  · intro h
    apply hmul.mp
    exact fun i hi => h i (mem_erase.mp hi).2
  · intro h i hi
    by_cases hij : i = j
    · subst i
      exact ⟨p, hp, dvd_mul_right p m⟩
    · exact hmul.mpr h i (mem_erase.mpr ⟨hij, hi⟩)
lemma Qfk {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    {j : ι} (hj : j ∈ J) (F : ℕ → ℂ) (n : ℕ) :
    (if Qae (P j) n = 0 then 0 else
      if mrtTypical J P n then F n else 0) =
      if mrtTypical J P n then F n else 0 := by
  by_cases ht : mrtTypical J P n
  · have hpos := Qfg hj ht
    simp only [ht, ite_true, ne_of_gt hpos, ite_false]
  · simp only [ht, ite_false, ite_self]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma Qcd {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma QgD {D : ℕ} [NeZero D] (A r : ZMod D) :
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
lemma QgC {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, Qcd, ih, QgD]
lemma QgE {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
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
theorem QgB {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := Qcd A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, QgC] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    QgE A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem QgA {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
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
  rw [QgB, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def QaB {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma QgF {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) :
    ∑ r : ZMod D, residueCount A N r = N := by
  unfold residueCount
  rw [Finset.sum_comm]
  simp
lemma QgH {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    ∑ r : ZMod D, QaB A N r = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [QaB, ← Finset.sum_div, ← Nat.cast_sum, QgF]
  exact div_self hN'
lemma QgG {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |QaB A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : QaB A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold QaB
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (QgA A r N) hN'.le
noncomputable def Qce {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |QaB A N r - 1 / (D : ℝ)|) / 2
theorem QgI {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : Qce A N ≤ (D : ℝ) / (2 * N) := by
  unfold Qce
  have hsum : (∑ r : ZMod D, |QaB A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |QaB A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => QgG A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def QaQ {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
lemma Qc3 {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * QaQ f g := by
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
    _ = 2 * QaQ f g := by unfold QaQ; ring
instance Qh8 {ι : Type*} [Fintype ι] [DecidableEq ι]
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
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def uniformZModLaw (D : ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _ := 1 / D
  nonneg _ := by positivity
  total := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne D]
noncomputable def QaF {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) : FiniteLaw (ZMod D) where
  weight := QaB A N
  nonneg _ := by unfold QaB; positivity
  total := QgH A N hN
lemma Qdr {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) :
    QaQ (QaF A N hN).weight (uniformZModLaw D).weight ≤
      (D : ℝ) / (2 * N) :=
  QgI A N hN
lemma Qdp {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (QaF A N hN).average f =
      (∑ j ∈ range N, f (A + (j : ZMod D))) / N := by
  unfold FiniteLaw.average QaF QaB residueCount
  simp only [div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul]
  simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgh (D : ℕ) [NeZero D] :
    (uniformZModLaw D).probability (fun x => x = 0) = 1 / (D : ℝ) := by
  simp [FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgj {ι : Type*} [Fintype ι] (ν : ι → ℝ)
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
theorem Qgi (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
  have hp (p : P) : 1 / (p : ℝ) ≤ 1 := by
    have hpr : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith : (0 : ℝ) < (p : ℕ))).mpr (by linarith)
  have hh := Qgj (fun p : P => 1 / (p : ℝ)) hp
  rw [← prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1 / (p : ℝ)),
    ← sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 / (p : ℝ))] at hh
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def Qbc : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma QaW (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QgU (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
lemma QgT (y : ℝ) (hy : 0 ≤ y) :
    ((sievePrimesUpTo y).card : ℝ) ≤ y := by
  have hs : sievePrimesUpTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(QaW y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc : (sievePrimesUpTo y).card ≤ ⌊y⌋₊ := by
    simpa using card_le_card hs
  exact (show ((sievePrimesUpTo y).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)
theorem Qbc.rough_scale (hM : Qbc) :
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
lemma Qbb {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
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
theorem Qco {x : ℝ} :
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
    Qco ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib, Qco]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem Qcp (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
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
private lemma Qbx :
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
private lemma Qa3 :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma QbO :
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
private lemma Qcr :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma QbN :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' QbO Qa3 Qcr
private lemma Qdl :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' QbO Qa3 Qcr]
  ring_nf
private lemma QhQ :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact Qbx.summable_of_integrableOn_Ioi_zero QbN Qa3
private lemma QhJ :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact Qbx.tsum_add_one_le_integral QbN Qa3
  _ = _ := by
    exact Qdl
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
    · exact QhQ.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [QhJ]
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
theorem Qcq {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ Qcq  hx⟩
lemma Qbt {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [Qbb hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← Qbt (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Qbt (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Qbt (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem Qa2 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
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
private theorem QaR {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (Qa2 c hx)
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
lemma Qdm {x : ℝ} (hx : 2 ≤ x) :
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
lemma Qdo {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem QbM {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (Qa2 c hx) ?_ using 1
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
theorem QhL (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← Qbb (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, Qbb (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [Qcp]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [Qbb (Nat.le_floor (by grind)) (by simp), ← sum_filter, Qcp]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [Qdm hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (QaR (by rfl)) (QaR hx)]
      ring
  · exact Qdo hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact QaR (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (Qa2 (-2 - E₁) hx)
            (QaR hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := QbM (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (QaR hx)
            (Qa2 (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := QbM (log 4 + 4) hx
    grw [this]
    grind
theorem QhM : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [QhL]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
end Mertens
end Erdos970
namespace OAI
namespace TPC
open Finset
lemma Qcg (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem Qbr : Qbc := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.QhM
  refine ⟨C, fun x hx => ?_⟩
  rw [Qcg]
  exact hC x hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma Qb9 {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma Qbm {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QaW Q p (mem_sdiff.mp hp).1
lemma Qa6 {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, QgU Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    Qbm hp⟩)
lemma Qfe {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (Qb9 hPQ)
theorem QfG : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := Qbr
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [Qfe hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])
theorem QfH : ∃ C : ℝ, 0 < C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ))) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC0, hC⟩ := QfG
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  intro P Q hP hPQ
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ1 : 1 < Q := hP1.trans_le hPQ
  have hm := (abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C + Real.log (Real.log P) - Real.log (Real.log Q)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaD : ℝ := Real.log 4 + 4
lemma Qdd : 0 ≤ QaD := by
  unfold QaD
  positivity
lemma Qdf {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      QaD := by
  rw [Qcg]
  exact Erdos970.Mertens.Qcq hx
lemma Qdg {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + QaD := by
  linarith [(abs_le.mp (Qdf hx)).2]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qau (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ^ 2 ∣ n then 1 else 0
lemma Qb3 (P : Finset ℕ) (n : ℕ) :
    0 ≤ Qau P n := by
  unfold Qau
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaU (P : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if Qae P n = 0 then 0 else F n) -
    ∑ p ∈ P, if p ∣ n then
      F n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0
theorem QfP (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (n : ℕ) :
    ‖QaU P F n‖ ≤ ‖F n‖ * Qau P n := by
  unfold QaU
  rw [QfS P hP F n, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then ‖F n‖ else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [hpn, ite_true, Nat.mul_div_cancel' hpn]
        have he : p ∣ n / p ↔ p ^ 2 ∣ n := by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn : p ∣ n / p ↔ p * p ∣ n)
        simpa only [he] using QfR P hp (F n) (m := n / p)
      · have hs : ¬p ^ 2 ∣ n := by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn, hs, ite_false, sub_self, norm_zero, le_refl]
    _ = _ := by
      unfold Qau
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
theorem QfQ (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖QaU P F n‖ ≤ Qau P n := by
  apply (QfP P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (Qb3 P n)).trans_eq
    (one_mul _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qah {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
lemma Qbn {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (Qah J P F) := by
  intro n hn
  unfold Qah
  split_ifs
  · exact hF n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qff {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F)
    {p : ℕ} (hp : p ∈ P j) {m : ℕ} (hm : 0 < m) (hpm : ¬p ∣ m) :
    Qah J P F (p * m) =
      F p * Qah (J.erase j) P F m := by
  unfold Qah
  rw [Qfj J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm ((hP j hj p hp).coprime_iff_not_dvd.mpr hpm)
  · simp
noncomputable def QaT (P : Finset ℕ)
    (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n ∧ active p n then
    (C n - A p * B (n / p)) / ((Qae P (n / p) + 1 : ℕ) : ℂ)
  else 0
theorem QfJ (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (active : ℕ → ℕ → Prop) (C A B : ℕ → ℂ)
    (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖QaT P active C A B n‖ ≤ 2 * Qau P n := by
  unfold QaT
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, if p ^ 2 ∣ n then (2 : ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hgate : p ∣ n ∧ active p n
      · rw [if_pos hgate]
        have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hgate.1) (hP p hp).pos
        by_cases hsquare : p ^ 2 ∣ n
        · rw [if_pos hsquare, norm_div, Complex.norm_natCast]
          have hc : ‖C n - A p * B (n / p)‖ ≤ 2 := by
            apply (norm_sub_le _ _).trans
            rw [norm_mul]
            have hab := mul_le_mul (hA p (hP p hp).pos) (hB (n / p) hm)
              (norm_nonneg _) zero_le_one
            nlinarith [hC n hn]
          calc
            _ ≤ 2 / ((Qae P (n / p) + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hc (by positivity)
            _ ≤ 2 := div_le_self (by norm_num) (by norm_num)
        · have hnot : ¬p ∣ n / p := by
            intro hd
            apply hsquare
            simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hgate.1).mp hd
          have he : C n = A p * B (n / p) := by
            calc
              C n = C (p * (n / p)) := congrArg C (Nat.mul_div_cancel' hgate.1).symm
              _ = _ := hproduct p hp (n / p) hm hnot
          rw [he, sub_self, zero_div, norm_zero, if_neg hsquare]
      · rw [if_neg hgate, norm_zero]
        split_ifs <;> norm_num
    _ = _ := by
      unfold Qau
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x
def Qaq {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x
noncomputable def QaG {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if Qaq E S x then 1 else 0
noncomputable def QaE {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * QaG P E j x
lemma QcV {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    QaG P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => Qaq E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [Qaq]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold QaG
  rw [← sum_filter, hfilter]
  simp
lemma Qcs {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaE P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [QaE, QcV]
lemma QbA {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]
lemma Qcc (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))
lemma Qbw (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
lemma QcU (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [Qbw]
  | succ k =>
      rw [Qcc k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity
lemma Qgg (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [Qbw]
  | succ k =>
      rw [Qcc k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem Qcx {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ QaE P E (2 * r) x := by
  rw [Qcs, QbA]
  simpa using QcU (P.filter (fun i => E i x)).card r
theorem Qcy {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaE P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [Qcs, QbA]
  simpa using Qgg (P.filter (fun i => E i x)).card r
lemma QhS {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaE P E (2 * r + 1) x =
      QaE P E (2 * r) x - QaG P E (2 * r + 1) x := by
  unfold QaE
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring
theorem QcA {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    QaE P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        QaG P E (2 * r + 1) x := by
  have hh := Qcy P E r x
  rw [QhS] at hh
  linarith
noncomputable def QaH {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (Qaq E S)
noncomputable def QaC {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * QaH μ P E j
lemma Qby {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (QaG P E j) = QaH μ P E j := by
  unfold QaG QaH FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
lemma Qbz {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (QaE P E r) = QaC μ P E r := by
  unfold QaE QaC FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (QaG P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [Qby]
theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ QaC μ P E (2 * r) := by
  rw [← Qbz]
  exact μ.average_mono (Qcx P E r)
theorem Qcz {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    QaC μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      QaH μ P E (2 * r + 1) := by
  rw [← Qbz, ← Qby]
  have hh := μ.average_mono (QcA P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh
noncomputable def QaM {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S
lemma QhT {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (Qaq E S) -
        ν.probability (Qaq F S)| ≤ err S) :
    QaC μ P E r ≤ QaC ν P F r +
      QaM P err r := by
  have heq : QaC μ P E r - QaC ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (Qaq E S) -
          ν.probability (Qaq F S)) := by
    simp only [QaC, QaH, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : QaC μ P E r - QaC ν P F r ≤
      QaM P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (Qaq E S) -
          ν.probability (Qaq F S))| := le_abs_self _
      _ = |μ.probability (Qaq E S) -
          ν.probability (Qaq F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem QcB {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (Qaq E S) -
        ν.probability (Qaq F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      QaH ν P F (2 * r + 1) + QaM P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := QhT μ ν P E F (2 * r) err herr
  have h₃ := Qcz ν P F r
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def Qaz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma QcH {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (Qaz μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, Qaz, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qbd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (Qaz μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  unfold probability
  calc
    _ = (Qaz μ).average
        (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := QcH μ
      (fun i x => if E i x then (1 : ℝ) else 0)
lemma Qgx {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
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
lemma QbB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (S : Finset ι) :
    (Qaz μ).probability (Qaq (fun i x => E i (x i)) S) =
      ∏ i ∈ S, (μ i).probability (E i) := by
  have he : Qaq (fun i (x : ∀ i, A i) => E i (x i)) S =
      (fun (x : ∀ i, A i) => ∀ i, i ∈ S → E i (x i)) := rfl
  rw [he, Qbd μ (fun i a => i ∈ S → E i a)]
  have hi (i : ι) : (μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1 := by
    by_cases h : i ∈ S
    · simp [h]
    · simp [probability, h]
  simp only [hi]
  simp
lemma QcI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (Qaz μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i, (1 - (μ i).probability (E i)) := by
  have he : avoidsEvents univ (fun i (x : ∀ i, A i) => E i (x i)) =
      (fun (x : ∀ i, A i) => ∀ i, ¬E i (x i)) := by funext x; simp [avoidsEvents]
  rw [he, Qbd μ (fun i a => ¬E i a)]
  simp only [Qgx]
end FiniteLaw
noncomputable def Qay {ι : Type*} (P : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ i ∈ S, a i
lemma Qdk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (P : Finset ι) (j : ℕ) :
    QaH (FiniteLaw.Qaz μ) P
      (fun i x => E i (x i)) j = Qay P
        (fun i => (μ i).probability (E i)) j := by
  simp only [QaH, Qay,
    FiniteLaw.QbB]
theorem QcQ {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    Qay P a j ≤ Real.exp (t * ∑ i ∈ P, a i) / t ^ j := by
  have hm : t ^ j * Qay P a j =
      ∑ S ∈ P.powersetCard j, ∏ i ∈ S, t * a i := by
    unfold Qay
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
  have hsub : P.powersetCard j ⊆ P.powerset := by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb : t ^ j * Qay P a j ≤ Real.exp (t * ∑ i ∈ P, a i) := by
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
theorem Qc1 {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (actual : FiniteLaw α) (E : ι → α → Prop)
    (laws : ∀ i, FiniteLaw (A i)) (bad : ∀ i, A i → Prop)
    (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ (univ : Finset ι).powerset, S.card ≤ 2 * r →
      |actual.probability (Qaq E S) -
        ∏ i ∈ S, (laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i, (1 - (laws i).probability (bad i))) +
      Qay univ (fun i => (laws i).probability (bad i)) (2 * r + 1) +
      QaM univ err (2 * r) := by
  have hh := QcB actual (FiniteLaw.Qaz laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.QbB]
      exact herr S hS hcard)
  simpa only [FiniteLaw.QcI, Qdk] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qgy {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)
lemma QhY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.Qaz (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.Qaz, one_div,
    prod_inv_distrib, Nat.cast_prod]
theorem QgP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.Qaz (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.Qgy _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (QhY s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.Qbd
      (fun i => uniformZModLaw (s i)) E
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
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
lemma QhW {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (Qas α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, Qas, ← mul_sum, uniformAverage]
  ring
lemma Qdq {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (QaF A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [Qdp]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm
lemma QhX {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (Qas (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (QaF A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [QhW, Qdq]
lemma Qds {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(QaF A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := Qc3 (QaF A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := Qdr A N hN
  change |(QaF A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * QaQ (QaF A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
theorem QgQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(Qas (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [QhX A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← QgP s hcop E]
  exact Qds A N (NeZero.pos N) _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgJ {ι : Type*} [DecidableEq ι]
    (s : ι → ℕ) (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (S : Finset ι) :
    Pairwise (fun i j : S => (s i).Coprime (s j)) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem Qhl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (S : Finset ι) :
    |(Qas (Fin N)).probability
        (Qaq (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S) -
      ∏ i ∈ S, (uniformZModLaw (s i)).probability (E i)| ≤
        (∏ i ∈ S, (s i : ℝ)) / N := by
  let q : S → ℕ := fun i => s i
  have hc := QgJ s hcop S
  have hmap (j : Fin N) (i : S) :
      ZMod.prodEquivPi q hc ((A : ZMod (∏ i, q i)) + (j.val : ZMod (∏ i, q i))) i =
        ((A + j.val : ℕ) : ZMod (s i)) := by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply, map_natCast]
  have hh := QgQ q hc (A : ZMod (∏ i, q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N => ∀ i : S, E i ((A + j.val : ℕ) : ZMod (s i))) =
      Qaq (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S := by
    funext j
    simp only [Qaq, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformZModLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcP {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    Qay P a j ≤ ((P.card : ℝ) * Y) ^ j := by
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
lemma QhR {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), Qay P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := QcP P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
lemma QgS {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    QaM P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), Qay P a j := by
  simp only [QaM, Qay, mul_sum]
theorem QgR {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    QaM P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [QgS]
  exact (mul_le_mul_of_nonneg_left (QhR P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qc2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (Qas (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        Qay univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := Qc1 (Qas (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (Qhl s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using QgR univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgw (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem FiniteLaw.Qgz {A I : Type*} [Fintype A] [Fintype I]
    (μ : FiniteLaw A) (E : I → A → Prop) :
    μ.probability (fun x => ∃ i, E i x) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [← μ.average_sum]
  apply μ.average_mono
  intro x
  by_cases hx : ∃ i, E i x
  · obtain ⟨i, hi⟩ := hx
    simp only [if_pos (show ∃ j, E j x from ⟨i, hi⟩)]
    apply (le_trans ?_ (single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)))
    simp [hi]
  · simp only [if_neg hx]
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
theorem QfE (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A N : ℕ) [NeZero N] (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y) :
    (Qas (Fin N)).probability (fun j => mrtPrimeAvoids P (A + j.val)) ≤
      Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) +
        Real.exp (2 * ∑ p ∈ P, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := Qc2 (fun p : P => (p : ℕ)) (Qgw P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, mrtPrimeAvoids,
      Subtype.forall, ZMod.natCast_eq_zero_iff]
  simp only [he, Qgh, Fintype.card_coe] at hh
  have ht := QcQ (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) 2 (by norm_num)
  have hp := Qgi P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum : (∑ p : P, 1 / (p : ℝ)) = ∑ p ∈ P, 1 / (p : ℝ) :=
    (sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1 : ℝ) / p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)
theorem QfC : ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : ℝ), 2 ≤ P → P ≤ Q → ∀ (A N : ℕ) [NeZero N] (r : ℕ),
    (Qas (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
      C * Real.log P / Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) *
          (((mrtPrimeBand P Q).card : ℝ) * Q + 1) ^ (2 * r) := by
  obtain ⟨C, hC, hprod⟩ := QfH
  refine ⟨C, hC, ?_⟩
  intro P Q hP hPQ A N _ r
  have hQ : 0 ≤ Q := (by linarith : (0 : ℝ) ≤ P).trans hPQ
  have hh := QfE (mrtPrimeBand P Q)
    (fun _ hp => Qbm hp) A N r Q hQ
    (fun _ hp => (Qa6 (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)
theorem Qfh {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → Finset ℕ) (μ : FiniteLaw α) (n : α → ℕ) :
    μ.probability (fun x => ¬mrtTypical univ P (n x)) ≤
      ∑ i, μ.probability (fun x => mrtPrimeAvoids (P i) (n x)) := by
  have he : (fun x => ¬mrtTypical univ P (n x)) =
      (fun x => ∃ i, mrtPrimeAvoids (P i) (n x)) := by
    funext x
    simp only [mrtTypical, mem_univ, forall_true_left, mrtPrimeAvoids]
    push Not
    rfl
  rw [he]
  exact μ.Qgz _
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QcX (K : ℝ) (hK : 0 ≤ K) :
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
lemma QgW (X T C C₀ B : ℝ) (R : ℕ)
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
lemma QgV (X Y n : ℝ) (hX : 1 ≤ X)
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
theorem QcW (C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y n : ℝ) (N R : ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      (R : ℝ) ≤ C * Real.log L →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      C₀ / (N : ℝ) * (R + 1 : ℕ) * (n * Y + 1) ^ R ≤ L ^ (-100 : ℝ) := by
  have hK : 0 ≤ C₀ + 4 * C + 1 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    QcX (C₀ + 4 * C + 1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hXT : 1 ≤ L ^ (99 / 100 : ℝ) * Real.log L := by nlinarith
  have hnum := QgW (L ^ (99 / 100 : ℝ)) (Real.log L) C C₀
    (n * Y + 1) R hX hlog hC hC₀ (by positivity)
    (QgV _ _ _ hX hY hn hnY hYexp) hR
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
open Finset Filter
open scoped Classical
lemma Qfw (M L : ℝ) (j : ℕ) (hL : 1 ≤ L)
    (hM : M ≤ 5 * Real.log L) (hj : 220 * Real.log L ≤ (j : ℝ)) :
    Real.exp (2 * M) / (2 : ℝ) ^ j ≤ L ^ (-100 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
    ← Real.exp_sub, Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder : 110 * Real.log L ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ = (220 * Real.log L) * (1 / 2 : ℝ) := by ring
      _ ≤ (j : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith
lemma QfF (P Q : ℝ) (hQ : 0 ≤ Q) :
    ((mrtPrimeBand P Q).card : ℝ) ≤ Q := by
  have hc : (mrtPrimeBand P Q).card ≤ (sievePrimesUpTo Q).card :=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card : ℝ) ≤ (sievePrimesUpTo Q).card by
    exact_mod_cast hc).trans (QgT Q hQ)
theorem Qfv : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (Qas (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
        C * Real.log P / Real.log Q + 2 * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := QfC
  obtain ⟨CM, _, hmass⟩ := Qbr.rough_scale
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), hmass,
    QcW 222 1 (by norm_num) (by norm_num)] with
      L hL hmass hboundary
  intro P Q hP hPQ hQmax A N _ hN
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  let r : ℕ := ⌈110 * Real.log L⌉₊
  have hrlo : 110 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 110 * Real.log L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hR : ((2 * r : ℕ) : ℝ) ≤ 222 * Real.log L := by
    push_cast
    nlinarith
  have hj : 220 * Real.log L ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hsub : mrtPrimeBand P Q ⊆
      sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))) :=
    sdiff_subset.trans (Qb9 hQmax)
  have hM : (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    calc
      _ ≤ ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (5 / 4 : ℝ) * Real.log L := hmass.2
      _ ≤ _ := by nlinarith
  have ht := Qfw _ L (2 * r + 1) hL1 hM hj
  have hb := hboundary Q ((mrtPrimeBand P Q).card : ℝ) N (2 * r) hQ0
    (Nat.cast_nonneg _) (QfF P Q hQ0) hQmax hR hN
  have hh := hband P Q hP hPQ A N r
  simp only [one_div] at hb hh ht
  linarith
theorem Qfu : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] (P Q : ι → ℝ),
      (∀ i, 2 ≤ P i) → (∀ i, P i ≤ Q i) →
      (∀ i, Q i ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (Qas (Fin N)).probability
        (fun j => ¬mrtTypical univ (fun i => mrtPrimeBand (P i) (Q i)) (A + j.val)) ≤
        C * ∑ i, Real.log (P i) / Real.log (Q i) +
          2 * Fintype.card ι * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := Qfv
  refine ⟨C, hC, ?_⟩
  filter_upwards [hband] with L hband
  intro ι _ P Q hP hPQ hQ A N _ hN
  calc
    _ ≤ ∑ i, (Qas (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (P i) (Q i)) (A + j.val)) :=
      Qfh _ _ _
    _ ≤ ∑ i, (C * Real.log (P i) / Real.log (Q i) + 2 * L ^ (-100 : ℝ)) :=
      sum_le_sum (fun i _ => hband (P i) (Q i) (hP i) (hPQ i) (hQ i) A N hN)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)
noncomputable def mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)
lemma Qfc (P Q : ℝ) (hP : 0 < P) : mrtBandLower P Q 1 = P := by
  simp [mrtBandLower, Real.exp_log hP]
lemma Qb2 (Q : ℝ) (hQ : 0 < Q) : mrtBandUpper Q 1 = Q := by
  simp [mrtBandUpper, Real.exp_log hQ]
lemma Qfo (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j) (hQ : 1 < Q) :
    Real.log (mrtBandLower P Q j) / Real.log (mrtBandUpper Q j) =
      (Real.log P / Real.log Q) / (j : ℝ) ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hq0 : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
  have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [mrtBandLower, mrtBandUpper, Real.log_exp]
  rw [pow_add, hpow]
  field_simp [hj0, hq0]
lemma QaV (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogQ : 1 ≤ Real.log Q) :
    2 ≤ mrtBandLower P Q j ∧ mrtBandLower P Q j ≤ mrtBandUpper Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := hp0.trans_le hPQ
  have hlp : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlpq : Real.log P ≤ Real.log Q := Real.log_le_log hp0 hPQ
  have hc : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (one_le_pow₀ hlogQ)
  constructor
  · calc
      2 ≤ P := hP
      _ = Real.exp (Real.log P) := (Real.exp_log hp0).symm
      _ ≤ mrtBandLower P Q j := by
        apply Real.exp_le_exp.mpr
        nlinarith
  · apply Real.exp_le_exp.mpr
    have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log P ≤
          (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log Q :=
        mul_le_mul_of_nonneg_left hlpq (by positivity)
      _ = (j : ℝ) ^ (4 * j) * Real.log Q ^ j := by rw [hpow]; ring
      _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
lemma Qb5 (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (mrtBandUpper Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [mrtBandUpper, Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]
lemma Qfq (P Q : ℝ) (J : ℕ) (hP : 1 ≤ P) (hQ : 1 < Q) :
    (∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) ≤ 2 * Real.log P / Real.log Q := by
  have hr : 0 ≤ Real.log P / Real.log Q := div_nonneg
    (Real.log_nonneg hP) (Real.log_pos hQ).le
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1))
  calc
    _ = (Real.log P / Real.log Q) * ∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [Qfo P Q j (mem_Icc.mp hj).1 hQ]
      ring
    _ ≤ (Real.log P / Real.log Q) * 2 := mul_le_mul_of_nonneg_left hs hr
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaO (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qfs {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q j) := by
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hi.trans hij
  have hbase : (i:ℝ)^(4*i+2) ≤ (j:ℝ)^(4*j+2) :=
    (pow_le_pow_left₀ hi0 (Nat.cast_le.mpr hij) _).trans
      (pow_le_pow_right₀ hj1 (by omega))
  simp only [mrtBandUpper,Real.log_exp]
  exact mul_le_mul hbase (pow_le_pow_right₀ hQ hij)
    (by positivity) (by positivity)
theorem QfA {Q B : ℝ} (hQ : 1 ≤ Real.log Q)
    (hB : Real.log Q ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧ Real.log (mrtBandUpper Q J) ≤ B ∧
      B < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ B := by
  have hB0 : 0 ≤ B := by linarith
  let S := (Icc 1 ⌊B⌋₊).filter (fun j => Real.log (mrtBandUpper Q j) ≤ B)
  have h1 : 1 ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨le_rfl,?_⟩,?_⟩
    · exact Nat.le_floor (by simpa using (show (1:ℝ) ≤ B by linarith))
    · simpa [mrtBandUpper] using hB
  let J := S.max' ⟨1,h1⟩
  have hJmem : J ∈ S := max'_mem S ⟨1,h1⟩
  have hJ : 1 ≤ J := (mem_Icc.mp (mem_filter.mp hJmem).1).1
  have hJB : Real.log (mrtBandUpper Q J) ≤ B := (mem_filter.mp hJmem).2
  refine ⟨J,hJ,hJB,?_,fun j hj =>
    (Qfs hQ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).trans hJB⟩
  by_contra hh
  have hnext : Real.log (mrtBandUpper Q (J+1)) ≤ B := le_of_not_gt hh
  have hnextB : J+1 ≤ ⌊B⌋₊ := Nat.le_floor
    ((Qb5 Q (J+1) (by omega) hQ).trans hnext)
  have hnextmem : J+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnextB⟩,hnext⟩
  have hh' : J+1 ≤ J := le_max' S (J+1) hnextmem
  omega
lemma QfD {P Q : ℝ}
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) {j : ℕ} (hj : 2 ≤ j) :
    Real.log (mrtBandUpper Q (j+1)) ≤ Real.log (mrtBandLower P Q j)^3 := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hindex : ((j+1:ℕ):ℝ)^(4*(j+1)+2) ≤ (j:ℝ)^(12*j) := by
    by_cases htwo : j=2
    · subst j
      norm_num
    have hj3 : 3 ≤ j := by omega
    have hj3R : (3:ℝ) ≤ j := by exact_mod_cast hj3
    have hsq : ((j+1:ℕ):ℝ) ≤ (j:ℝ)^2 := by push_cast; nlinarith
    calc
      _ ≤ ((j:ℝ)^2)^(4*(j+1)+2) := pow_le_pow_left₀ (by positivity) hsq _
      _ = (j:ℝ)^(2*(4*(j+1)+2)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hj1 (by omega)
  have hq : Real.log Q^(j+1) ≤ Real.log Q^(3*(j-1)) :=
    pow_le_pow_right₀ hQ (by omega)
  have hp : (1:ℝ) ≤ Real.log P^3 := one_le_pow₀ hP
  have he1 : 4*j*3=12*j := by omega
  have he2 : (j-1)*3=3*(j-1) := by omega
  simp only [mrtBandUpper,mrtBandLower,Real.log_exp,mul_pow,← pow_mul,he1,he2]
  exact (mul_le_mul hindex hq (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hp)
theorem QfB {P Q B K : ℝ}
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hB : Real.log Q ≤ B) (hK : K^3 ≤ B)
    (hfirst : K ≤ Real.log P ∨ Real.log (mrtBandUpper Q 2) ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧ K ≤ Real.log (mrtBandLower P Q J) ∧
      B < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ B := by
  obtain ⟨J,hJ,_,hnext,hall⟩ := QfA hQ hB
  refine ⟨J,hJ,?_,hnext,hall⟩
  by_cases hJ1 : J=1
  · subst J
    rcases hfirst with hp | hu
    · simpa [mrtBandLower] using hp
    · norm_num only at hnext
      linarith
  · have hJ2 : 2 ≤ J := by omega
    apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0)
      (show 0 ≤ Real.log (mrtBandLower P Q J) by
        simp only [mrtBandLower,Real.log_exp]
        positivity)
    exact hK.trans (hnext.le.trans (QfD hP hQ hJ2))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
lemma Qcw (α : ℝ) (n : ℕ) :
    Qaa α n = Qaa α 1 ^ n := by
  induction n with
  | zero => simp [Qaa]
  | succ n ih => rw [Qbv, ih, pow_succ]
lemma Qe2 {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  by_cases hab : a ≤ b
  · have he := congrArg norm (geom_sum_Ico_mul z hab)
    rw [norm_mul] at he
    have hnorm : ‖z ^ b - z ^ a‖ ≤ 2 := by
      simpa only [norm_pow, hz, one_pow, one_add_one_eq_two] using norm_sub_le (z ^ b) (z ^ a)
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))).mpr (he.trans_le hnorm)
  · simp [Ico_eq_empty_of_le (le_of_not_ge hab)]
    positivity
noncomputable def Qad (L α : ℝ) : ℝ :=
  if Qaa α 1 = 1 then L
  else min L (2 / ‖Qaa α 1 - 1‖)
lemma Qd9 (α : ℝ) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, Qaa α n‖ ≤
      Qad ((b - a : ℕ) : ℝ) α := by
  have htriv : ‖∑ n ∈ Ico a b, Qaa α n‖ ≤ ((b - a : ℕ) : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [QaP, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact le_rfl
  unfold Qad
  split_ifs with hz
  · exact htriv
  · apply le_min htriv
    have h := Qe2 (QaP α 1) hz a b
    have he : (∑ n ∈ Ico a b, Qaa α n) =
        ∑ n ∈ Ico a b, Qaa α 1 ^ n :=
      sum_congr rfl (fun n _ => Qcw α n)
    rw [← he] at h
    exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
lemma Qex (α : ℝ) :
    4 * ‖(α : UnitAddCircle)‖ ≤ ‖Qaa α 1 - 1‖ := by
  let δ := α - (round α : ℝ)
  have hδ : |δ| ≤ 1 / 2 := by
    simpa only [UnitAddCircle.norm_eq, abs_one] using
      (AddCircle.norm_le_half_period (1 : ℝ) (by norm_num) (x := (α : UnitAddCircle)))
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * δ) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  have hs : |Real.sin (Real.pi * δ)| = |Real.sin (Real.pi * α)| := by
    rw [show Real.pi * δ = Real.pi * α - (round α : ℝ) * Real.pi by dsimp [δ]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  have hn : ‖Qaa α 1 - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
    have he : Qaa α 1 = Complex.exp (Complex.I * ((2 * Real.pi * α : ℝ) : ℂ)) := by
      simp only [Qaa, Nat.cast_one, mul_one]
      rw [mul_comm]
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * α / 2 = Real.pi * α by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hn, ← hs, UnitAddCircle.norm_eq]
  have hδπ : |Real.pi * δ| = Real.pi * |δ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [hδπ] at hsin
  have he : (2 / Real.pi) * (Real.pi * |δ|) = 2 * |δ| := by field_simp
  rw [he] at hsin
  change 4 * |δ| ≤ 2 * |Real.sin (Real.pi * δ)|
  linarith
lemma Qea {α L : ℝ} (hα : 0 < ‖(α : UnitAddCircle)‖) :
    Qad L α ≤ min L (1 / (2 * ‖(α : UnitAddCircle)‖)) := by
  have hgap := Qex α
  have hn : 0 < ‖Qaa α 1 - 1‖ := by linarith
  have hz : Qaa α 1 ≠ 1 := by
    intro he
    simp only [he, sub_self, norm_zero] at hn
    linarith
  unfold Qad
  rw [if_neg hz]
  apply min_le_min_left
  apply (div_le_div_iff₀ hn (by positivity : 0 < 2 * ‖(α : UnitAddCircle)‖)).mpr
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbS (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x (0 : ℤ)
lemma QeI {a q : ℤ} (hq : 0 < q) (hqa : ¬q ∣ a) :
    1 / (q : ℝ) ≤ ‖(((a : ℝ) / (q : ℝ)) : UnitAddCircle)‖ := by
  let j := round ((a : ℝ) / (q : ℝ))
  have hz : a - j * q ≠ 0 := by
    intro he
    apply hqa
    refine ⟨j, ?_⟩
    have hh : a = j * q := sub_eq_zero.mp he
    simpa only [mul_comm] using hh
  have hb : (1 : ℝ) ≤ |(a : ℝ) - (j : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hz
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [UnitAddCircle.norm_eq]
  have he : |(a : ℝ) / (q : ℝ) - (j : ℝ)| = |(a : ℝ) - (j : ℝ) * q| / (q : ℝ) := by
    calc
      _ = |((a : ℝ) - (j : ℝ) * q) / (q : ℝ)| := by congr 1; field_simp
      _ = _ := by rw [abs_div, abs_of_pos hqr]
  change 1 / (q : ℝ) ≤ |(a : ℝ) / (q : ℝ) - (j : ℝ)|
  rw [he]
  exact div_le_div_of_nonneg_right hb hqr.le
lemma Qev {a q : ℤ} {x : ℝ} (hq : 0 < q) (hqa : ¬q ∣ a)
    (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ))) :
    1 / (2 * (q : ℝ)) ≤ ‖(x : UnitAddCircle)‖ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrat := QeI hq hqa
  have herr := (QbS (x - (a : ℝ) / (q : ℝ))).trans hx
  rw [AddCircle.coe_sub] at herr
  have ht := norm_le_norm_add_norm_sub (x : UnitAddCircle) (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  have he : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
  rw [he] at hrat
  linarith
lemma Qei {α : ℝ} {a q k : ℤ} (hq : 0 < q)
    (hqak : ¬q ∣ a * k) (hk : |(k : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ ‖(((k : ℝ) * α : ℝ) : UnitAddCircle)‖ := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  apply Qev hq hqak
  calc
    |(k : ℝ) * α - ((a * k : ℤ) : ℝ) / (q : ℝ)| =
        |(k : ℝ)| * |α - (a : ℝ) / (q : ℝ)| := by
      rw [← abs_mul]
      congr 1
      push_cast
      ring
    _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
      mul_le_mul hk happrox (abs_nonneg _) (by positivity)
    _ = 1 / (2 * (q : ℝ)) := by field_simp
lemma Qer {α : ℝ} {a q m n : ℤ} (hq : 0 < q)
    (hcop : IsCoprime q a) (hmn : m ≠ n)
    (hshort : |((m - n : ℤ) : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ dist (((m : ℝ) * α : ℝ) : UnitAddCircle)
      (((n : ℝ) * α : ℝ) : UnitAddCircle) := by
  have hk : m - n ≠ 0 := sub_ne_zero.mpr hmn
  have hnot : ¬q ∣ a * (m - n) := by
    intro hh
    have hd := hcop.dvd_of_dvd_mul_left hh
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hk
    have hlei : |q| ≤ |m - n| := by
      rw [← Int.natCast_natAbs q, ← Int.natCast_natAbs (m - n)]
      exact_mod_cast hle
    rw [abs_of_pos hq] at hlei
    have hler : (q : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast hlei
    linarith
  have h := Qei hq hnot hshort happrox
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  convert! h using 1
  congr 2
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbX {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ x i ∧ x i < b + δ)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS, hix⟩ := mem_filter.mp hi
  obtain ⟨hjS, hjx⟩ := mem_filter.mp hj
  by_contra hij
  have hh := hsep i hiS j hjS hij
  have habs : |x i - x j| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
lemma QdH {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b + δ)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b + δ)
  have hP : P.card ≤ 1 := QbX S x δ b hsep
  have hQ : Q.card ≤ 1 := by
    apply QbX S (fun i => -x i) δ b
    intro i hi j hj hij
    simpa only [neg_sub_neg, abs_sub_comm] using hsep i hi j hj hij
  have hsub : S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hiS, hix⟩ := mem_filter.mp hi
    by_cases hx : 0 ≤ x i
    · apply mem_union_left
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hx] using hix⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_neg (lt_of_not_ge hx)] using hix⟩
  have hu := (card_le_card hsub).trans (card_union_le P Q)
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qfn (Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hlogQ : 1 ≤ Real.log Q)
    (hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) :
    (J : ℝ) ≤ L := by
  by_cases hJ : J = 0
  · simp [hJ, le_trans zero_le_one hL]
  have hJ1 : 1 ≤ J := by omega
  calc
    (J : ℝ) ≤ Real.log (mrtBandUpper Q J) :=
      Qb5 Q J hJ1 hlogQ
    _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
      Real.log_le_log (Real.exp_pos _)
        (hmax J (mem_Icc.mpr ⟨hJ1, le_rfl⟩))
    _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
    _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
lemma Qfr (P Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hP : 2 ≤ P) (hQ : 1 < Q) (hlogQ : Real.log Q ≤ L) (hJ : (J : ℝ) ≤ L) :
    2 * J * L ^ (-100 : ℝ) ≤ 4 * Real.log P / Real.log Q := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlP : (1 / 2 : ℝ) ≤ Real.log P := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hmono := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hP
    norm_num at hh
    linarith
  have hp : L ^ (-100 : ℝ) ≤ (L ^ 2)⁻¹ := by
    calc
      _ ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := by rw [Real.rpow_neg hLp.le, Real.rpow_two]
  calc
    _ ≤ 2 * L * (L ^ 2)⁻¹ := by gcongr
    _ = 2 / L := by field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ hLp (Real.log_pos hQ)).mpr
      nlinarith
theorem Qf3 : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (Qas (Fin N)).probability
        (fun n => ¬mrtTypical univ
          (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} =>
            mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) (A + n.val)) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC, hfamily⟩ := Qfu
  refine ⟨2 * C + 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hfamily] with L hL hfamily
  intro P Q J hP hPQ hlogQ hmax A N _ hN
  have hQ : 1 < Q := lt_of_lt_of_le (by norm_num) (hP.trans hPQ)
  let ι := {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)}
  have hh := hfamily ι (fun j => mrtBandLower P Q j) (fun j => mrtBandUpper Q j)
    (fun j => (QaV P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).1)
    (fun j => (QaV P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).2)
    (fun j => hmax j j.property) A N hN
  have hcard : Fintype.card ι = J := by simp [ι]
  have hsum : (∑ j : ι, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) =
      ∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j) := by
    exact (sum_subtype (p := fun j : ℕ => j ∈ Icc 1 J) (Icc 1 J)
      (fun _ => Iff.rfl) (fun j => Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j))).symm
  rw [hcard, hsum] at hh
  have hmain := Qfq P Q J (by linarith) hQ
  have hcount := Qfn Q L J hL hlogQ hmax
  by_cases hJ : J = 0
  · have hnonneg : 0 ≤ (2 * C + 4) * Real.log P / Real.log Q := by
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith))) (Real.log_pos hQ).le
    exact hh.trans (by simpa [hJ] using hnonneg)
  have hQmax : Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    have hx := hmax 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rwa [Qb2 Q (by linarith)] at hx
  have hlogmax : Real.log Q ≤ L := by
    calc
      _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
        Real.log_le_log (by linarith) hQmax
      _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
      _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
  have herr := Qfr P Q L J hL hP hQ hlogmax hcount
  have hscaled := mul_le_mul_of_nonneg_left hmain hC.le
  convert! hh.trans (add_le_add hscaled herr) using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb4 (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q j < mrtBandLower P Q (j + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hpow : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  apply Real.exp_lt_exp.mpr
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogQ.le j)
  have hp : 0 < (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by positivity
  nlinarith
lemma Qfp (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((QaV P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (Qb4 P Q k (hi.trans hk) hP hPQ hlogP).le)
lemma mrt_band_gap (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j :=
  (Qb4 P Q i hi hP hPQ hlogP).trans_le
    (Qfp P Q (i + 1) j (by omega) (by omega) hP hPQ hlogP)
theorem Qfm (P Q : ℝ) (J : ℕ)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Set.univ : Set {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)})
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := mem_Icc.mp i.property
  have hj := mem_Icc.mp j.property
  have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  have hip := Qa6
    ((QaV P Q i hi.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpi
  have hjp := Qa6
    ((QaV P Q j hj.1 hP hPQ hlogQ).1.trans' (by norm_num))
    (Real.exp_pos _).le hpj
  change mrtBandLower P Q i < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q i at hip
  change mrtBandLower P Q j < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q j at hjp
  rcases lt_or_gt_of_ne hn with hij' | hji'
  · have hgap := mrt_band_gap P Q i j hi.1 hij' hP hPQ hlogP
    linarith
  · have hgap := mrt_band_gap P Q j i hj.1 hji' hP hPQ hlogP
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma Qft {L : ℝ} (hL : 1 ≤ L) :
    Real.sqrt L ≤ L^(99/100:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgO (f g : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortWindowSum (fun n => f n - g n) D α v =
      shortWindowSum f D α v - shortWindowSum g D α v := by
  simp only [shortWindowSum, sub_mul, sum_sub_distrib]
lemma Qge (f : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖shortWindowSum f D α v‖ ≤ ∑ m ∈ range D, ‖f (v + m + 1)‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, QaP, mul_one, le_refl]
lemma Qh1 (f g : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) (hfg : ∀ n, 0 < n → ‖f n - g n‖ ≤ e n)
    (D Y : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortWindowSum f D α v - shortWindowSum g D α v‖) ≤
      (D : ℝ) * ∑ n ∈ range (Y + D), e (n + 1) := by
  calc
    _ ≤ ∑ v ∈ range Y, ∑ m ∈ range D, e (v + m + 1) := by
      apply sum_le_sum
      intro v _
      rw [← QgO]
      exact (Qge _ _ _ _).trans
        (sum_le_sum (fun m _ => hfg _ (by omega)))
    _ = ∑ m ∈ range D, ∑ v ∈ range Y, e (v + m + 1) := sum_comm
    _ ≤ ∑ _m ∈ range D, ∑ n ∈ range (Y + D), e (n + 1) := by
      apply sum_le_sum
      intro m hm
      apply sum_le_sum_of_injOn (fun v => v + m)
      · intro v _ w _ h
        change v + m = w + m at h
        omega
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        simp only [mem_range] at hm hv ⊢
        omega
      · intro v _
        exact le_rfl
      · intro n _ _
        exact he _
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeZ {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖F n - Qah J P F n‖ ≤
      if ¬mrtTypical J P n then (1 : ℝ) else 0 := by
  unfold Qah
  by_cases h : mrtTypical J P n
  · simp [h]
  · simpa [h] using hF n hn
lemma QeV {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) :
    Qal F X H α ≤
      Qal (Qah J P F) X H α +
        (H : ℝ) * ∑ n ∈ range (X + H),
          if ¬mrtTypical J P (n + 1) then (1 : ℝ) else 0 := by
  have herr := Qh1 F (Qah J P F)
    (fun n => if ¬mrtTypical J P n then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> positivity)
    (fun n hn => QeZ J P F hF hn) H X α
  simp only [Qa9, Qgd]
  calc
    _ ≤ ∑ v ∈ range X,
        (‖shortWindowSum (Qah J P F) H α v‖ +
          ‖shortWindowSum F H α v -
            shortWindowSum (Qah J P F) H α v‖) := by
      apply sum_le_sum
      intro v _
      calc
        _ = ‖shortWindowSum (Qah J P F) H α v +
            (shortWindowSum F H α v -
              shortWindowSum (Qah J P F) H α v)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl herr
lemma QeU {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (N : ℕ) [NeZero N] :
    (∑ n ∈ range N, if ¬mrtTypical J P (n + 1) then (1 : ℝ) else 0) =
      (N : ℝ) * (Qas (Fin N)).probability
        (fun n => ¬mrtTypical J P (1 + n.val)) := by
  unfold FiniteLaw.probability FiniteLaw.average Qas
  dsimp only
  rw [← mul_sum, Fintype.card_fin, ← mul_assoc]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mul_one_div_cancel hN, one_mul]
  symm
  apply sum_bij (fun n _ => n.val)
  · intro n _
    exact mem_range.mpr n.isLt
  · intro n _ m _ he
    exact Fin.ext he
  · intro n hn
    exact ⟨⟨n, mem_range.mp hn⟩, mem_univ _, rfl⟩
  · intro n _
    simp only [Nat.add_comm 1]
theorem QeJ {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) [NeZero (X + H)] (α δ : ℝ)
    (hdensity : (Qas (Fin (X + H))).probability
      (fun n => ¬mrtTypical J P (1 + n.val)) ≤ δ) :
    Qal F X H α ≤
      Qal (Qah J P F) X H α +
        (H : ℝ) * (X + H) * δ := by
  apply (QeV J P F hF X H α).trans
  rw [QeU]
  apply add_le_add le_rfl
  calc
    _ ≤ (H : ℝ) * ((X + H : ℕ) * δ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg _)) (Nat.cast_nonneg H)
    _ = _ := by push_cast; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def Qar (L H M : ℝ) : ℝ :=
  min ((Real.log H)^5) (min (L^(1/125:ℝ)) (Real.exp (M/3)))
lemma Qa4 {L H M : ℝ} (hL : 1 ≤ L)
    (hH : 1 ≤ Real.log H) (hM : 0 ≤ M) :
    1 ≤ Qar L H M ∧
      Qar L H M ≤ (Real.log H)^5 ∧
      Qar L H M ≤ L^(1/125:ℝ) ∧
      Qar L H M ≤ Real.exp (M/3) := by
  exact ⟨le_min (one_le_pow₀ hH) (le_min
    (Real.one_le_rpow hL (by norm_num)) (Real.one_le_exp (by positivity))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
noncomputable def Qaj (W : ℝ) : ℝ :=
  (1+Real.log W)*W^(-1/5:ℝ)
lemma QdF {H : ℝ} (hH : 1 ≤ Real.log H)
    (hHH : 1 ≤ Real.log (Real.log H)) :
    Qaj ((Real.log H)^5) ≤ 6*Real.log (Real.log H)/Real.log H := by
  have hL : 0 < Real.log H := by linarith
  have hp : ((Real.log H)^5)^(-1/5:ℝ) = (Real.log H)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le]
    norm_num [Real.rpow_neg_one]
  unfold Qaj
  rw [hp,Real.log_pow]
  rw [mul_inv_le_iff₀ hL]
  field_simp
  norm_num
  linarith
lemma QdB {M : ℝ} (hM : 0 ≤ M) :
    Qaj (Real.exp (M/3)) ≤ 21*Real.exp (-M/20) := by
  have hh := Real.add_one_le_exp (M/60)
  have hcoef : 1+M/3 ≤ 21*Real.exp (M/60) := by
    have he : 1 ≤ Real.exp (M/60) := Real.one_le_exp (by positivity)
    linarith
  unfold Qaj
  rw [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  calc
    _ ≤ (21*Real.exp (M/60))*Real.exp (M/3*(-1/5)) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
lemma QdE :
    ∀ᶠ L : ℝ in atTop,
      Qaj (L^(1/125:ℝ)) ≤ L^(-1/700:ℝ) := by
  have hh := (isLittleO_log_rpow_atTop (show (0:ℝ)<3/17500 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hg := (tendsto_rpow_atTop (show (0:ℝ)<3/17500 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hh,hg,eventually_ge_atTop (1:ℝ)] with L hh hg hL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hh
  have hp : (L^(1/125:ℝ))^(-1/5:ℝ)=L^(-1/625:ℝ) := by
    rw [← Real.rpow_mul hL0.le]
    norm_num
  unfold Qaj
  rw [Real.log_rpow hL0,hp]
  calc
    _ ≤ L^(3/17500:ℝ)*L^(-1/625:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
      nlinarith [Real.log_nonneg hL]
    _ = _ := by rw [← Real.rpow_add hL0]; norm_num
lemma QbQ {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Qaj (min a b) ≤ Qaj a+Qaj b := by
  have hfa : 0 ≤ Qaj a :=
    mul_nonneg (by linarith [Real.log_nonneg ha]) (Real.rpow_nonneg (by linarith) _)
  have hfb : 0 ≤ Qaj b :=
    mul_nonneg (by linarith [Real.log_nonneg hb]) (Real.rpow_nonneg (by linarith) _)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right hfb
  · rw [min_eq_right hba]
    exact le_add_of_nonneg_left hfa
lemma Qbe :
    ∀ᶠ L : ℝ in atTop, ∀ H M : ℝ, 1 ≤ Real.log H →
      1 ≤ Real.log (Real.log H) → 0 ≤ M →
      Qaj (Qar L H M) ≤
        6*Real.log (Real.log H)/Real.log H + L^(-1/700:ℝ)+21*Real.exp (-M/20) := by
  filter_upwards [QdE,eventually_ge_atTop (1:ℝ)] with L houter hL
  intro H M hH hHH hM
  have ha : 1 ≤ (Real.log H)^5 := one_le_pow₀ hH
  have hb : 1 ≤ L^(1/125:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hc : 1 ≤ Real.exp (M/3) := Real.one_le_exp (by positivity)
  have hi := QbQ hb hc
  have hj := QbQ ha (le_min hb hc)
  change Qaj (Qar L H M) ≤ _ at hj
  linarith [QdF hH hHH,QdB hM]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbZ (F : ℕ → ℂ) (hF : OneBounded F)
    (H k : ℕ) (α : ℝ) : ‖Qac F H α k‖ ≤ H := by
  rw [QaL]
  calc
    _ ≤ ∑ n ∈ Icc (k + 1) (k + H), ‖F n * Qaa α n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k + 1) (k + H), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, QaP, mul_one]
      exact hF n (by have hh := (mem_Icc.mp hn).1; omega)
    _ = H := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      congr 1
      omega
lemma QeN (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) : Qal F X H α ≤ (X : ℝ) * H := by
  rw [Qa9]
  calc
    _ ≤ ∑ _k ∈ range X, (H : ℝ) :=
      sum_le_sum (fun k _ => QbZ F hF H k α)
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qbj (A B H k l m : ℕ) (hA : 0 < A)
    (hB : B ≤ 2 * A) (hk : k < A * m ∧ A * m ≤ k + H)
    (hl : l < B * m ∧ B * m ≤ l + H) :
    (B * k) / A - H ≤ l ∧ l ≤ (B * k) / A + 2 * H := by
  let c := (B * k) / A
  have hlo : A * c ≤ B * k := Nat.mul_div_le _ _
  have hhi : B * k < A * (c + 1) := Nat.lt_mul_div_succ _ hA
  have hlow : c ≤ B * m := by
    by_cases hB0 : B = 0
    · simp [c, hB0]
    · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
      have hmul : A * c < A * (B * m) := by nlinarith [hk.1]
      exact (Nat.le_of_lt ((Nat.mul_lt_mul_left hA).mp hmul))
  constructor
  · change c - H ≤ l
    omega
  · change l ≤ c + 2 * H
    have hmul₁ : A * l < A * (B * m) := Nat.mul_lt_mul_of_pos_left hl.1 hA
    have hmul₂ : A * (B * m) ≤ B * k + B * H := by
      nlinarith [hk.2]
    have hmul₃ : B * H ≤ 2 * A * H := Nat.mul_le_mul_right H hB
    have hmul : A * l < A * (c + 2 * H + 1) := by nlinarith
    have := (Nat.mul_lt_mul_left hA).mp hmul
    omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qaf (M A k H : ℕ) : Finset ℕ :=
  Ico (k / A + 1) (min M ((k + H) / A + 1))
lemma QaK (M A k H m : ℕ) (hA : 0 < A) :
    m ∈ Qaf M A k H ↔
      m < M ∧ k < A * m ∧ A * m ≤ k + H := by
  unfold Qaf
  rw [mem_Ico, lt_min_iff]
  have hlow : k / A < m ↔ k < A * m := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hA : k / A < m ↔ k < m * A)
  have hhigh : m ≤ (k + H) / A ↔ A * m ≤ k + H := by
    simpa only [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le hA : m ≤ (k + H) / A ↔ m * A ≤ k + H)
  omega
lemma Qef (A k H a b : ℕ) (hA : 0 < A)
    (hwindow : ∀ m ∈ Ico a b, k < A * m ∧ A * m ≤ k + H) :
    ((b - a : ℕ) : ℝ) ≤ (H : ℝ) / A + 1 := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  by_cases hab : a < b
  · have ha := (hwindow a (mem_Ico.mpr ⟨le_rfl, hab⟩)).1
    have hb := (hwindow (b - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2
    have haR : (k : ℝ) < (A : ℝ) * a := by exact_mod_cast ha
    have hbR : (A : ℝ) * (b - 1 : ℕ) ≤ (k : ℝ) + H := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hbR
    rw [Nat.cast_sub (by omega : a ≤ b)]
    rw [show (H : ℝ) / A + 1 = ((H : ℝ) + A) / A by field_simp [hA0.ne']]
    apply (le_div_iff₀ hA0).mpr
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ a), Nat.cast_zero]
    positivity
lemma QbW {L V : ℝ} (h : L ≤ V) (α : ℝ) :
    Qad L α ≤ Qad V α := by
  unfold Qad
  split_ifs
  · exact h
  · exact min_le_min h le_rfl
lemma Qed (A k H a b : ℕ) (hA : 0 < A)
    (hwindow : ∀ m ∈ Ico a b, k < A * m ∧ A * m ≤ k + H) (α : ℝ) :
    ‖∑ m ∈ Ico a b, Qaa α m‖ ≤
      Qad ((H : ℝ) / A + 1) α :=
  (Qd9 α a b).trans
    (QbW (Qef A k H a b hA hwindow) α)
lemma Qd4 (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (α : ℝ) :
    ‖∑ m ∈ (Qaf M A k H ∩ Qaf M B l H) ∩
        (Qaf M C r H ∩ Qaf M D s H),
      Qaa α m‖ ≤ Qad ((H : ℝ) / A + 1) α := by
  unfold Qaf
  rw [Ico_inter_Ico, Ico_inter_Ico, Ico_inter_Ico]
  apply Qed A k H _ _ hA
  intro m hm
  have hm' := mem_Ico.mp hm
  have hlow : k / A + 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm'.1
  have hhigh : m < (k + H) / A + 1 :=
    lt_of_lt_of_le hm'.2 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hmlow : k < A * m := by
    have hh : k / A < m := by omega
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hA).mp hh
  have hmhigh : A * m ≤ k + H := by
    have hh : m ≤ (k + H) / A := by omega
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hA).mp hh
  exact ⟨hmlow, hmhigh⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped ComplexConjugate
lemma Qd7 (z : ℂ) :
    ‖z‖ ^ 4 = (z * z * conj z * conj z).re := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring
lemma Qd8 {ι : Type*} (P : Finset ι) (f : ι → ℂ) :
    ‖∑ p ∈ P, f p‖ ^ 4 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (f p₁ * f p₂ * conj (f p₃) * conj (f p₄)).re := by
  have h₂ : (∑ p ∈ P, f p) * (∑ p ∈ P, f p) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, f p₁ * f p₂ := sum_mul_sum _ _ _ _
  have h₃ : (∑ p ∈ P, f p) * (∑ p ∈ P, f p) * conj (∑ p ∈ P, f p) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, f p₁ * f p₂ * conj (f p₃) := by
    rw [h₂, map_sum]
    simp only [sum_mul]
    simp only [mul_sum]
  rw [Qd7, h₃, map_sum]
  simp only [sum_mul]
  simp only [mul_sum, Complex.re_sum]
lemma Qd6 {ι : Type*} (P : Finset ι)
    (S : Finset ℕ) (f : ι → ℕ → ℂ) :
    (∑ m ∈ S, ‖∑ p ∈ P, f p m‖ ^ 4) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (∑ m ∈ S, f p₁ m * f p₂ m * conj (f p₃ m) * conj (f p₄ m)).re := by
  simp_rw [Qd8]
  rw [sum_comm]
  apply sum_congr rfl
  intro p₁ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₂ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₃ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₄ _
  rw [Complex.re_sum]
lemma Qd5 {ι : Type*} (P : Finset ι)
    (S : Finset ℕ) (f : ι → ℕ → ℂ) :
    (∑ m ∈ S, ‖∑ p ∈ P, f p m‖ ^ 4) ≤
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        ‖∑ m ∈ S, f p₁ m * f p₂ m * conj (f p₃ m) * conj (f p₄ m)‖ := by
  rw [Qd6]
  repeat' apply sum_le_sum fun _ _ => ?_
  exact Complex.re_le_norm _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped ComplexConjugate
lemma Qew (α x₁ x₂ x₃ x₄ : ℝ) (m : ℕ) :
    Qaa (α * x₁) m * Qaa (α * x₂) m *
      conj (Qaa (α * x₃) m) * conj (Qaa (α * x₄) m) =
      Qaa (α * (x₁ + x₂ - x₃ - x₄)) m := by
  simp only [Qaa, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
noncomputable def Qag (M A k H : ℕ) (z : ℂ) (β : ℝ) (m : ℕ) : ℂ :=
  if m ∈ Qaf M A k H then z * Qaa β m else 0
lemma Qb1 (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ : ℝ) :
    (∑ m ∈ range M,
      Qag M A k H z₁ β₁ m * Qag M B l H z₂ β₂ m *
        conj (Qag M C r H z₃ β₃ m) *
        conj (Qag M D s H z₄ β₄ m)) =
      (z₁ * z₂ * conj z₃ * conj z₄) *
        ∑ m ∈ (Qaf M A k H ∩ Qaf M B l H) ∩
          (Qaf M C r H ∩ Qaf M D s H),
          Qaa (β₁ + β₂ - β₃ - β₄) m := by
  let S := (Qaf M A k H ∩ Qaf M B l H) ∩
    (Qaf M C r H ∩ Qaf M D s H)
  let z := z₁ * z₂ * conj z₃ * conj z₄
  have hphase (m : ℕ) :
      Qaa β₁ m * Qaa β₂ m *
        conj (Qaa β₃ m) * conj (Qaa β₄ m) =
      Qaa (β₁ + β₂ - β₃ - β₄) m := by
    simpa only [one_mul] using Qew 1 β₁ β₂ β₃ β₄ m
  have he (m : ℕ) :
      Qag M A k H z₁ β₁ m * Qag M B l H z₂ β₂ m *
        conj (Qag M C r H z₃ β₃ m) *
        conj (Qag M D s H z₄ β₄ m) =
      if m ∈ S then z * Qaa (β₁ + β₂ - β₃ - β₄) m else 0 := by
    by_cases ha : m ∈ Qaf M A k H
    · by_cases hb : m ∈ Qaf M B l H
      · by_cases hc : m ∈ Qaf M C r H
        · by_cases hd : m ∈ Qaf M D s H
          · simp only [Qag, ha, hb, hc, hd, ite_true, S, mem_inter,
              and_self, map_mul, z]
            rw [← hphase]
            ring
          · simp [Qag, S, ha, hb, hc, hd]
        · simp [Qag, S, ha, hb, hc]
      · simp [Qag, S, ha, hb]
    · simp [Qag, S, ha]
  have hsub : S ⊆ range M := by
    intro m hm
    exact mem_range.mpr ((QaK M A k H m hA).mp
      (mem_inter.mp (mem_inter.mp hm).1).1).1
  have hfilt : (range M).filter (fun m => m ∈ S) = S := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right, fun hm => ⟨hsub hm, hm⟩⟩
  simp_rw [he]
  rw [← sum_filter, hfilt, mul_sum]
lemma Qe9 (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ V : ℝ)
    (hz : ‖z₁ * z₂ * conj z₃ * conj z₄‖ ≤ 1)
    (hV : (H : ℝ) / A + 1 ≤ V) :
    ‖∑ m ∈ range M,
      Qag M A k H z₁ β₁ m * Qag M B l H z₂ β₂ m *
        conj (Qag M C r H z₃ β₃ m) *
        conj (Qag M D s H z₄ β₄ m)‖ ≤
      Qad V (β₁ + β₂ - β₃ - β₄) := by
  rw [Qb1 M A B C D k l r s H hA, norm_mul]
  calc
    _ ≤ 1 * ‖∑ m ∈ (Qaf M A k H ∩ Qaf M B l H) ∩
        (Qaf M C r H ∩ Qaf M D s H),
        Qaa (β₁ + β₂ - β₃ - β₄) m‖ :=
      mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact (Qd4 M A B C D k l r s H hA _).trans
        (QbW hV _)
lemma Qfa (M A B C D k l r s H : ℕ)
    (hA : 0 < A) (z₁ z₂ z₃ z₄ : ℂ) (β₁ β₂ β₃ β₄ V : ℝ)
    (hz : ‖z₁ * z₂ * conj z₃ * conj z₄‖ ≤ 1)
    (hV : (H : ℝ) / A + 1 ≤ V) :
    ‖∑ m ∈ range M,
      Qag M A k H z₁ β₁ m * Qag M B l H z₂ β₂ m *
        conj (Qag M C r H z₃ β₃ m) *
        conj (Qag M D s H z₄ β₄ m)‖ ≤
      if ((Qaf M A k H ∩ Qaf M B l H) ∩
          (Qaf M C r H ∩ Qaf M D s H)).Nonempty
      then Qad V (β₁ + β₂ - β₃ - β₄) else 0 := by
  split_ifs with hs
  · exact Qe9 M A B C D k l r s H hA
      z₁ z₂ z₃ z₄ β₁ β₂ β₃ β₄ V hz hV
  · have hempty := not_nonempty_iff_eq_empty.mp hs
    rw [Qb1 M A B C D k l r s H hA, hempty]
    simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbk (c H : ℕ) :
    (Icc (c - H) (c + 2 * H)).card ≤ 3 * H + 1 := by
  rw [Nat.card_Icc]
  omega
theorem Qeo (X H A B C D : ℕ) (hA : 0 < A)
    (hB : B ≤ 2 * A) (hC : C ≤ 2 * A) (hD : D ≤ 2 * A)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ v ∈ T, v.1.1 < X ∧ ∃ m : ℕ,
      (v.1.1 < A * m ∧ A * m ≤ v.1.1 + H) ∧
      (v.1.2 < B * m ∧ B * m ≤ v.1.2 + H) ∧
      (v.2.1 < C * m ∧ C * m ≤ v.2.1 + H) ∧
      (v.2.2 < D * m ∧ D * m ≤ v.2.2 + H)) :
    T.card ≤ X * (3 * H + 1) ^ 3 := by
  let box := fun k =>
    ({k} ×ˢ Icc ((B * k) / A - H) ((B * k) / A + 2 * H)) ×ˢ
      (Icc ((C * k) / A - H) ((C * k) / A + 2 * H) ×ˢ
        Icc ((D * k) / A - H) ((D * k) / A + 2 * H))
  have hsub : T ⊆ (range X).biUnion box := by
    rintro ⟨⟨k, l⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hkX, m, hk, hl, hr, hs⟩ := hT _ hv
    apply mem_biUnion.mpr
    refine ⟨k, mem_range.mpr hkX, ?_⟩
    dsimp [box]
    simp only [mem_product, mem_singleton, mem_Icc]
    exact ⟨⟨True.intro, Qbj A B H k l m hA hB hk hl⟩,
      Qbj A C H k r m hA hC hk hr,
      Qbj A D H k s m hA hD hk hs⟩
  have hbox (k : ℕ) : (box k).card ≤ (3 * H + 1) ^ 3 := by
    dsimp [box]
    simp only [card_product, card_singleton, one_mul]
    have h₁ := Qbk ((B * k) / A) H
    have h₂ := Qbk ((C * k) / A) H
    have h₃ := Qbk ((D * k) / A) H
    calc
      _ ≤ (3 * H + 1) * ((3 * H + 1) * (3 * H + 1)) :=
        Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
      _ = _ := by ring
  calc
    T.card ≤ ((range X).biUnion box).card := card_le_card hsub
    _ ≤ ∑ k ∈ range X, (box k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range X, (3 * H + 1) ^ 3 := sum_le_sum (fun k _ => hbox k)
    _ = X * (3 * H + 1) ^ 3 := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped ComplexConjugate
lemma Qbi {L : ℝ} (hL : 0 ≤ L) (α : ℝ) :
    0 ≤ Qad L α := by
  unfold Qad
  split_ifs
  · exact hL
  · exact le_min hL (by positivity)
lemma QdV (α : ℝ) (n : ℕ) :
    Qaa (-α) n = conj (Qaa α n) := by
  simp only [Qaa, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring
lemma Qec (L α : ℝ) :
    Qad L (-α) = Qad L α := by
  have hc : conj (Qaa α 1) = 1 ↔ Qaa α 1 = 1 := by
    constructor
    · intro h
      have he := congrArg conj h
      simpa only [map_one, conj_conj] using he
    · intro h
      rw [h, map_one]
  unfold Qad
  rw [QdV]
  by_cases h : Qaa α 1 = 1
  · rw [if_pos (hc.mpr h), if_pos h]
  · rw [if_neg ((not_congr hc).mpr h), if_neg h]
    have he : conj (Qaa α 1) - 1 = conj (Qaa α 1 - 1) := by
      rw [map_sub, map_one]
    rw [he, norm_conj]
lemma Qeb (L α : ℝ) (n : ℤ) :
    Qad L ((n.natAbs : ℝ) * α) =
      Qad L ((n : ℝ) * α) := by
  have he : (n.natAbs : ℝ) = |(n : ℝ)| := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
    simpa only [Int.cast_natCast, Int.cast_abs] using h
  rw [he]
  by_cases hn : (0 : ℝ) ≤ n
  · rw [abs_of_nonneg hn]
  · rw [abs_of_neg (lt_of_not_ge hn), neg_mul, Qec]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma Qen (X M A B C D H : ℕ) (hA : 0 < A)
    (hB0 : 0 < B) (hC0 : 0 < C) (hD0 : 0 < D)
    (hB : B ≤ 2 * A) (hC : C ≤ 2 * A) (hD : D ≤ 2 * A)
    (z₁ z₂ z₃ z₄ : ℕ → ℂ) (hz₁ : ∀ k, ‖z₁ k‖ ≤ 1) (hz₂ : ∀ k, ‖z₂ k‖ ≤ 1)
    (hz₃ : ∀ k, ‖z₃ k‖ ≤ 1) (hz₄ : ∀ k, ‖z₄ k‖ ≤ 1)
    (β₁ β₂ β₃ β₄ V : ℝ) (hV : (H : ℝ) / A + 1 ≤ V) :
    (∑ k ∈ range X, ∑ l ∈ range X, ∑ r ∈ range X, ∑ s ∈ range X,
      ‖∑ m ∈ range M,
        Qag M A k H (z₁ k) β₁ m * Qag M B l H (z₂ l) β₂ m *
          conj (Qag M C r H (z₃ r) β₃ m) *
          conj (Qag M D s H (z₄ s) β₄ m)‖) ≤
      (X * (3 * H + 1) ^ 3 : ℕ) * Qad V (β₁ + β₂ - β₃ - β₄) := by
  let Q := ((range X) ×ˢ (range X)) ×ˢ ((range X) ×ˢ (range X))
  let S := fun v : (ℕ × ℕ) × (ℕ × ℕ) =>
    (Qaf M A v.1.1 H ∩ Qaf M B v.1.2 H) ∩
      (Qaf M C v.2.1 H ∩ Qaf M D v.2.2 H)
  let T := Q.filter (fun v => (S v).Nonempty)
  let K := Qad V (β₁ + β₂ - β₃ - β₄)
  have hV0 : 0 ≤ V := by
    have h : 0 ≤ (H : ℝ) / A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hK : 0 ≤ K := Qbi hV0 _
  have hcard : T.card ≤ X * (3 * H + 1) ^ 3 := by
    apply Qeo X H A B C D hA hB hC hD T
    rintro ⟨⟨k, l⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hvQ, m, hm⟩ := mem_filter.mp hv
    have hkX := (mem_product.mp (mem_product.mp hvQ).1).1
    obtain ⟨hm₁, hm₂⟩ := mem_inter.mp hm
    obtain ⟨hmA, hmB⟩ := mem_inter.mp hm₁
    obtain ⟨hmC, hmD⟩ := mem_inter.mp hm₂
    exact ⟨mem_range.mp hkX, m,
      ((QaK M A k H m hA).mp hmA).2,
      ((QaK M B l H m hB0).mp hmB).2,
      ((QaK M C r H m hC0).mp hmC).2,
      ((QaK M D s H m hD0).mp hmD).2⟩
  have hz (k l r s : ℕ) : ‖z₁ k * z₂ l * conj (z₃ r) * conj (z₄ s)‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_conj]
    calc
      ‖z₁ k‖ * ‖z₂ l‖ * ‖z₃ r‖ * ‖z₄ s‖ ≤ 1 * 1 * 1 * 1 := by
        gcongr <;> first | exact hz₁ _ | exact hz₂ _ | exact hz₃ _ | exact hz₄ _
      _ = 1 := by norm_num
  calc
    _ ≤ ∑ k ∈ range X, ∑ l ∈ range X, ∑ r ∈ range X, ∑ s ∈ range X,
        if (S ((k, l), (r, s))).Nonempty then K else 0 := by
      repeat' apply sum_le_sum fun _ _ => ?_
      exact Qfa M A B C D _ _ _ _ H hA _ _ _ _
        β₁ β₂ β₃ β₄ V (hz _ _ _ _) hV
    _ = ∑ v ∈ Q, if (S v).Nonempty then K else 0 := by
      simp only [Q, sum_product]
    _ = (T.card : ℝ) * K := by
      rw [← sum_filter]
      simp only [T, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard) hK
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qe7 (P : Finset ℕ) (X M H d : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, 0 < p ∧ ∀ q ∈ P, q ≤ 2 * p)
    (c θ : ℕ → ℂ) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) (hθ : ∀ k, ‖θ k‖ ≤ 1)
    (α V : ℝ) (hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ V) :
    (∑ m ∈ range M, ‖∑ p ∈ P, ∑ k ∈ range X,
      Qag M (d * p) k H (c p * θ k) (α * p) m‖ ^ 4) ≤
      (X * (3 * H + 1) ^ 3 : ℕ) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
          Qad V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) := by
  classical
  let f := fun v : ℕ × ℕ =>
    Qag M (d * v.1) v.2 H (c v.1 * θ v.2) (α * v.1)
  have he := Qd5 (P ×ˢ range X) (range M) f
  dsimp [f] at he
  simp only [sum_product] at he
  simp_rw [sum_comm (s := range X) (t := P)] at he
  apply he.trans
  simp only [mul_sum]
  apply sum_le_sum
  intro p₁ hp₁
  apply sum_le_sum
  intro p₂ hp₂
  apply sum_le_sum
  intro p₃ hp₃
  apply sum_le_sum
  intro p₄ hp₄
  have hcoef (p : ℕ) (hp : p ∈ P) (k : ℕ) : ‖c p * θ k‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (hc p hp) (hθ k) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h := Qen X M (d * p₁) (d * p₂) (d * p₃) (d * p₄) H
    (Nat.mul_pos hd (hP p₁ hp₁).1)
    (Nat.mul_pos hd (hP p₂ hp₂).1)
    (Nat.mul_pos hd (hP p₃ hp₃).1)
    (Nat.mul_pos hd (hP p₄ hp₄).1)
    (by nlinarith [(hP p₁ hp₁).2 p₂ hp₂])
    (by nlinarith [(hP p₁ hp₁).2 p₃ hp₃])
    (by nlinarith [(hP p₁ hp₁).2 p₄ hp₄])
    (fun k => c p₁ * θ k) (fun k => c p₂ * θ k)
    (fun k => c p₃ * θ k) (fun k => c p₄ * θ k)
    (hcoef p₁ hp₁) (hcoef p₂ hp₂) (hcoef p₃ hp₃) (hcoef p₄ hp₄)
    (α * p₁) (α * p₂) (α * p₃) (α * p₄) V (hV p₁ hp₁)
  have hphase : α * (p₁ : ℝ) + α * p₂ - α * p₃ - α * p₄ =
      α * ((p₁ : ℝ) + p₂ - p₃ - p₄) := by ring
  rw [hphase] at h
  exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QeT {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, a i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, a i ^ 4 := by
  have h₁ := sq_sum_le_card_mul_sum_sq (s := S) (f := a)
  have h₂ := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => a i ^ 2)
  calc
    _ = ((∑ i ∈ S, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ i ∈ S, a i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, a i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ i ∈ S, (a i ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring
lemma Qe6 {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, ‖b i‖ ^ 4 := by
  have hn : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans (QeT S (fun i => ‖b i‖))
lemma Qel (S : Finset ℕ) (f : ℕ → ℂ) :
    ∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧
      (∑ k ∈ S, ‖f k‖) = ‖∑ k ∈ S, θ k * f k‖ := by
  classical
  choose θ hθnorm hθmul using (fun k => Complex.exists_norm_eq_mul_self (f k))
  refine ⟨θ, hθnorm, ?_⟩
  have he : (∑ k ∈ S, θ k * f k) = ((∑ k ∈ S, ‖f k‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun k _ => (hθmul k).symm)
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => norm_nonneg (f k)))]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qak (P : Finset ℕ) (M H d : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) (k : ℕ) : ℂ :=
  ∑ m ∈ range M, a m * ∑ p ∈ P,
    Qag M (d * p) k H (c p) (α * p) m
lemma Qfb (M A k H : ℕ) (z w : ℂ) (β : ℝ) (m : ℕ) :
    w * Qag M A k H z β m =
      Qag M A k H (z * w) β m := by
  unfold Qag
  split_ifs <;> ring
lemma QdL (P : Finset ℕ) (X M H d : ℕ)
    (a c θ : ℕ → ℂ) (α : ℝ) :
    (∑ k ∈ range X, θ k * Qak P M H d a c α k) =
      ∑ m ∈ range M, a m * ∑ p ∈ P, ∑ k ∈ range X,
        Qag M (d * p) k H (c p * θ k) (α * p) m := by
  unfold Qak
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro k _
  rw [← Qfb]
  ring
theorem QdP (P : Finset ℕ) (X M H d : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, 0 < p ∧ ∀ q ∈ P, q ≤ 2 * p)
    (a c : ℕ → ℂ) (ha : ∀ m ∈ range M, ‖a m‖ ≤ 1) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1)
    (α V : ℝ) (hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ V) :
    (∑ k ∈ range X, ‖Qak P M H d a c α k‖) ^ 4 ≤
      (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
          Qad V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄)) := by
  obtain ⟨θ, hθ, hdual⟩ := Qel (range X)
    (Qak P M H d a c α)
  rw [hdual, QdL]
  have hholder := Qe6 (range M) a
    (fun m => ∑ p ∈ P, ∑ k ∈ range X,
      Qag M (d * p) k H (c p * θ k) (α * p) m) ha
  simp only [card_range] at hholder
  apply hholder.trans
  have hfour := Qe7 P X M H d hd hP c θ hc
    (fun k => (hθ k).le) α V hV
  have hh := mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ (M : ℝ) ^ 3)
  simpa only [mul_assoc] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qam {α : Type*} (S : Finset α) (f : α → ℤ) (n : ℤ) : ℕ :=
  (S.filter (fun a => f a = n)).card
lemma Qe3 {α : Type*} {S : Finset α} {f : α → ℤ} {n : ℤ}
    (hn : Qam S f n ≠ 0) : n ∈ S.image f := by
  obtain ⟨a, ha⟩ := card_ne_zero.mp hn
  obtain ⟨haS, han⟩ := mem_filter.mp ha
  exact mem_image.mpr ⟨a, haS, han⟩
lemma QbY {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card =
      ∑ n ∈ S.image f, Qam S f n * Qam S f (n - h) := by
  have hfirst : ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card =
      ∑ a ∈ S, Qam S f (f a - h) := by
    simp only [card_eq_sum_ones, sum_filter, sum_product, Qam]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have hi : f a - f b = h ↔ f b = f a - h := by omega
    by_cases hab : f a - f b = h
    · simp only [if_pos hab, if_pos (hi.mp hab)]
    · simp only [if_neg hab, if_neg ((not_congr hi).mp hab)]
  rw [hfirst, ← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha)
    (fun a => Qam S f (f a - h))]
  apply sum_congr rfl
  intro n _
  calc
    _ = ∑ _a ∈ S.filter (fun a => f a = n), Qam S f (n - h) := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Qam]
lemma QeM {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    (∑ n ∈ S.image f, Qam S f (n - h) ^ 2) ≤
      ∑ n ∈ S.image f, Qam S f n ^ 2 := by
  have hi : Set.InjOn (fun n : ℤ => n - h) (↑(S.image f) : Set ℤ) := by
    intro a _ b _ hab
    change a - h = b - h at hab
    omega
  rw [← sum_image (f := fun n : ℤ => Qam S f n ^ 2) hi]
  apply sum_le_sum_of_ne_zero
  intro n _ hn
  apply Qe3
  intro hz
  simp only [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hn
  exact hn rfl
lemma QeL {α : Type*} (S : Finset α) (f : α → ℤ) (h : ℤ) :
    ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = h)).card ≤
      ((S ×ˢ S).filter (fun v => f v.1 - f v.2 = 0)).card := by
  rw [QbY, QbY]
  simp only [sub_zero, ← pow_two]
  have he : 2 * (∑ n ∈ S.image f, Qam S f n * Qam S f (n - h)) ≤
      (∑ n ∈ S.image f, Qam S f n ^ 2) +
        ∑ n ∈ S.image f, Qam S f (n - h) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    have he : (2 : ℤ) * Qam S f n * Qam S f (n - h) ≤
        (Qam S f n : ℤ) ^ 2 + (Qam S f (n - h) : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((Qam S f n : ℤ) - Qam S f (n - h))]
    simpa only [mul_assoc] using (show
      2 * Qam S f n * Qam S f (n - h) ≤
        Qam S f n ^ 2 + Qam S f (n - h) ^ 2 by exact_mod_cast he)
  have hs := QeM S f h
  omega
theorem QeA (P : Finset ℕ) (h : ℤ) :
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
      (fun v => ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2) = h)).card ≤
      Finset.addEnergy P P := by
  have he := QeL (P ×ˢ P)
    (fun v => (v.1 : ℤ) + v.2) h
  have hz : (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
      (fun v => ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2) = 0)).card =
      Finset.addEnergy P P := by
    rw [Finset.addEnergy_eq_card_filter]
    apply congrArg Finset.card
    apply filter_congr
    intro v _
    omega
  exact hz ▸ he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbV {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (w : β → ℝ) (B : ℝ)
    (hmap : ∀ a ∈ S, f a ∈ T) (hw : ∀ b ∈ T, 0 ≤ w b)
    (hcard : ∀ b ∈ T, ((S.filter (fun a => f a = b)).card : ℝ) ≤ B) :
    (∑ a ∈ S, w (f a)) ≤ B * (∑ b ∈ T, w b) := by
  rw [← sum_fiberwise_of_maps_to hmap (fun a => w (f a)), mul_sum]
  apply sum_le_sum
  intro b hb
  calc
    _ = ((S.filter (fun a => f a = b)).card : ℝ) * w b := by
      rw [sum_congr rfl (fun a ha => congrArg w (mem_filter.mp ha).2)]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcard b hb) (hw b hb)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qeq {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    (δ V R : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|)
    (hx : ∀ i ∈ S, |x i| ≤ R) (hw : ∀ i ∈ S, w i ≤ V)
    (hwinv : ∀ i ∈ S, 0 < |x i| → w i ≤ 1 / |x i|) :
    (∑ i ∈ S, w i) ≤ 2 * V + (2 / δ) * (1 + Real.log (⌈R / δ⌉₊ : ℝ)) := by
  let L := ⌈R / δ⌉₊
  let b := fun i => ⌊|x i| / δ⌋₊
  let F := fun j : ℕ => S.filter (fun i => b i = j)
  have hindex (i : ι) (hi : i ∈ S) : b i ≤ L := by
    apply Nat.floor_le_of_le
    exact (div_le_div_of_nonneg_right (hx i hi) hδ.le).trans (Nat.le_ceil _)
  have hband (j : ℕ) (i : ι) (hi : i ∈ F j) :
      (j : ℝ) * δ ≤ |x i| ∧ |x i| < (j : ℝ) * δ + δ := by
    have he : b i = j := (mem_filter.mp hi).2
    have hl := Nat.floor_le (div_nonneg (abs_nonneg (x i)) hδ.le)
    have hu := Nat.lt_floor_add_one (|x i| / δ)
    change ((b i : ℕ) : ℝ) ≤ |x i| / δ at hl
    change |x i| / δ < (b i : ℝ) + 1 at hu
    rw [he] at hl hu
    constructor
    · exact (le_div_iff₀ hδ).mp hl
    · have hh := (div_lt_iff₀ hδ).mp hu
      nlinarith
  have hcard (j : ℕ) : (F j).card ≤ 2 := by
    refine (card_le_card (s := F j) (t := S.filter (fun i =>
      (j : ℝ) * δ ≤ |x i| ∧ |x i| < (j : ℝ) * δ + δ)) ?_).trans
      (QdH S x δ ((j : ℝ) * δ) hsep)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hband j i hi⟩
  have hzero : (∑ i ∈ F 0, w i) ≤ 2 * V := by
    calc
      _ ≤ ∑ _i ∈ F 0, V := sum_le_sum (fun i hi => hw i (mem_filter.mp hi).1)
      _ = ((F 0).card : ℝ) * V := by simp
      _ ≤ 2 * V := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard 0) hV
  have hpiece (j : ℕ) (hj : j ∈ Icc 1 L) : (∑ i ∈ F j, w i) ≤ 2 / (δ * j) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hbound (i : ι) (hi : i ∈ F j) : w i ≤ 1 / (δ * j) := by
      have hlo := (hband j i hi).1
      have hpos : 0 < |x i| := (mul_pos hj0 hδ).trans_le hlo
      apply (hwinv i (mem_filter.mp hi).1 hpos).trans
      exact one_div_le_one_div_of_le (mul_pos hδ hj0) (by nlinarith)
    calc
      _ ≤ ∑ _i ∈ F j, 1 / (δ * j) := sum_le_sum hbound
      _ = ((F j).card : ℝ) * (1 / (δ * j)) := by simp
      _ ≤ 2 * (1 / (δ * j)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
      _ = _ := by ring
  have hpartition : (∑ i ∈ S, w i) = ∑ j ∈ Icc 0 L, ∑ i ∈ F j, w i := by
    symm
    exact sum_fiberwise_of_maps_to (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, hindex i hi⟩) _
  have hsplit : (∑ j ∈ Icc 0 L, ∑ i ∈ F j, w i) =
      (∑ i ∈ F 0, w i) + ∑ j ∈ Icc 1 L, ∑ i ∈ F j, w i := by
    have he : Icc 0 L = insert 0 (Icc 1 L) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
  have hharm : (∑ j ∈ Icc 1 L, 2 / (δ * j)) ≤
      (2 / δ) * (1 + Real.log (L : ℝ)) := by
    calc
      _ = (2 / δ) * (harmonic L : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log L) (by positivity)
  rw [hpartition, hsplit]
  exact add_le_add hzero ((sum_le_sum hpiece).trans hharm)
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qee (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨z, by simp⟩
lemma QbR (x : ℝ) :
    ((x - (round x : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub, Qee, sub_zero]
lemma QdT (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤
      |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
  have h := QbS ((x - (round x : ℝ)) - (y - (round y : ℝ)))
  rw [AddCircle.coe_sub, QbR, QbR] at h
  simpa only [dist_eq_norm] using h
lemma QdU (x : ℝ) : |x - (round x : ℝ)| ≤ 1 / 2 := by
  simpa only [UnitAddCircle.norm_eq, abs_one] using
    (AddCircle.norm_le_half_period (1 : ℝ) (by norm_num) (x := (x : UnitAddCircle)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qeg (L α : ℝ) : Qad L α ≤ L := by
  unfold Qad
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
theorem QeK {ι : Type*} (S : Finset ι) (θ : ι → ℝ)
    (δ V : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (θ i : UnitAddCircle) (θ j : UnitAddCircle)) :
    (∑ i ∈ S, Qad V (θ i)) ≤
      2 * V + (2 / δ) * (1 + Real.log (⌈(1 / 2 : ℝ) / δ⌉₊ : ℝ)) := by
  let x := fun i => θ i - (round (θ i) : ℝ)
  apply Qeq S x (fun i => Qad V (θ i))
    δ V (1 / 2) hδ hV
  · intro i hi j hj hij
    exact (hsep i hi j hj hij).trans (QdT (θ i) (θ j))
  · intro i _
    exact QdU (θ i)
  · intro i _
    exact Qeg V (θ i)
  · intro i _ hxi
    have hnorm : ‖(θ i : UnitAddCircle)‖ = |x i| := UnitAddCircle.norm_eq
    have hb := Qea (L := V) (hnorm.symm ▸ hxi)
    apply (hb.trans (min_le_right _ _)).trans
    rw [hnorm]
    exact one_div_le_one_div_of_le hxi (by linarith)
theorem QeH (S : Finset ℤ) (α : ℝ) (a q : ℤ)
    (hq : 0 < q) (hcop : IsCoprime q a) (V : ℝ) (hV : 0 ≤ V)
    (hwidth : ∀ m ∈ S, ∀ n ∈ S, |((m - n : ℤ) : ℝ)| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ S, Qad V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hb := QeK S (fun n => (n : ℝ) * α)
    (1 / (2 * (q : ℝ))) V (by positivity) hV
    (fun m hm n hn hmn => Qer hq hcop hmn (hwidth m hm n hn) happrox)
  have hceil : ⌈(1 / 2 : ℝ) / (1 / (2 * (q : ℝ)))⌉₊ = q.toNat := by
    rw [show (1 / 2 : ℝ) / (1 / (2 * (q : ℝ))) = (q : ℝ) by field_simp]
    exact Nat.ceil_intCast q
  have hcast : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq.le
  rw [hceil, hcast] at hb
  have he : 2 / (1 / (2 * (q : ℝ))) = 4 * (q : ℝ) := by field_simp; norm_num
  rw [he] at hb
  exact hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qek (S : Finset ℕ) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (hcop : IsCoprime (q : ℤ) a) (V : ℝ) (hV : 0 ≤ V)
    (hwidth : ∀ m ∈ S, ∀ n ∈ S, |(m : ℝ) - n| ≤ (q : ℝ) / 2)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ S, Qad V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hb := QeH (S.map e) α a (q : ℤ)
    (by exact_mod_cast hq) hcop V hV ?_ (by simpa using happrox)
  · simpa only [sum_map, e, Function.Embedding.coeFn_mk, Int.cast_natCast] using hb
  · intro m hm n hn
    obtain ⟨m', hm', rfl⟩ := mem_map.mp hm
    obtain ⟨n', hn', rfl⟩ := mem_map.mp hn
    simpa only [e, Function.Embedding.coeFn_mk, Int.cast_sub, Int.cast_natCast] using
      hwidth m' hm' n' hn'
theorem Qe4 (N q : ℕ) (α V : ℝ) (a : ℤ)
    (hq : 2 ≤ q) (hV : 0 ≤ V) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ range N, Qad V ((n : ℝ) * α)) ≤
      (3 * (N : ℝ) / q + 1) * (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  let L := q / 2
  let J := N / L + 1
  let S := fun j : ℕ => (range N).filter (fun n => n / L = j)
  have hL : 0 < L := Nat.div_pos hq (by norm_num)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hLq : (L : ℝ) ≤ (q : ℝ) / 2 := by
    exact Nat.cast_div_le
  have hblock (j : ℕ) : (∑ n ∈ S j, Qad V ((n : ℝ) * α)) ≤
      2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    apply Qek (S j) α a q (by omega) hcop V hV ?_ happrox
    intro m hm n hn
    have hmj : m / L = j := (mem_filter.mp hm).2
    have hnj : n / L = j := (mem_filter.mp hn).2
    have hmlo : j * L ≤ m := by simpa only [hmj] using Nat.div_mul_le_self m L
    have hnlo : j * L ≤ n := by simpa only [hnj] using Nat.div_mul_le_self n L
    have hmhi : m < L * (j + 1) := by simpa only [hmj] using Nat.lt_mul_div_succ m hL
    have hnhi : n < L * (j + 1) := by simpa only [hnj] using Nat.lt_mul_div_succ n hL
    have hmi : (j : ℝ) * L ≤ m := by exact_mod_cast hmlo
    have hni : (j : ℝ) * L ≤ n := by exact_mod_cast hnlo
    have hma : (m : ℝ) < L * ((j : ℝ) + 1) := by exact_mod_cast hmhi
    have hna : (n : ℝ) < L * ((j : ℝ) + 1) := by exact_mod_cast hnhi
    apply (le_of_lt (abs_lt.mpr ⟨?_, ?_⟩)).trans hLq <;> nlinarith
  have hpart : (∑ n ∈ range N, Qad V ((n : ℝ) * α)) =
      ∑ j ∈ range J, ∑ n ∈ S j, Qad V ((n : ℝ) * α) := by
    symm
    apply sum_fiberwise_of_maps_to
    intro n hn
    apply mem_range.mpr
    have hle : n / L ≤ N / L := Nat.div_le_div_right (mem_range.mp hn).le
    omega
  have hqL : (q : ℝ) ≤ 3 * (L : ℝ) := by
    have hmod := Nat.mod_lt q (by norm_num : 0 < 2)
    have hid := Nat.mod_add_div q 2
    have hqq : q ≤ 3 * L := by dsimp [L] at *; omega
    exact_mod_cast hqq
  have hJ : (J : ℝ) ≤ 3 * (N : ℝ) / q + 1 := by
    have hquot : (N : ℝ) / L ≤ 3 * (N : ℝ) / q := by
      apply (div_le_div_iff₀ hLr hqr).mpr
      nlinarith [mul_le_mul_of_nonneg_left hqL (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    calc
      _ = ((N / L : ℕ) : ℝ) + 1 := by simp [J]
      _ ≤ (N : ℝ) / L + 1 := add_le_add Nat.cast_div_le le_rfl
      _ ≤ _ := by linarith
  have hconstant : 0 ≤ 2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    positivity
  rw [hpart]
  calc
    _ ≤ ∑ _j ∈ range J, (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
      sum_le_sum (fun j _ => hblock j)
    _ = (J : ℝ) * (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hconstant
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qej (S : Finset ℤ) (k : ℕ) :
    (S.filter (fun n => n.natAbs = k)).card ≤ 2 := by
  have hs : S.filter (fun n => n.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := by
    intro n hn
    have ha : |n| = (k : ℤ) := by
      rw [← Int.natCast_natAbs, (mem_filter.mp hn).2]
    have he : |n| = |(k : ℤ)| := by simpa only [abs_of_nonneg (Int.natCast_nonneg k)] using ha
    rcases abs_eq_abs.mp he with he | he
    · simp only [mem_insert, mem_singleton]
      exact Or.inl he
    · simp only [mem_insert, mem_singleton]
      exact Or.inr he
  exact (card_le_card hs).trans card_le_two
theorem QeR (N q : ℕ) (α V : ℝ) (a : ℤ)
    (hq : 2 ≤ q) (hV : 0 ≤ V) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), Qad V ((n : ℝ) * α)) ≤
      2 * (3 * ((N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  let S := Icc (-(N : ℤ)) (N : ℤ)
  have hmap : ∀ n ∈ S, n.natAbs ∈ range (N + 1) := by
    intro n hn
    have hb : (n.natAbs : ℤ) ≤ (N : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr (mem_Icc.mp hn)
    have hbN : n.natAbs ≤ N := by exact_mod_cast hb
    exact mem_range.mpr (by omega)
  have he := QbV S (range (N + 1)) Int.natAbs
    (fun n => Qad V ((n : ℝ) * α)) 2 hmap
    (fun n _ => Qbi hV _)
    (fun n _ => by
      convert! (Nat.cast_le (α := ℝ)).mpr (Qej S n) using 1
      apply congrArg (fun T : Finset ℤ => (T.card : ℝ))
      ext z
      simp only [mem_filter])
  have hs : (∑ n ∈ S, Qad V ((n.natAbs : ℝ) * α)) =
      ∑ n ∈ S, Qad V ((n : ℝ) * α) :=
    sum_congr rfl (fun n _ => Qeb V α n)
  rw [hs] at he
  have hv := Qe4 (N + 1) q α V a hq hV hcop happrox
  have htwice := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Nat.cast_add, Nat.cast_one] at htwice
  exact he.trans (by nlinarith [htwice])
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qey (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p ≤ N) (α V : ℝ) (hV : 0 ≤ V) :
    (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
      Qad V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
      (Finset.addEnergy P P : ℝ) *
        ∑ n ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
          Qad V (α * (n : ℝ)) := by
  let S := (P ×ˢ P) ×ˢ (P ×ˢ P)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun v =>
    ((v.1.1 : ℤ) + v.1.2) - ((v.2.1 : ℤ) + v.2.2)
  have hmap : ∀ v ∈ S, f v ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ hv
    obtain ⟨hpq, hrs⟩ := mem_product.mp hv
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨hr, hs⟩ := mem_product.mp hrs
    have := hP p hp
    have := hP q hq
    have := hP r hr
    have := hP s hs
    apply mem_Icc.mpr
    dsimp [f]
    omega
  have he := QbV S (Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) f
    (fun n => Qad V (α * (n : ℝ)))
    (Finset.addEnergy P P : ℝ) hmap
    (fun n _ => Qbi hV _)
    (fun n _ => by
      have hh := (Nat.cast_le (α := ℝ)).mpr (QeA P n)
      simpa only [S, f] using hh)
  convert! he using 1
  dsimp [S, f]
  simp only [sum_product]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  congr 1
  push_cast
  ring
theorem Qez (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p ≤ N) (α V : ℝ) (hV : 0 ≤ V)
    (a : ℤ) (q : ℕ) (hq : 2 ≤ q) (hcop : IsCoprime (q : ℤ) a)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
      Qad V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
      (Finset.addEnergy P P : ℝ) *
        (2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
          (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  have he := Qey P N hP α V hV
  have hk := QeR (2 * N) q α V a hq hV hcop happrox
  have hs : (∑ n ∈ Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
      Qad V (α * (n : ℝ))) =
      ∑ n ∈ Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
        Qad V ((n : ℝ) * α) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_comm α]
  rw [hs] at he
  apply he.trans
  have hm := mul_le_mul_of_nonneg_left hk
    (Nat.cast_nonneg (Finset.addEnergy P P) : (0 : ℝ) ≤ _)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qes (R H W q V : ℝ)
    (hR : 1 ≤ R) (hW : 1 ≤ W) (hWR : W ≤ R)
    (hWq : W ≤ q) (hqH : q ≤ H / W) (hRH : R ≤ H / W)
    (hV : 0 ≤ V) (hVR : V ≤ H / R) :
    2 * (3 * (4 * R + 1) / q + 1) * (2 * V + 4 * q * (1 + Real.log q)) ≤
      192 * H * (1 + Real.log H) / W := by
  have hR0 : 0 < R := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le hW0 hWq
  have hH1 : 1 ≤ H := by
    have hwq : W * q ≤ H := by nlinarith [(le_div_iff₀ hW0).mp hqH]
    nlinarith
  have hH0 : 0 < H := by linarith
  have hqH' : q ≤ H := by
    have hmul := (le_div_iff₀ hW0).mp hqH
    nlinarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (hW.trans hWq)
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hlog : Real.log q ≤ Real.log H := Real.log_le_log hq0 hqH'
  have hA : 4 * R + 1 ≤ 5 * R := by linarith
  have h₁ : 12 * (4 * R + 1) * V / q ≤ 60 * H / W := by
    calc
      _ ≤ 12 * (5 * R) * (H / R) / q := by gcongr
      _ = 60 * H / q := by field_simp; ring
      _ ≤ _ := by gcongr
  have h₂ : 24 * (4 * R + 1) * (1 + Real.log q) ≤
      120 * (H / W) * (1 + Real.log H) := by
    calc
      _ ≤ 24 * (5 * R) * (1 + Real.log H) := by gcongr
      _ = 120 * R * (1 + Real.log H) := by ring
      _ ≤ _ := by gcongr
  have h₃ : 4 * V ≤ 4 * H / W := by
    calc
      _ ≤ 4 * (H / R) := mul_le_mul_of_nonneg_left hVR (by norm_num)
      _ = 4 * H / R := by ring
      _ ≤ _ := by gcongr
  have h₄ : 8 * q * (1 + Real.log q) ≤ 8 * (H / W) * (1 + Real.log H) := by
    gcongr
  have hsmall : 64 * H / W ≤ 64 * (H / W) * (1 + Real.log H) := by
    have hnonneg : 0 ≤ 64 * (H / W) := by positivity
    calc
      64 * H / W = (64 * (H / W)) * 1 := by ring
      _ ≤ (64 * (H / W)) * (1 + Real.log H) :=
        mul_le_mul_of_nonneg_left (by linarith) hnonneg
  have he : 2 * (3 * (4 * R + 1) / q + 1) * (2 * V + 4 * q * (1 + Real.log q)) =
      12 * (4 * R + 1) * V / q + 24 * (4 * R + 1) * (1 + Real.log q) +
        4 * V + 8 * q * (1 + Real.log q) := by field_simp; ring
  rw [he]
  calc
    _ ≤ (60 * H / W + 120 * (H / W) * (1 + Real.log H)) +
        4 * H / W + 8 * (H / W) * (1 + Real.log H) :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = 64 * H / W + 128 * (H / W) * (1 + Real.log H) := by ring
    _ ≤ 64 * (H / W) * (1 + Real.log H) +
        128 * (H / W) * (1 + Real.log H) := add_le_add hsmall le_rfl
    _ = 192 * H * (1 + Real.log H) / W := by ring
end TPC
end OAI
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace Problem337.SelbergOptimal
theorem Qbu (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
theorem QhP (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [Qbu P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]
theorem Qh0 (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0
theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0
theorem Qgo (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, if_pos hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := QhP _ _ s.prodPrimes_ne_zero hl _
theorem Qgm (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, if_pos (one_dvd _), s.nu_mult.map_one, div_one,
    Qh0 _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG
theorem Qdt (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [Qgo s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (Qgm s hz))
  rw [Qdt s hz, mul_one_div] at h
  exact h
theorem Qgk (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl
theorem QhZ (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← Qbu P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl
theorem QhK (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      Qbu P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt
theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]
def QaZ (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0
theorem Qgl (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (QaZ s z d / normalizer s z) := by
  rw [optimalWeight, if_pos hd,
    QhZ _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * QaZ s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [if_pos hde, if_pos hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [QhK _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold QaZ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring
end Problem337.SelbergOptimal
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset
namespace Problem337.SelbergOptimal
theorem QhG {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)
theorem QcF (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree
theorem Qgf (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := QcF s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [QhG hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]
theorem QhN (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h
theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← QhN s hd, sum_mul,
    Qgf s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [if_pos hdt, if_pos het, le_refl]
  · simp only [if_neg hdt, mul_zero]
    split_ifs <;> positivity
theorem QhV (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd
theorem Qcv (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact QhV s z hd
end Problem337.SelbergOptimal
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
open Finset
namespace Problem337.SelbergError
theorem QhI (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]
theorem Qcu (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]
theorem QcR (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (Qcu lam d) (abs_nonneg _)
    _ = _ := QhI s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _
theorem QcS (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := QcR s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring
end Problem337.SelbergError
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
open Finset
namespace Problem337.SelbergError
def Qaw (k n : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) n
private lemma QhH (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x
theorem Qdh (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      QhH N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]
lemma Qh3 (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]
theorem QcM (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (Qaw k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [Qaw, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := Qdh (ArithmeticFunction.zeta ^ k)
      ArithmeticFunction.zeta N
    rw [Qh3] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (Qaw k n : ℝ) / n) *
          (harmonic N : ℝ) := by simpa [Qaw, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm
theorem QcN (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (Qaw k n : ℝ)) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * ((Qaw k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      nlinarith [show (0 : ℝ) ≤ Qaw k n by positivity]
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, (Qaw k n : ℝ) / n :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (QcM k N) (by positivity)
theorem QcK (k p : ℕ) (hp : p.Prime) :
    Qaw k p = k := by
  induction k with
  | zero => simp [Qaw, hp.ne_one]
  | succ k ih =>
    have h1 : (ArithmeticFunction.zeta ^ k) 1 = 1 :=
      ArithmeticFunction.isMultiplicative_zeta.pow.1
    change (ArithmeticFunction.zeta ^ (k + 1)) p = k + 1
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors]
    change (ArithmeticFunction.zeta ^ k) p = k at ih
    simp [hp.ne_one.symm, h1, ih, Nat.add_comm]
theorem QcL (k n : ℕ) (hn : Squarefree n) :
    Qaw k n = k ^ n.primeFactors.card := by
  have hmult := (ArithmeticFunction.isMultiplicative_zeta.pow
    (k := k)).prod_primeFactors hn
  change (ArithmeticFunction.zeta ^ k) n = _
  rw [← hmult]
  calc
    _ = ∏ p ∈ n.primeFactors, k := by
      apply prod_congr rfl
      intro p hp
      exact QcK k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp
theorem QcO (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (Qaw k n : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  refine (QcN k N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by rw [harmonic, Rat.cast_sum]; positivity)
    (harmonic_le_one_add_log N) k
theorem QhO (S : Finset ℕ) (k N : ℕ)
    (hS : ∀ n ∈ S, Squarefree n) (hSN : S ⊆ Icc 1 N) :
    (∑ n ∈ S, (k : ℝ) ^ n.primeFactors.card) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  calc
    _ = ∑ n ∈ S, (Qaw k n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [QcL k n (hS n hn), Nat.cast_pow]
    _ ≤ ∑ n ∈ Icc 1 N, (Qaw k n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSN (by intros; positivity)
    _ ≤ _ := QcO k N
end Problem337.SelbergError
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset
namespace Problem337.SelbergOptimal
theorem Qgn (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
      (2 : ℝ) ^ d.primeFactors.card) ≤ (z : ℝ) * (1 + Real.log z) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then (2 : ℝ) ^ d.primeFactors.card else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hdz : d ≤ z
      · rw [if_pos hdz]
        have hw : |optimalWeight s z d| ≤ 1 := by
          rw [Qgl s z d (Nat.dvd_of_mem_divisors hd)]
          convert! Qcv s hz (Nat.dvd_of_mem_divisors hd) using 1
          unfold QaZ
          congr 1
          ring
        simpa using mul_le_mul_of_nonneg_right hw
          (by positivity : 0 ≤ (2 : ℝ) ^ d.primeFactors.card)
      · rw [if_neg hdz, Qgk s (lt_of_not_ge hdz)]
        simp
    _ = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z),
        (2 : ℝ) ^ d.primeFactors.card := (sum_filter _ _).symm
    _ ≤ _ := SelbergError.QhO _ 2 z
      (fun d hd => s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd).1)
      (by
        intro d hd
        obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩)
theorem QcT (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  calc
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
        (2 : ℝ) ^ d.primeFactors.card) ^ 2 :=
      SelbergError.QcS s (optimalWeight s z)
        (fun d => (2 : ℝ) ^ d.primeFactors.card) hrem
    _ ≤ ((z : ℝ) * (1 + Real.log z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg (by intros; positivity))
        (Qgn s hz) 2
    _ = _ := by ring
theorem QhF (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 :=
  (siftedSum_le s hz).trans
    (add_le_add le_rfl (QcT s hz hrem))
end Problem337.SelbergOptimal
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337
def Qat (u d : ℕ) :=
  {x : ZMod d // x * ((u : ZMod d) - x) = 0}
def Qai (u d : ℕ) : ℕ :=
  Nat.card (Qat u d)
def Qc9 (u a b : ℕ) (hab : a.Coprime b) :
    Qat u (a * b) ≃
      Qat u a × Qat u b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((u : ZMod (a * b)) - x) = 0 ↔
    (e x).1 * ((u : ZMod a) - (e x).1) = 0 ∧
      (e x).2 * ((u : ZMod b) - (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((u : ZMod (a * b)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm
theorem QbI (u a b : ℕ) (hab : a.Coprime b) :
    Qai u (a * b) =
      Qai u a * Qai u b := by
  unfold Qai
  rw [Nat.card_congr (Qc9 u a b hab), Nat.card_prod]
@[simp] theorem Qh6 (u : ℕ) :
    Qai u 1 = 1 := by
  unfold Qai Qat
  have e : {x : ZMod 1 // x * ((u : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]
theorem QbJ (u p : ℕ) (hp : p.Prime) :
    Qai u p = if p ∣ u then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter
      (fun x : ZMod p => x * ((u : ZMod p) - x) = 0)) = {0, (u : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold Qai Qat
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]
  by_cases h : p ∣ u
  · simp [h, (ZMod.natCast_eq_zero_iff u p).mpr h]
  · have hne : (u : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff u p).not.mpr h
    simp [h, Ne.symm hne]
theorem Qc7 (u : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    Qai u (∏ p ∈ s, p) =
      ∏ p ∈ s, Qai u p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, QbI u p _ hcop,
        ih hsp, Finset.prod_insert hp]
theorem Qc8 (u d : ℕ) (hd : Squarefree d) :
    Qai u d =
      ∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2 := by
  calc
    Qai u d =
        Qai u (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, Qai u p :=
      Qc7 u d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact QbJ u p (Nat.mem_primeFactors.mp hp).1
def Qan (u : ℕ) : ArithmeticFunction ℝ where
  toFun d := (Qai u d : ℝ) / (d : ℝ)
  map_zero' := by simp
@[simp] theorem Qa0 (u d : ℕ) :
    Qan u d = (Qai u d : ℝ) / (d : ℝ) := rfl
theorem QbE (u : ℕ) :
    (Qan u).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [Qa0, QbI u a b hab,
      Nat.cast_mul, mul_div_mul_comm]
theorem Qa1 (u p : ℕ) (hp : p.Prime) :
    Qan u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  rw [Qa0, QbJ u p hp]
  split_ifs <;> norm_num
theorem QbG (u p : ℕ) (hp : p.Prime) :
    0 < Qan u p := by
  rw [Qa1 u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity
theorem QbF (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : Qan u p < 1 := by
  rw [Qa1 u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2
end Problem337
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337
theorem QcD {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]
theorem QcE {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [QcD]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]
end Problem337
end
end OAI
namespace OAI
noncomputable section
namespace Problem337
theorem Qgs {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := by
      funext k
      exact hp k
    simp only [hshift, ih]
    ring
theorem Qgr {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, Qgs hp]
  omega
theorem Qgq {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (N : ℕ) :
    |(Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hcount := Qgr hp N
  have hrem := Nat.count_monotone p (Nat.mod_lt N hd).le
  have hdiv := Nat.mod_add_div N d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hremR : (Nat.count p (N % d) : ℝ) ≤ Nat.count p d := by exact_mod_cast hrem
  have hmodR : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hdivR : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast hdiv
  have hcountR : (Nat.count p N : ℝ) =
      (N / d : ℕ) * (Nat.count p d : ℝ) + Nat.count p (N % d) := by exact_mod_cast hcount
  have hnonneg : (0 : ℝ) ≤ Nat.count p d := by positivity
  have hterm0 : 0 ≤ ((N % d : ℕ) : ℝ) * Nat.count p d / d := by positivity
  have hterm : ((N % d : ℕ) : ℝ) * Nat.count p d / d ≤ Nat.count p d := by
    apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_right hmodR hnonneg]
  have heq : (Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d =
      Nat.count p (N % d) - ((N % d : ℕ) : ℝ) * Nat.count p d / d := by
    rw [hcountR, ← hdivR]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nat.count p (N % d) by positivity]
theorem Qgt {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega
theorem QcZ (p : ℕ → Prop) [DecidablePred p]
    (a N : ℕ) :
    ((Finset.Ico a (a + N)).filter p).card =
      Nat.count (fun n => p (a + n)) N := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 N a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl
theorem Qgp {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter p).card : ℝ) -
      (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hshift : Function.Periodic (fun n => p (a + n)) d := by
    intro n
    simpa only [Nat.add_assoc] using hp (a + n)
  have h := Qgq hd hshift N
  rw [Qgt hp a] at h
  simpa only [QcZ] using h
theorem Qh5 (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d =
      (Finset.univ.filter P).card := by
  classical
  simpa [Nat.count_eq_card_filter_range, Nat.div_self (NeZero.pos d)] using
    (QcE d (Finset.univ.filter P))
theorem Qh4 (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter (fun n : ℕ => P (n : ZMod d))).card : ℝ) -
      (N : ℝ) * (Finset.univ.filter P).card / d| ≤ (Finset.univ.filter P).card := by
  have hp : Function.Periodic (fun n : ℕ => P (n : ZMod d)) d := by
    intro n
    simp
  have h := Qgp (NeZero.pos d) hp a N
  simpa only [Qh5 d P] using h
end Problem337
end
end OAI
namespace OAI
noncomputable section
namespace Problem337
theorem Qc4 (u d : ℕ) [NeZero d] :
    Qai u d =
      (Finset.univ.filter (fun x : ZMod d => x * ((u : ZMod d) - x) = 0)).card := by
  classical
  unfold Qai Qat
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem Qdc (u d n : ℕ) (hn : n ≤ u) :
    d ∣ n * (u - n) ↔
      (n : ZMod d) * ((u : ZMod d) - (n : ZMod d)) = 0 := by
  rw [← Nat.cast_sub hn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
theorem goldbach_polynomial_count_discrepancy (u d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n))).card : ℝ) -
      ((u - 1 : ℕ) : ℝ) * Qai u d / d| ≤
        Qai u d := by
  classical
  have hI : Finset.Icc 1 (u - 1) = Finset.Ico 1 (1 + (u - 1)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfilter : (Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n)) =
      (Finset.Ico 1 (1 + (u - 1))).filter
        (fun n : ℕ => (n : ZMod d) * ((u : ZMod d) - (n : ZMod d)) = 0) := by
    rw [← hI]
    apply Finset.filter_congr
    intro n hn
    exact Qdc u d n
      ((Finset.mem_Icc.mp hn).2.trans (Nat.sub_le u 1))
  rw [hfilter, Qc4]
  exact Qh4 d
    (fun x : ZMod d => x * ((u : ZMod d) - x) = 0) 1 (u - 1)
theorem Qda (u d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 (u - 1)).filter (fun n => d ∣ n * (u - n))).card : ℝ) -
      Qan u d * ((u - 1 : ℕ) : ℝ)| ≤
        Qai u d := by
  simpa only [Qa0, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using
    goldbach_polynomial_count_discrepancy u d
end Problem337
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.PrimePairSieve
def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)
lemma QcY (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _
lemma Qcn (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩
def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := QcY A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt
lemma Qdi (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact Qcn A f (fun y => d ∣ y)
lemma Qdj (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact Qcn A f (fun y => P.Coprime y)
def primePairs (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun x => x.Prime ∧ (N - x).Prime)
def siftedPairs (N P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).filter (fun x => P.Coprime (x * (N - x)))
theorem Qgv (N P : ℕ) (hP : P ≠ 0) :
    primePairs N ⊆ siftedPairs N P ∪
      (P.primeFactors ∪ P.primeFactors.image (fun p => N - p)) := by
  intro x hx
  obtain ⟨hxI, hxprime, hother⟩ := Finset.mem_filter.mp hx
  have hxN : x ≤ N := by
    have := (Finset.mem_Icc.mp hxI).2
    omega
  by_cases hxdvd : x ∣ P
  · exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hxprime, hxdvd, hP⟩))
  by_cases hydvd : N - x ∣ P
  · apply Finset.mem_union_right
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨N - x, Nat.mem_primeFactors.mpr ⟨hother, hydvd, hP⟩,
      Nat.sub_sub_self hxN⟩
  apply Finset.mem_union_left
  apply Finset.mem_filter.mpr
  exact ⟨hxI, ((hxprime.coprime_iff_not_dvd.mpr hxdvd).symm).mul_right
    ((hother.coprime_iff_not_dvd.mpr hydvd).symm)⟩
theorem QcC (N P : ℕ) (hP : P ≠ 0) :
    (primePairs N).card ≤ (siftedPairs N P).card + 2 * P.primeFactors.card := by
  calc
    (primePairs N).card ≤
        (siftedPairs N P ∪ (P.primeFactors ∪
          P.primeFactors.image (fun p => N - p))).card :=
      Finset.card_le_card (Qgv N P hP)
    _ ≤ (siftedPairs N P).card + (P.primeFactors ∪
          P.primeFactors.image (fun p => N - p)).card := Finset.card_union_le _ _
    _ ≤ (siftedPairs N P).card +
        (P.primeFactors.card + (P.primeFactors.image (fun p => N - p)).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (siftedPairs N P).card + 2 * P.primeFactors.card := by
      have := Finset.card_image_le (s := P.primeFactors) (f := fun p => N - p)
      omega
lemma imageSieve_rem (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).rem d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) - ν d * A.card := by
  rw [BoundingSieve.rem, Qdi]
  rfl
end Problem337.PrimePairSieve
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337
instance Qh7 (u d : ℕ) [NeZero d] :
    Fintype (Qat u d) :=
  inferInstanceAs (Fintype {x : ZMod d // x * ((u : ZMod d) - x) = 0})
def QbK (u a b : ℕ) :
    Qat u (a.lcm b) ↪
      Qat u a × Qat u b := by
  let e : ZMod (a.lcm b) →+* ZMod a × ZMod b :=
    ZMod.castHom (dvd_refl (a.lcm b)) _
  have einj : Function.Injective e := ZMod.castHom_injective _
  have he (x : Qat u (a.lcm b)) :
      (e x.val).1 * ((u : ZMod a) - (e x.val).1) = 0 ∧
        (e x.val).2 * ((u : ZMod b) - (e x.val).2) = 0 := by
    have h := congrArg e x.property
    simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mul_def,
      Prod.sub_def, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast,
      Prod.fst_zero, Prod.snd_zero] using h
  refine ⟨fun x => (⟨(e x.val).1, (he x).1⟩, ⟨(e x.val).2, (he x).2⟩), ?_⟩
  intro x y hxy
  apply Subtype.ext
  apply einj
  apply Prod.ext
  · exact congrArg (fun z : Qat u a × Qat u b => z.1.val) hxy
  · exact congrArg (fun z : Qat u a × Qat u b => z.2.val) hxy
theorem Qc6 (u a b : ℕ) [NeZero a] [NeZero b] :
    Qai u (a.lcm b) ≤
      Qai u a * Qai u b := by
  unfold Qai
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (QbK u a b)
    (QbK u a b).injective
theorem Qc5 (u d : ℕ) (hd : Squarefree d) :
    Qai u d =
      2 ^ (d.primeFactors.filter (fun p => ¬p ∣ u)).card := by
  rw [Qc8 u d hd]
  have hf : (∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2) =
      ∏ p ∈ d.primeFactors.filter (fun p => ¬p ∣ u), (2 : ℕ) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    split_ifs <;> simp_all
  rw [hf, Finset.prod_const]
theorem QbH (u d : ℕ) (hd : Squarefree d) :
    Qai u d ≤ 2 ^ d.primeFactors.card := by
  rw [Qc5 u d hd]
  exact Nat.pow_le_pow_right (by omega) (Finset.card_filter_le _ _)
end Problem337
end
end OAI
namespace OAI
noncomputable section
open scoped BigOperators
open Finset
namespace Problem337.GoldbachSelberg
def sieve (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Icc 1 (N - 1)) (fun x => x * (N - x)) P hP
    (Qan N) (QbE N)
    (fun p hp _ => QbG N p hp)
    (fun p hp _ => QbF N p hp (fun _ => hN))
def denominator (N P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, if d ≤ z then
    Qan N d *
      ∏ p ∈ d.primeFactors, (1 - Qan N p)⁻¹ else 0
theorem Qcb (N P z : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) :
    SelbergOptimal.normalizer (sieve N P hN hP) z = denominator N P z := by
  unfold SelbergOptimal.normalizer denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl
theorem denominator_pos (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) : 0 < denominator N P z := by
  rw [← Qcb N P z hN hP]
  exact SelbergOptimal.normalizer_pos _ hz
theorem rem_bound (N P d : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) [NeZero d] :
    |(sieve N P hN hP).rem d| ≤ Qai N d := by
  unfold sieve
  rw [PrimePairSieve.imageSieve_rem]
  simpa using Qda N d
theorem rem_lcm_bound (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(sieve N P hN hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha2 := QbH N a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := QbH N b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (Qai N (Nat.lcm a b) : ℝ) := rem_bound N P _ hN hP
    _ ≤ (Qai N a : ℝ) * Qai N b := by
      exact_mod_cast Qc6 N a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2
theorem primePairs_le (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) :
    ((PrimePairSieve.primePairs N).card : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) / denominator N P z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * P.primeFactors.card := by
  let s := sieve N P hN hP
  have he := SelbergOptimal.QhF s hz
    (fun a ha b hb => rem_lcm_bound N P hN hP a ha b hb)
  have hsum : s.siftedSum = ((PrimePairSieve.siftedPairs N P).card : ℝ) :=
    PrimePairSieve.Qdj _ _ _ _ _ _ _ _
  have hmass : s.totalMass = ((N - 1 : ℕ) : ℝ) := by
    simp [s, sieve, PrimePairSieve.imageSieve]
  have hnorm : SelbergOptimal.normalizer s z = denominator N P z :=
    Qcb N P z hN hP
  rw [hsum, hmass, hnorm] at he
  have hpairs : ((PrimePairSieve.primePairs N).card : ℝ) ≤
      (PrimePairSieve.siftedPairs N P).card + 2 * P.primeFactors.card := by
    exact_mod_cast PrimePairSieve.QcC N P hP.ne_zero
  linarith
theorem QcG (N z : ℕ) :
    denominator N (primorial z) z =
      ∑ d ∈ Icc 1 z, if Squarefree d then
        Qan N d *
          ∏ p ∈ d.primeFactors, (1 - Qan N p)⁻¹ else 0 := by
  classical
  unfold denominator
  rw [← sum_filter]
  have hsets : (primorial z).divisors.filter (fun d => d ≤ z) =
      (Icc 1 z).filter Squarefree := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hdz⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hd, hdz⟩,
        (squarefree_primorial z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)⟩
    · rintro ⟨⟨hdpos, hdz⟩, hsq⟩
      exact ⟨Nat.mem_divisors.mpr
        ⟨hsq.dvd_primorial.trans (primorial_dvd_primorial hdz),
          primorial_ne_zero z⟩, hdz⟩
  rw [hsets, sum_filter]
theorem Qgu (N : ℕ) (hN : 2 ∣ N) {z : ℕ} (hz : 1 ≤ z) :
    ((PrimePairSieve.primePairs N).card : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) / denominator N (primorial z) z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * (Nat.primesLE z).card := by
  simpa only [primeFactors_primorial] using
    primePairs_le N (primorial z) hN (squarefree_primorial z) hz
end Problem337.GoldbachSelberg
end
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qg2 {ι : Type*} (S : Finset ι) (g ℓ : ι → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p) :
    (∑ T ∈ S.powerset, (∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p)) =
      (∏ p ∈ S, (1 + g p)) * (∑ p ∈ S, g p / (1 + g p) * ℓ p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hga : 0 ≤ g a := hg a (mem_insert_self _ _)
    have hgS : ∀ p ∈ S, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hne : 1 + g a ≠ 0 := by positivity
    have hn (T : Finset ι) (hT : T ∈ S.powerset) : a ∉ T :=
      fun h => ha ((mem_powerset.mp hT) h)
    have hins :
        (∑ T ∈ S.powerset, (∏ p ∈ insert a T, g p) * (∑ p ∈ insert a T, ℓ p)) =
          g a * ℓ a * (∏ p ∈ S, (1 + g p)) +
            g a * ((∏ p ∈ S, (1 + g p)) * (∑ p ∈ S, g p / (1 + g p) * ℓ p)) := by
      calc
        _ = ∑ T ∈ S.powerset,
            (g a * ℓ a * (∏ p ∈ T, g p) + g a * ((∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p))) := by
          apply sum_congr rfl
          intro T hT
          rw [prod_insert (hn T hT), sum_insert (hn T hT)]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add, ih hgS]
    rw [sum_powerset_insert ha, hins, ih hgS, prod_insert ha, sum_insert ha]
    field_simp
    ring
lemma Qg7 {ι : Type*} (S : Finset ι) (g ℓ : ι → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hℓ : ∀ p ∈ S, 0 ≤ ℓ p)
    {L : ℝ} (hL : 0 < L)
    (hmean : (∑ p ∈ S, g p / (1 + g p) * ℓ p) ≤ L / 2) :
    (∏ p ∈ S, (1 + g p)) / 2 ≤
      ∑ T ∈ S.powerset with (∑ p ∈ T, ℓ p) ≤ L, ∏ p ∈ T, g p := by
  classical
  let Z := ∏ p ∈ S, (1 + g p)
  have hZ : 0 ≤ Z := prod_nonneg (fun p hp => by linarith [hg p hp])
  have hweight (T : Finset ι) (hT : T ∈ S.powerset) : 0 ≤ ∏ p ∈ T, g p :=
    prod_nonneg (fun p hp => hg p (mem_powerset.mp hT hp))
  have hcost (T : Finset ι) (hT : T ∈ S.powerset) : 0 ≤ ∑ p ∈ T, ℓ p :=
    sum_nonneg (fun p hp => hℓ p (mem_powerset.mp hT hp))
  have htail :
      L * (∑ T ∈ S.powerset with ¬ (∑ p ∈ T, ℓ p) ≤ L, ∏ p ∈ T, g p) ≤
        ∑ T ∈ S.powerset, (∏ p ∈ T, g p) * (∑ p ∈ T, ℓ p) := by
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro T hT
    split_ifs with h
    · simpa using mul_nonneg (hweight T hT) (hcost T hT)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (hweight T hT)
  rw [Qg2 S g ℓ hg] at htail
  have hm := mul_le_mul_of_nonneg_left hmean hZ
  have htotal := sum_filter_add_sum_filter_not S.powerset
    (fun T => (∑ p ∈ T, ℓ p) ≤ L) (fun T => ∏ p ∈ T, g p)
  rw [← prod_one_add] at htotal
  dsimp [Z] at hZ hm
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Problem337
open scoped Classical
noncomputable def Qav (N p : ℕ) : ℝ :=
  Qan N p / (1 - Qan N p)
lemma Qba {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    Qan N p < 1 :=
  QbF N p hp (fun _ => hN)
lemma Qhi {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    0 < Qav N p :=
  div_pos (QbG N p hp)
    (sub_pos.mpr (Qba hN hp))
lemma Qci {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    1 + Qav N p = (1 - Qan N p)⁻¹ := by
  have h := ne_of_gt (sub_pos.mpr (Qba hN hp))
  unfold Qav
  field_simp
  ring
lemma Qhe {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    Qav N p / (1 + Qav N p) =
      Qan N p := by
  have h := ne_of_gt (sub_pos.mpr (Qba hN hp))
  rw [Qci hN hp]
  unfold Qav
  field_simp
lemma Qhd {N : ℕ} (hN : 2 ∣ N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, Qav N p / (1 + Qav N p) * Real.log p) ≤
      2 * (∑ p ∈ P, Real.log (p : ℝ) / p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [Qhe hN (hP p hp), Qa1 N p (hP p hp)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
  split_ifs <;> simp only [div_eq_mul_inv] <;>
    nlinarith [mul_nonneg (inv_nonneg.mpr hpR.le) hlog]
lemma Qhc {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ N then 1 - 1 / (p : ℝ) else 1) ≤
      1 + Qav N p := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [Qci hN hp, Qa1 N p hp]
  by_cases hdiv : p ∣ N
  · simp only [hdiv, ite_true]
    field_simp
    nlinarith
  · have hp2 : (2 : ℝ) < p := by
      have h : 2 < p := by
        have := hp.two_le
        by_contra hc
        have he : p = 2 := by omega
        exact hdiv (he ▸ hN)
      exact_mod_cast h
    have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [hdiv, ite_false, mul_one]
    have he : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp
    have hd : (1 - 2 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 2) := by
      field_simp
    rw [he, hd, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < p - 1))
      (by linarith : (0 : ℝ) < p - 2)).mpr
    nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Problem337
open scoped Classical
lemma Qhw (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  · exact fun p hp => (hP p hp).squarefree
lemma Qcj (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (↑P.powerset : Set (Finset ℕ)) := by
  intro S hS T hT hprod
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_powerset.mp hS hp)
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.mp hT hp)
  calc
    S = (∏ p ∈ S, p).primeFactors := (Nat.primeFactors_prod hSp).symm
    _ = (∏ p ∈ T, p).primeFactors := congrArg Nat.primeFactors hprod
    _ = T := Nat.primeFactors_prod hTp
lemma Qhx (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Qan N (∏ p ∈ P, p) *
      (∏ p ∈ (∏ p ∈ P, p).primeFactors, (1 - Qan N p)⁻¹) =
      ∏ p ∈ P, Qav N p := by
  rw [(QbE N).map_prod_of_prime P hP,
    Nat.primeFactors_prod hP, ← prod_mul_distrib]
  rfl
lemma Qhv (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.log (∏ p ∈ P, (p : ℝ)) = ∑ p ∈ P, Real.log p := by
  apply Real.log_prod
  intro p hp
  exact_mod_cast (hP p hp).ne_zero
theorem Qhu (N z : ℕ) (hN : 2 ∣ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ T ∈ P.powerset with (∏ p ∈ T, p) ≤ z, ∏ p ∈ T, Qav N p) ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  let A := P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ z)
  let w := fun d : ℕ => Qan N d *
    ∏ p ∈ d.primeFactors, (1 - Qan N p)⁻¹
  have hinj := (Qcj P hP).mono (show (↑A : Set (Finset ℕ)) ⊆ ↑P.powerset by
    intro T hT
    exact (mem_filter.mp hT).1)
  have himg : A.image (fun T => ∏ p ∈ T, p) ⊆ (Icc 1 z).filter Squarefree := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_filter.mp hT).1 hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt
      (prod_pos (fun p hp => (hTp p hp).pos)), (mem_filter.mp hT).2⟩,
      Qhw T hTp⟩
  have hnonneg (d : ℕ) (_hd : d ∈ (Icc 1 z).filter Squarefree) : 0 ≤ w d := by
    have hroot : 0 ≤ Qan N d := by
      rw [Qa0]
      positivity
    apply mul_nonneg hroot
    apply prod_nonneg
    intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (Qba hN
      (Nat.mem_primeFactors.mp hp).1).le)
  calc
    _ = ∑ T ∈ A, w (∏ p ∈ T, p) := by
      apply sum_congr rfl
      intro T hT
      exact (Qhx N T
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hT).1 hp))).symm
    _ = ∑ d ∈ A.image (fun T => ∏ p ∈ T, p), w d := (sum_image hinj).symm
    _ ≤ ∑ d ∈ (Icc 1 z).filter Squarefree, w d :=
      sum_le_sum_of_subset_of_nonneg himg (fun d hd _ => hnonneg d hd)
    _ = _ := by rw [GoldbachSelberg.QcG, sum_filter]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Problem337
open scoped Classical
lemma Qck (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℕ} (hz : 0 < z) :
    (∑ p ∈ P, Real.log p) ≤ Real.log z ↔ (∏ p ∈ P, p) ≤ z := by
  have hp : 0 < ∏ p ∈ P, (p : ℝ) :=
    prod_pos (fun p hp => by exact_mod_cast (hP p hp).pos)
  rw [← Qhv P hP, Real.log_le_log_iff hp (by exact_mod_cast hz)]
  rw [← Nat.cast_prod]
  exact Nat.cast_le
theorem Qg8 (N z : ℕ) (hN : 2 ∣ N) (hz : 2 ≤ z)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hmean : 2 * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ Real.log z / 2) :
    (∏ p ∈ P, (1 + Qav N p)) / 2 ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  have hz0 : (0 : ℝ) < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have he := Qg7 P (Qav N) (fun p => Real.log p)
    (fun p hp => (Qhi hN (hP p hp)).le)
    (fun p hp => Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) hz0
    ((Qhd hN P hP).trans hmean)
  have hsets : P.powerset.filter (fun T : Finset ℕ => (∑ p ∈ T, Real.log (p : ℝ)) ≤ Real.log z) =
      P.powerset.filter (fun T => (∏ p ∈ T, p) ≤ z) := by
    ext T
    simp only [mem_filter]
    constructor
    · rintro ⟨hT, h⟩
      exact ⟨hT, (Qck T
        (fun p hp => hP p (mem_powerset.mp hT hp)) (by omega)).mp h⟩
    · rintro ⟨hT, h⟩
      exact ⟨hT, (Qck T
        (fun p hp => hP p (mem_powerset.mp hT hp)) (by omega)).mpr h⟩
  rw [hsets] at he
  exact he.trans (Qhu N z hN P hP)
theorem Qha (N z : ℕ) (hN : 2 ∣ N) (hz : 2 ≤ z)
    {y : ℝ} (hy : 1 ≤ y)
    (hscale : 4 * (Real.log y + QaD) ≤ Real.log z) :
    (∏ p ∈ sievePrimesUpTo y, (1 + Qav N p)) / 2 ≤
      GoldbachSelberg.denominator N (primorial z) z := by
  apply Qg8 N z hN hz (sievePrimesUpTo y)
    (QaW y)
  linarith [Qdg hy]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qao (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹
noncomputable def Qap (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors, Qao p
lemma QaX {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [sub_pos, div_lt_one (by positivity)]
  exact hpR
lemma Qbs {p : ℕ} (hp : p.Prime) : 0 < Qao p :=
  inv_pos.mpr (QaX hp)
lemma Qg1 {p : ℕ} (hp : p.Prime) : 1 ≤ Qao p := by
  unfold Qao
  apply (one_le_inv₀ (QaX hp)).mpr
  have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  linarith
lemma QgZ {p : ℕ} (hp : p.Prime) :
    Real.exp (1 / (p : ℝ)) ≤ Qao p := by
  apply (Real.le_log_iff_exp_le (Qbs hp)).mp
  rw [Qao, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (QaX hp)]
lemma Qg3 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ≤ ∏ p ∈ P, Qao p := by
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun p hp => QgZ (hP p hp))
lemma Qg4 :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 2 ≤ y →
      c * Real.log y ≤ ∏ p ∈ sievePrimesUpTo y, Qao p := by
  obtain ⟨C, hC⟩ := Qbr
  refine ⟨Real.exp (-C), Real.exp_pos _, ?_⟩
  intro y hy
  have hy1 : 1 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hsum : Real.log (Real.log y) - C ≤ ∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ) := by
    linarith [(abs_le.mp (hC y hy)).1]
  calc
    Real.exp (-C) * Real.log y = Real.exp (Real.log (Real.log y) - C) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog]
      ring
    _ ≤ Real.exp (∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) := Real.exp_le_exp.mpr hsum
    _ ≤ _ := Qg3 _ (QaW y)
lemma Qcl (N : ℕ) : 0 < Qap N := by
  apply prod_pos
  intro p hp
  exact Qbs (Nat.mem_primeFactors.mp hp).1
lemma QhB (N : ℕ) : 1 ≤ Qap N := by
  apply one_le_prod
  intro p hp
  exact Qg1 (Nat.mem_primeFactors.mp hp).1
lemma QhA {N : ℕ} (hN : N ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (Qap N)⁻¹ ≤ ∏ p ∈ P, (if p ∣ N then 1 - 1 / (p : ℝ) else 1) := by
  have hsub : P.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hN⟩
  have he := prod_le_prod_of_subset_of_le_one (f := fun p : ℕ => 1 - 1 / (p : ℝ)) hsub
    (fun p hp => (QaX (Nat.mem_primeFactors.mp hp).1).le)
    (fun p _ _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
  simpa only [Qap, Qao, ← prod_inv_distrib, inv_inv, prod_filter] using he
lemma Qhh {N : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, Qao p) ^ 2 / Qap N ≤
      ∏ p ∈ P, (1 + Qav N p) := by
  have hnonneg : 0 ≤ (∏ p ∈ P, Qao p) ^ 2 := sq_nonneg _
  calc
    _ ≤ (∏ p ∈ P, Qao p) ^ 2 *
        (∏ p ∈ P, (if p ∣ N then 1 - 1 / (p : ℝ) else 1)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (QhA hN0 P hP) hnonneg
    _ = ∏ p ∈ P, (Qao p ^ 2 * (if p ∣ N then 1 - 1 / (p : ℝ) else 1)) := by
      rw [prod_mul_distrib, prod_pow]
    _ ≤ _ := by
      apply prod_le_prod
      · intro p hp
        apply mul_nonneg (sq_nonneg _)
        split_ifs
        · exact (QaX (hP p hp)).le
        · norm_num
      · exact fun p hp => Qhc hN (hP p hp)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Problem337
open scoped Classical
lemma Qhb :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      ∀ y : ℝ, 2 ≤ y →
      4 * (Real.log y + QaD) ≤ Real.log z →
      c * Real.log y ^ 2 / Qap N ≤
        GoldbachSelberg.denominator N (primorial z) z := by
  obtain ⟨c, hc, hEuler⟩ := Qg4
  refine ⟨c ^ 2 / 2, by positivity, ?_⟩
  intro N z hN hN0 hz y hy hscale
  have hylog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have he := pow_le_pow_left₀ (mul_nonneg hc.le hylog) (hEuler y hy) 2
  have hprod := Qhh hN hN0 (sievePrimesUpTo y) (QaW y)
  have hden := Qha N z hN hz (by linarith) hscale
  have hS := Qcl N
  have hdiv := div_le_div_of_nonneg_right he hS.le
  calc
    _ = (c * Real.log y) ^ 2 / Qap N / 2 := by ring
    _ ≤ (∏ p ∈ sievePrimesUpTo y, Qao p) ^ 2 / Qap N / 2 := by
      linarith
    _ ≤ (∏ p ∈ sievePrimesUpTo y, (1 + Qav N p)) / 2 := by linarith
    _ ≤ _ := hden
theorem Qg9 :
    ∃ c : ℝ, 0 < c ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      8 * (QaD + Real.log 2) ≤ Real.log z →
      c * Real.log z ^ 2 / Qap N ≤
        GoldbachSelberg.denominator N (primorial z) z := by
  obtain ⟨c, hc, hden⟩ := Qhb
  refine ⟨c / 64, by positivity, ?_⟩
  intro N z hN hN0 hz hscale
  let y := Real.exp (Real.log z / 8)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hy : 2 ≤ y := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    linarith [Qdd]
  have hylog : Real.log y = Real.log z / 8 := Real.log_exp _
  have ht : 4 * (Real.log y + QaD) ≤ Real.log z := by
    rw [hylog]
    linarith
  have he := hden N z hN hN0 hz y hy ht
  rw [hylog] at he
  convert! he using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Problem337
open scoped Classical
lemma Qhz (z : ℕ) : (Nat.primesLE z).card ≤ z := by
  have hs : Nat.primesLE z ⊆ Icc 1 z := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  simpa using card_le_card hs
theorem Qhf :
    ∃ C : ℝ, 0 < C ∧ ∀ N z : ℕ, 2 ∣ N → N ≠ 0 → 2 ≤ z →
      8 * (QaD + Real.log 2) ≤ Real.log z →
      ((PrimePairSieve.primePairs N).card : ℝ) ≤
        C * N * Qap N / Real.log z ^ 2 +
          (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z := by
  obtain ⟨c, hc, hden⟩ := Qg9
  refine ⟨1 / c, by positivity, ?_⟩
  intro N z hN hN0 hz hscale
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hS := Qcl N
  have hd := hden N z hN hN0 hz hscale
  have hmain : ((N - 1 : ℕ) : ℝ) / GoldbachSelberg.denominator N (primorial z) z ≤
      (1 / c) * N * Qap N / Real.log z ^ 2 := by
    calc
      _ ≤ (N : ℝ) / GoldbachSelberg.denominator N (primorial z) z := by
        apply div_le_div_of_nonneg_right _ (GoldbachSelberg.denominator_pos N (primorial z)
          hN (squarefree_primorial z) (by omega)).le
        exact_mod_cast Nat.sub_le N 1
      _ ≤ (N : ℝ) / (c * Real.log z ^ 2 / Qap N) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hd
      _ = _ := by field_simp
  have hp := GoldbachSelberg.Qgu N hN (z := z) (by omega)
  have hcard : ((Nat.primesLE z).card : ℝ) ≤ z := by exact_mod_cast Qhz z
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qhp {x : ℝ} (hx : 1 ≤ x)
    (hlog : 16 * Real.log 2 ≤ Real.log x) (hlarge : 4 ≤ x ^ (1 / 8 : ℝ)) :
    let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
    2 ≤ z ∧ (z : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      Real.log x / 16 ≤ Real.log z ∧ Real.log z ≤ Real.log x := by
  let y := x ^ (1 / 8 : ℝ)
  let z := ⌊y⌋₊
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hz2 : 2 ≤ z := (Nat.le_floor_iff hy0.le).mpr (by dsimp [y]; linarith)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hzy : (z : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyz : y / 2 ≤ (z : ℝ) := by
    have hf := Nat.lt_floor_add_one y
    change y < (z : ℝ) + 1 at hf
    dsimp [y] at *
    linarith
  have hlow := Real.log_le_log (div_pos hy0 (by norm_num)) hyz
  rw [Real.log_div hy0.ne' (by norm_num), show Real.log y = (1 / 8 : ℝ) * Real.log x from
    Real.log_rpow hx0 _] at hlow
  have hyx : y ≤ x := Real.rpow_le_self_of_one_le hx (by norm_num)
  exact ⟨hz2, hzy, by linarith, Real.log_le_log hz0 (hzy.trans hyx)⟩
lemma Qhn {x : ℝ} {z : ℕ} (hx : 1 ≤ x)
    (hlog : 1 ≤ Real.log x) (hz : (z : ℝ) ≤ x ^ (1 / 8 : ℝ))
    (hzlog : Real.log z ≤ Real.log x) (hzlog0 : 0 ≤ Real.log z)
    (hsmall : Real.log x ^ 6 ≤ (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ)) :
    (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤ x / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hy0 : 0 ≤ x ^ (1 / 8 : ℝ) := (zero_le_one.trans hy1)
  have hz2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz 2
  have hlogs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log z)
    (show 1 + Real.log z ≤ 2 * Real.log x by linarith) 4
  have h6 : Real.log x ^ 2 ≤ Real.log x ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
  have hy2 : x ^ (1 / 8 : ℝ) ≤ (x ^ (1 / 8 : ℝ)) ^ 2 := by nlinarith
  have hterm : (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤
      (x ^ (1 / 8 : ℝ)) ^ 2 * (16 * Real.log x ^ 4 + 2) := by
    have hp := mul_le_mul hz2 hlogs (by positivity) (by positivity)
    nlinarith
  have hpoly : (16 * Real.log x ^ 4 + 2) * Real.log x ^ 2 ≤ 18 * Real.log x ^ 6 := by
    nlinarith
  have hpow : (x ^ (1 / 8 : ℝ)) ^ 2 * x ^ (1 / 2 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    norm_num
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log x))).mpr
  calc
    _ ≤ ((x ^ (1 / 8 : ℝ)) ^ 2 * (16 * Real.log x ^ 4 + 2)) * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right hterm (sq_nonneg _)
    _ = (x ^ (1 / 8 : ℝ)) ^ 2 * ((16 * Real.log x ^ 4 + 2) * Real.log x ^ 2) := by ring
    _ ≤ (x ^ (1 / 8 : ℝ)) ^ 2 * (18 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
    _ ≤ (x ^ (1 / 8 : ℝ)) ^ 2 * (18 * ((1 / 32 : ℝ) * x ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (sq_nonneg _)
    _ = (18 / 32 : ℝ) * x ^ (3 / 4 : ℝ) := by rw [← hpow]; ring
    _ ≤ x ^ (3 / 4 : ℝ) := by nlinarith [Real.rpow_nonneg hx0.le (3 / 4 : ℝ)]
    _ ≤ x := Real.rpow_le_self_of_one_le hx (by norm_num)
theorem Qho (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
      2 ≤ z ∧ A ≤ Real.log z ∧ Real.log x ≤ 16 * Real.log z ∧
        (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 + 2 * z ≤ x / Real.log x ^ 2 := by
  have hl := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (max (16 * A) (16 * Real.log 2))))
  have hy := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hs := (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hy, hs] with x hx hl hy hs
  have hlog : 1 ≤ Real.log x := (le_max_left _ _).trans hl
  have hA : 16 * A ≤ Real.log x := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have h2 : 16 * Real.log 2 ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  obtain ⟨hz, hzx, hlow, hhigh⟩ := Qhp hx h2 hy
  have hsmall : Real.log x ^ 6 ≤ (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [show Real.log x ^ (6 : ℝ) = Real.log x ^ (6 : ℕ) from Real.rpow_natCast _ _] at hs
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ Real.log x ^ (6 : ℕ)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (1 / 2 : ℝ))] using hs
  refine ⟨hx, hlog, hz, by linarith, by linarith, ?_⟩
  exact Qhn hx hlog hzx hhigh
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x ^ (1 / 8 : ℝ)⌋₊ by omega))) hsmall
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Problem337
lemma Qhm {C x L l S n : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hL : 0 < L) (hl : 0 < l)
    (hS : 1 ≤ S) (_hn : 0 ≤ n) (hnx : n ≤ 4 * x) (hLl : L ≤ 16 * l) :
    C * n * S / l ^ 2 + x / L ^ 2 ≤ (1024 * C + 1) * x * S / L ^ 2 := by
  have hS0 : 0 ≤ S := by linarith
  have hLsq : L ^ 2 ≤ 256 * l ^ 2 := by nlinarith
  have hratio : 1 / l ^ 2 ≤ 256 / L ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hl) (sq_pos_of_pos hL)).mpr
    nlinarith
  have hnS : C * n * S ≤ 4 * C * x * S := by
    nlinarith [mul_le_mul_of_nonneg_right hnx (mul_nonneg hC hS0)]
  have hxS : x ≤ x * S := by nlinarith
  calc
    _ = (C * n * S) * (1 / l ^ 2) + x / L ^ 2 := by ring
    _ ≤ (4 * C * x * S) * (256 / L ^ 2) + (x * S) / L ^ 2 := by
      apply add_le_add
      · exact mul_le_mul hnS hratio (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right hxS (sq_nonneg _)
    _ = _ := by ring
theorem Qhg :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ 1 ≤ Real.log x ∧ ∀ N : ℕ, N ≠ 0 → 2 ∣ N → (N : ℝ) ≤ 4 * x →
        ((PrimePairSieve.primePairs N).card : ℝ) ≤
          C * x * Qap N / Real.log x ^ 2 := by
  obtain ⟨C, hC, hpairs⟩ := Qhf
  refine ⟨1024 * C + 1, by positivity, ?_⟩
  filter_upwards [Qho (8 * (QaD + Real.log 2))]
    with x hx
  obtain ⟨hx1, hxlog, hz2, hzscale, hzlog, hzerr⟩ := hx
  refine ⟨hx1, hxlog, ?_⟩
  intro N hN0 hN hNx
  let z := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hzlogpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have he := hpairs N z hN hN0 hz2 hzscale
  have halg := Qhm hC.le (by linarith : 0 ≤ x)
    (by linarith : 0 < Real.log x) hzlogpos (QhB N)
    (Nat.cast_nonneg N) hNx hzlog
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qch {p : ℕ} (hp : p.Prime) :
    Qao p = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold Qao
  field_simp
lemma Qg0 {p : ℕ} (hp : p.Prime) : Qao p ≤ 2 := by
  rw [Qch hp]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr
  linarith
lemma Qg5 {p : ℕ} (hp : p.Prime) :
    Qao p ^ 2 ≤ 1 + 6 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [Qch hp, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp1)).mpr
  apply (mul_le_mul_iff_right₀ hp0).mp
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hpR) (show (0 : ℝ) ≤ 4 * p - 3 by linarith)]
lemma Qg6 {p : ℕ} (hp : p.Prime) (hp36 : 36 ≤ p) :
    Qao p ^ 2 ≤ 1 + 1 / Real.sqrt (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs0 := Real.sqrt_pos.mpr hp0
  have hs2 := Real.sq_sqrt hp0.le
  have hs6 : (6 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have : (36 : ℝ) ≤ p := by exact_mod_cast hp36
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have he : 6 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by
    apply (div_le_div_iff₀ hp0 hs0).mpr
    nlinarith
  exact (Qg5 hp).trans (by linarith)
lemma QhE (N : ℕ) :
    Qap N ^ 2 ≤
      (4 : ℝ) ^ 36 * (∏ p ∈ N.primeFactors, (1 + 1 / Real.sqrt (p : ℝ))) := by
  let P := N.primeFactors
  let S := P.filter (fun p => p < 36)
  have hsmall : S.card ≤ 36 := by
    have hs : S ⊆ range 36 := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs
  have hfac (p : ℕ) (hp : p ∈ P) :
      Qao p ^ 2 ≤ (if p < 36 then 4 else 1) * (1 + 1 / Real.sqrt (p : ℝ)) := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    by_cases h36 : p < 36
    · rw [if_pos h36]
      have he := pow_le_pow_left₀ (Qbs hprime).le (Qg0 hprime) 2
      have : 0 ≤ 1 / Real.sqrt (p : ℝ) := by positivity
      nlinarith
    · rw [if_neg h36, one_mul]
      exact Qg6 hprime (by omega)
  have hp := prod_le_prod (fun p _ => sq_nonneg (Qao p)) hfac
  have hconst : (∏ p ∈ P, (if p < 36 then (4 : ℝ) else 1)) ≤ (4 : ℝ) ^ 36 := by
    have he : (∏ p ∈ P, (if p < 36 then (4 : ℝ) else 1)) = (4 : ℝ) ^ S.card := by
      rw [← prod_filter]
      simp only [S, prod_const]
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) hsmall
  rw [prod_mul_distrib, prod_pow] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hconst
    (prod_nonneg (fun p _ => by positivity)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgY {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn hdn).trans hnN⟩, hdn⟩
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
theorem QgX (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ d, 0 ≤ a d) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, a d) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, a d / d := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then a d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [QgY (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, sum_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then a d else 0 := sum_comm
    _ = ∑ d ∈ Icc 1 N, a d * ((N / d : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro d hd
      have hc := Qb6 (N := N) (mem_Icc.mp hd).1
      rw [show (∑ n ∈ Icc 1 N, if d ∣ n then a d else 0) =
          a d * (∑ n ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0) by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        split_ifs <;> simp]
      rw [hc]
    _ ≤ ∑ d ∈ Icc 1 N, a d * ((N : ℝ) / d) := by
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (ha d)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
lemma Qhj {d : ℕ} (hd : 0 < d) :
    (1 / Real.sqrt (d : ℝ)) / d = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_div, Real.rpow_neg hdr.le, one_div, Real.sqrt_eq_rpow]
  congr 1
  calc
    (d : ℝ) ^ (1 / 2 : ℝ) * d = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (d : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hdr]; norm_num
theorem Qhk (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) ≤
      (N : ℝ) * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  apply (QgX N (fun d => 1 / Real.sqrt (d : ℝ)) (by intro d; positivity)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    _ = ∑ d ∈ Icc 1 N, (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply sum_congr rfl
      intro d hd
      exact Qhj (mem_Icc.mp hd).1
    _ ≤ _ := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).sum_le_tsum _
      (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qht (P : Finset ℕ) :
    (∏ p ∈ P, 1 / Real.sqrt (p : ℝ)) = 1 / Real.sqrt ((∏ p ∈ P, p : ℕ) : ℝ) := by
  simp only [one_div]
  rw [Nat.cast_prod, Real.sqrt_prod P (fun p _ => Nat.cast_nonneg p)]
  exact prod_inv_distrib _
lemma Qhr {N : ℕ} (hN : N ≠ 0) :
    (∏ p ∈ N.primeFactors, (1 + 1 / Real.sqrt (p : ℝ))) ≤
      ∑ d ∈ N.divisors, 1 / Real.sqrt (d : ℝ) := by
  let P := N.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hi := Qcj P hP
  have himg : P.powerset.image (fun T => ∏ p ∈ T, p) ⊆ N.divisors := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    apply Nat.mem_divisors.mpr
    exact ⟨(Finset.prod_dvd_prod_of_subset T P (fun p => p) (mem_powerset.mp hT)).trans
      (Nat.prod_primeFactors_dvd N), hN⟩
  calc
    _ = ∑ T ∈ P.powerset, ∏ p ∈ T, 1 / Real.sqrt (p : ℝ) := prod_one_add P
    _ = ∑ T ∈ P.powerset, 1 / Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro T _
      exact Qht T
    _ = ∑ d ∈ P.powerset.image (fun T => ∏ p ∈ T, p), 1 / Real.sqrt (d : ℝ) :=
      (sum_image (f := fun d : ℕ => 1 / Real.sqrt (d : ℝ)) hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
lemma QhD {N : ℕ} (hN : N ≠ 0) :
    Qap N ^ 2 ≤
      (4 : ℝ) ^ 36 * (∑ d ∈ N.divisors, 1 / Real.sqrt (d : ℝ)) :=
  (QhE N).trans
    (mul_le_mul_of_nonneg_left (Qhr hN) (by positivity))
noncomputable def QaJ : ℝ :=
  (4 : ℝ) ^ 36 * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ)))
lemma Qcm : 0 ≤ QaJ := by
  unfold QaJ
  positivity
theorem QhC (N : ℕ) :
    (∑ n ∈ Icc 1 N, Qap n ^ 2) ≤ QaJ * N := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (4 : ℝ) ^ 36 * (∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) := by
      apply sum_le_sum
      intro n hn
      exact QhD (by have := (mem_Icc.mp hn).1; omega)
    _ = (4 : ℝ) ^ 36 * (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, 1 / Real.sqrt (d : ℝ)) :=
      (mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ 36 * ((N : ℝ) * (∑' d : ℕ, (d : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (Qhk N) (by positivity)
    _ = _ := by unfold QaJ; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter Problem337
open scoped Classical Pointwise
lemma Qhs (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card ≤ (PrimePairSieve.primePairs N).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, hsum⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    have hp2 := (hP p hp).two_le
    have hq2 := (hP q hq).two_le
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      hP p hp, by convert! hP q hq using 1; omega⟩
  · rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs heq
    have hsum1 := (mem_filter.mp hpq).2
    have hsum2 := (mem_filter.mp hrs).2
    change p = r at heq
    apply Prod.ext heq
    omega
lemma Qhy {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : N ∈ P + P) : 2 ∣ N := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hN
  have hpodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hqodd := (hP q hq).1.odd_of_ne_two (hP q hq).2
  exact (hpodd.add_odd hqodd).two_dvd
theorem Qhq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ 2 * x) →
      (Finset.addEnergy P P : ℝ) ≤ C * x ^ 3 / Real.log x ^ 4 := by
  obtain ⟨C, hC, hevent⟩ := Qhg
  refine ⟨4 * C ^ 2 * (QaJ + 1), by
    have := Qcm
    positivity, ?_⟩
  filter_upwards [hevent] with x hx
  obtain ⟨hx1, hxlog, hpairs⟩ := hx
  intro P hP
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  let A := C * x / Real.log x ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsub : P + P ⊆ Icc 1 ⌊4 * x⌋₊ := by
    intro N hN
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hN
    have hp2 := (hP p hp).1.two_le
    have hq2 := (hP q hq).1.two_le
    apply mem_Icc.mpr
    constructor
    · omega
    · apply (Nat.le_floor_iff (by positivity : 0 ≤ 4 * x)).mpr
      push_cast
      linarith [(hP p hp).2.2, (hP q hq).2.2]
  have hpair (N : ℕ) (hN : N ∈ P + P) :
      (((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card : ℝ) ≤ A * Qap N := by
    have hNI := mem_Icc.mp (hsub hN)
    have hNx : (N : ℝ) ≤ 4 * x :=
      (show (N : ℝ) ≤ ⌊4 * x⌋₊ by exact_mod_cast hNI.2).trans (Nat.floor_le (by positivity))
    calc
      _ ≤ ((PrimePairSieve.primePairs N).card : ℝ) := by
        exact_mod_cast Qhs P (fun p hp => (hP p hp).1) N
      _ ≤ C * x * Qap N / Real.log x ^ 2 := hpairs N (by omega)
        (Qhy (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hN) hNx
      _ = _ := by dsimp [A]; ring
  have henergy : (Finset.addEnergy P P : ℝ) ≤
      A ^ 2 * (∑ N ∈ Icc 1 ⌊4 * x⌋₊, Qap N ^ 2) := by
    rw [Finset.addEnergy_eq_sum_sq', Nat.cast_sum]
    calc
      _ = ∑ N ∈ P + P, (((P ×ˢ P).filter (fun v => v.1 + v.2 = N)).card : ℝ) ^ 2 := by
        simp only [Nat.cast_pow]
      _ ≤ ∑ N ∈ P + P, (A * Qap N) ^ 2 := by
        apply sum_le_sum
        intro N hN
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hpair N hN) 2
      _ = A ^ 2 * (∑ N ∈ P + P, Qap N ^ 2) := by
        simp only [mul_pow, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => sq_nonneg _)) (sq_nonneg _)
  have havg := QhC ⌊4 * x⌋₊
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 4 * x)
  have hK := Qcm
  calc
    _ ≤ A ^ 2 * (QaJ * ⌊4 * x⌋₊) :=
      henergy.trans (mul_le_mul_of_nonneg_left havg (sq_nonneg _))
    _ ≤ A ^ 2 * (QaJ * (4 * x)) := by
      gcongr
    _ ≤ A ^ 2 * ((QaJ + 1) * (4 * x)) := by
      gcongr
      linarith
    _ = _ := by dsimp [A]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QeQ :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (P : Finset ℕ) (N : ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ N) → (N : ℝ) ≤ 2 * R →
      ∀ H W V : ℝ, 1 ≤ W → W ≤ R →
      ∀ (a : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ H / W →
      R ≤ H / W → 0 ≤ V → V ≤ H / R →
      ∀ α : ℝ, IsCoprime (q : ℤ) a →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        Qad V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))) ≤
          C * H * R ^ 3 * (1 + Real.log H) / (W * Real.log R ^ 4) := by
  obtain ⟨C, hC, henergy⟩ := Qhq
  refine ⟨192 * C, by positivity, ?_⟩
  filter_upwards [henergy, eventually_ge_atTop (1 : ℝ)] with R henergy hR
  intro P N hP hN H W V hW hWR a q hq hWq hqH hRH hV hVR α hcop happ
  have hE := henergy P (fun p hp =>
    ⟨(hP p hp).1, (hP p hp).2.1,
      (show (p : ℝ) ≤ N by exact_mod_cast (hP p hp).2.2).trans hN⟩)
  have hkernel := Qez P N (fun p hp => (hP p hp).2.2)
    α V hV a q hq hcop happ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hparam := Qes R H W (q : ℝ) V hR hW hWR hWq hqH hRH hV hVR
  have hmon :
      2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      2 * (3 * (4 * R + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hnum : 3 * (2 * (N : ℝ) + 1) ≤ 3 * (4 * R + 1) := by linarith
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (div_le_div_of_nonneg_right hnum hqpos.le) le_rfl
  have hparam0 : 0 ≤ 192 * H * (1 + Real.log H) / W :=
    (by positivity : 0 ≤
      2 * (3 * (2 * (N : ℝ) + 1) / q + 1) *
        (2 * V + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))) |>.trans (hmon.trans hparam)
  calc
    _ ≤ (Finset.addEnergy P P : ℝ) *
        (192 * H * (1 + Real.log H) / W) :=
      hkernel.trans (mul_le_mul_of_nonneg_left (hmon.trans hparam) (Nat.cast_nonneg _))
    _ ≤ (C * R ^ 3 / Real.log R ^ 4) *
        (192 * H * (1 + Real.log H) / W) := mul_le_mul_of_nonneg_right hE hparam0
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QdR :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (P : Finset ℕ) (N X M H d : ℕ), 0 < d →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ (p : ℝ) ∧ p ≤ N) → (N : ℝ) ≤ 2 * R →
      ∀ (a c : ℕ → ℂ), (∀ m ∈ range M, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ R → R ≤ (H : ℝ) / W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖Qak P M H d a c α k‖) ^ 4 ≤
        C * (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) * H * R ^ 3 *
          (1 + Real.log (2 * (H : ℝ))) / (W * Real.log R ^ 4) := by
  obtain ⟨C, hC, hk⟩ := QeQ
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with R hk hR
  intro P N X M H d hd hP hN a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hW0 : 0 < W := by linarith
  have hR0 : 0 < R := by linarith
  have hHR : R ≤ (H : ℝ) := by
    exact (le_mul_of_one_le_right hR0.le hW).trans ((le_div_iff₀ hW0).mp hRH)
  have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hdouble : ∀ p ∈ P, 0 < p ∧ ∀ s ∈ P, s ≤ 2 * p := by
    intro p hp
    have hpR := (hP p hp).2.2.1
    constructor
    · have hp1 : (1 : ℝ) ≤ p := hR.trans hpR
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp1)
    · intro s hs
      have hsN : (s : ℝ) ≤ N := by exact_mod_cast (hP s hs).2.2.2
      have hsp : (s : ℝ) ≤ 2 * (p : ℝ) := by linarith
      exact_mod_cast hsp
  have hV : ∀ p ∈ P, (H : ℝ) / (d * p : ℕ) + 1 ≤ 2 * (H : ℝ) / R := by
    intro p hp
    have hpR := (hP p hp).2.2.1
    have hd1 : 1 ≤ d := hd
    have hdp : R ≤ ((d * p : ℕ) : ℝ) := by
      have hpdp : p ≤ d * p := by nlinarith
      exact hpR.trans (by exact_mod_cast hpdp)
    have hdiv : (H : ℝ) / (d * p : ℕ) ≤ (H : ℝ) / R :=
      div_le_div_of_nonneg_left hH0 hR0 hdp
    have hone : 1 ≤ (H : ℝ) / R := (le_div_iff₀ hR0).mpr (by simpa using hHR)
    calc
      _ ≤ (H : ℝ) / R + (H : ℝ) / R := add_le_add hdiv hone
      _ = _ := by ring
  have hbilinear := QdP P X M H d hd hdouble a c ha hc α
    (2 * (H : ℝ) / R) hV
  have hHdiv : (H : ℝ) / W ≤ (2 * (H : ℝ)) / W := by gcongr; linarith
  have hkernel := hk P N (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.2⟩)
    hN (2 * (H : ℝ)) W (2 * (H : ℝ) / R) hW hWR r q hq hWq
    (hqH.trans hHdiv) (hRH.trans hHdiv) (by positivity) (le_refl _) α hcop happ
  have hfactor : 0 ≤ (M : ℝ) ^ 3 * (X * (3 * H + 1) ^ 3 : ℕ) := by positivity
  apply hbilinear.trans
  convert! mul_le_mul_of_nonneg_left hkernel hfactor using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QdW (X H R p k : ℕ) (hR : 0 < R)
    (hRp : R ≤ p) (hk : k < X) :
    (k + H) / p < (X + H) / R + 1 := by
  have h₁ : (k + H) / p ≤ (k + H) / R := Nat.div_le_div_left hRp hR
  have h₂ : (k + H) / R ≤ (X + H) / R := Nat.div_le_div_right (by omega)
  omega
lemma QdX (X H R : ℕ) (hR : 0 < R)
    (hRX : R ≤ X) (hHX : H ≤ X) :
    (((X + H) / R + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hHX' : (H : ℝ) ≤ X := by exact_mod_cast hHX
  have hRX' : (R : ℝ) ≤ X := by exact_mod_cast hRX
  have hdiv : (((X + H) / R : ℕ) : ℝ) ≤ ((X : ℝ) + H) / R := by
    simpa only [Nat.cast_add] using (Nat.cast_div_le (m := X + H) (n := R) (α := ℝ))
  push_cast
  calc
    _ ≤ ((X : ℝ) + H) / R + 1 := add_le_add hdiv le_rfl
    _ ≤ 3 * (X : ℝ) / R := by
      apply (le_div_iff₀ hR0).mpr
      rw [add_mul, div_mul_cancel₀ _ hR0.ne', one_mul]
      linarith
lemma Qem (X H : ℕ) (hH : 1 ≤ H) :
    (X * (3 * H + 1) ^ 3 : ℕ) ≤ 64 * (X : ℝ) * (H : ℝ) ^ 3 := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hbase : 3 * (H : ℝ) + 1 ≤ 4 * H := by linarith
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (H : ℝ) + 1) hbase 3
  push_cast
  calc
    _ ≤ (X : ℝ) * (4 * H) ^ 3 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg X)
    _ = _ := by ring
lemma QdY (X H R : ℕ) (hR : 0 < R)
    (hRX : R ≤ X) (hHX : H ≤ X) (hH : 1 ≤ H) :
    ((((X + H) / R + 1 : ℕ) : ℝ) ^ 3 *
        (X * (3 * H + 1) ^ 3 : ℕ) * H * (R : ℝ) ^ 3) ≤
      1728 * (X : ℝ) ^ 4 * (H : ℝ) ^ 4 := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hM := QdX X H R hR hRX hHX
  have hO := Qem X H hH
  calc
    ((((X + H) / R + 1 : ℕ) : ℝ) ^ 3 *
        (X * (3 * H + 1) ^ 3 : ℕ) * H * (R : ℝ) ^ 3) ≤
        (3 * (X : ℝ) / R) ^ 3 * (64 * (X : ℝ) * (H : ℝ) ^ 3) * H * (R : ℝ) ^ 3 := by
      gcongr
    _ = _ := by field_simp [hR0]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qd0 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (P : Finset ℕ) (X H : ℕ), 1 ≤ H → H ≤ X → R ≤ X →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ p ∧ p ≤ 2 * R) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ (R : ℝ) → (R : ℝ) ≤ (H : ℝ) / W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q : ℝ) → (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖Qak P ((X + H) / R + 1) H 1 a c α k‖) ^ 4 ≤
        C * (X : ℝ) ^ 4 * (H : ℝ) ^ 4 * (1 + Real.log (2 * (H : ℝ))) /
          (W * Real.log (R : ℝ) ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := QdR
  refine ⟨1728 * C, by positivity, ?_⟩
  have hb : ∀ᶠ R : ℕ in atTop, _ :=
    tendsto_natCast_atTop_atTop.eventually hbound
  filter_upwards [hb, eventually_ge_atTop 2] with R hbound hR
  intro P X H hH hHX hRX hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hR0 : 0 < R := by omega
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (R : ℝ) ≤ p ∧ p ≤ 2 * R := by
    intro p hp
    exact ⟨(hP p hp).1, (hP p hp).2.1, by exact_mod_cast (hP p hp).2.2.1,
      (hP p hp).2.2.2⟩
  have hbil := hbound P (2 * R) X ((X + H) / R + 1) H 1 (by norm_num) hp
    (by simp) a c (fun m _ => ha m) hc W hW hWR hRH
    r q hq hWq hqH α hcop happ
  have hlog : 0 ≤ 1 + Real.log (2 * (H : ℝ)) := by
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hh : 1 ≤ 2 * (H : ℝ) := by linarith
    linarith [Real.log_nonneg hh]
  have hK : 0 ≤ (1 + Real.log (2 * (H : ℝ))) / (W * Real.log (R : ℝ) ^ 4) :=
    div_nonneg hlog (mul_nonneg (by linarith) (by positivity))
  have hcore := mul_le_mul_of_nonneg_left
    (QdY X H R hR0 hRX hHX hH) hC.le
  have hfinal := mul_le_mul_of_nonneg_right hcore hK
  apply hbil.trans
  convert! hfinal using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaI (P : Finset ℕ) (A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then
    A p * B (n / p) / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0
lemma QeD (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (C A B : ℕ → ℂ) (hC : OneBounded C) (hA : OneBounded A) (hB : OneBounded B)
    (hproduct : ∀ p ∈ P, ∀ m, 0 < m → ¬p ∣ m → C (p * m) = A p * B m)
    {n : ℕ} (hn : 0 < n) :
    ‖(if Qae P n = 0 then 0 else C n) -
      QaI P A B n‖ ≤ 3 * Qau P n := by
  have he : (if Qae P n = 0 then 0 else C n) -
      QaI P A B n =
      QaU P C n + QaT P (fun _ _ => True) C A B n := by
    have hterm (p : ℕ) :
        (if p ∣ n ∧ True then
          (C n - A p * B (n / p)) / ((Qae P (n / p) + 1 : ℕ) : ℂ)
        else 0) =
        (if p ∣ n then C n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) -
        (if p ∣ n then A p * B (n / p) /
          ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) := by
      by_cases hp : p ∣ n <;> simp [hp, sub_div]
    have hsum : QaT P (fun _ _ => True) C A B n =
        ∑ p ∈ P,
          ((if p ∣ n then C n / ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) -
          (if p ∣ n then A p * B (n / p) /
            ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0)) := by
      unfold QaT
      apply sum_congr rfl
      intro p _
      simpa only [and_true] using hterm p
    rw [hsum, sum_sub_distrib]
    unfold QaI QaU
    ring
  rw [he]
  have hden := QfQ P hP C hC hn
  have hprod := QfJ P hP (fun _ _ => True) C A B hC hA hB hproduct hn
  exact (norm_add_le _ _).trans (by linarith)
lemma Qe0 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {n : ℕ} (hn : 0 < n) :
    ‖Qah J P F n -
      QaI (P j) F (Qah (J.erase j) P F) n‖ ≤
      3 * Qau (P j) n := by
  have hh := QeD (P j) (hP j hj)
    (Qah J P F) F (Qah (J.erase j) P F)
    (Qbn J P F hFb) hFb
    (Qbn (J.erase j) P F hFb)
    (fun p hp m hm hpm => Qff J P hP hdis hj F hF hp hm hpm)
    hn
  simpa only [Qah, Qfk J P hj F] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaN (P : Finset ℕ) (B : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else B m / ((Qae P m + 1 : ℕ) : ℂ)
lemma QeC (P : Finset ℕ) (B : ℕ → ℂ)
    (hB : OneBounded B) (m : ℕ) : ‖QaN P B m‖ ≤ 1 := by
  unfold QaN
  split_ifs with hm
  · simp
  · rw [norm_div, Complex.norm_natCast]
    apply (div_le_self (norm_nonneg _) (by norm_num)).trans
    exact hB m (Nat.pos_of_ne_zero hm)
lemma QdS (P : Finset ℕ) (M H d : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) (k : ℕ) :
    Qak P M H d (fun m => if m = 0 then 0 else a m) c α k =
      Qak P M H d a c α k := by
  unfold Qak
  apply sum_congr rfl
  intro m _
  by_cases hm : m = 0
  · subst m
    simp [Qag, Qaf]
  · simp only [if_neg hm]
lemma QdZ (p M k H : ℕ) (hp : 0 < p)
    (hM : (k + H) / p < M) (F : ℕ → ℂ) :
    (∑ n ∈ Icc (k + 1) (k + H), if p ∣ n then F n else 0) =
      ∑ m ∈ Qaf M p k H, F (p * m) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun m _ => p * m)
  · intro m hm
    have hh := (QaK M p k H m hp).mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hh.2.2⟩, dvd_mul_right p m⟩
  · intro m _ n _ hmn
    exact Nat.eq_of_mul_eq_mul_left hp hmn
  · intro n hn
    obtain ⟨hnI, hpn⟩ := mem_filter.mp hn
    have hnI' := mem_Icc.mp hnI
    refine ⟨n / p, (QaK M p k H (n / p) hp).mpr ?_,
      Nat.mul_div_cancel' hpn⟩
    have hdiv : n / p ≤ (k + H) / p := Nat.div_le_div_right hnI'.2
    refine ⟨hdiv.trans_lt hM, ?_, ?_⟩
    · rw [Nat.mul_div_cancel' hpn]
      omega
    · simpa only [Nat.mul_div_cancel' hpn] using hnI'.2
  · intro m _
    rfl
lemma Qbl (M p k H : ℕ) (a : ℕ → ℂ) (c : ℂ) (β : ℝ) :
    (∑ m ∈ range M, a m * Qag M p k H c β m) =
      ∑ m ∈ Qaf M p k H, a m * (c * Qaa β m) := by
  let W := Qaf M p k H
  have hsub : W ⊆ range M := by
    intro m hm
    exact mem_range.mpr ((mem_Ico.mp hm).2.trans_le (min_le_left _ _))
  have hf : (range M).filter (fun m => m ∈ W) = W := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right, fun hm => ⟨hsub hm, hm⟩⟩
  change (∑ m ∈ range M, a m * Qag M p k H c β m) =
    ∑ m ∈ W, a m * (c * Qaa β m)
  rw [← hf, sum_filter]
  apply sum_congr rfl
  intro m _
  change a m * (if m ∈ W then c * Qaa β m else 0) =
    if m ∈ W then a m * (c * Qaa β m) else 0
  split_ifs <;> simp
lemma Qb0 (M A k H : ℕ)
    (hM : (k + H) / A < M) :
    Qaf M A k H = Ico (k / A + 1) ((k + H) / A + 1) := by
  unfold Qaf
  rw [min_eq_right (by omega : (k + H) / A + 1 ≤ M)]
lemma QdK (P : Finset ℕ) (M N H d k : ℕ)
    (hM : ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ p ∈ P, (k + H) / (d * p) < N)
    (a c : ℕ → ℂ) (α : ℝ) :
    Qak P M H d a c α k =
      Qak P N H d a c α k := by
  unfold Qak
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := range N) (t := P)]
  apply sum_congr rfl
  intro p hp
  rw [Qbl, Qbl,
    Qb0 M (d * p) k H (hM p hp),
    Qb0 N (d * p) k H (hN p hp)]
lemma QeE (P : Finset ℕ) (M H k : ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hM : ∀ p ∈ P, (k + H) / p < M)
    (A B : ℕ → ℂ) (α : ℝ) :
    Qac (QaI P A B) H α k =
      Qak P M H 1
        (fun m => B m / ((Qae P m + 1 : ℕ) : ℂ)) A α k := by
  rw [QaL]
  unfold QaI Qak
  simp only [sum_mul, mul_sum, one_mul]
  rw [sum_comm, sum_comm (s := range M) (t := P)]
  apply sum_congr rfl
  intro p hp
  have he : (∑ n ∈ Icc (k + 1) (k + H),
      (if p ∣ n then A p * B (n / p) /
        ((Qae P (n / p) + 1 : ℕ) : ℂ) else 0) * Qaa α n) =
      ∑ m ∈ Qaf M p k H,
        (A p * B m / ((Qae P m + 1 : ℕ) : ℂ)) *
          Qaa α (p * m) := by
    simp only [ite_mul, zero_mul]
    rw [QdZ p M k H (hP p hp) (hM p hp)]
    simp only [Nat.mul_div_cancel_left _ (hP p hp)]
  rw [he, Qbl]
  apply sum_congr rfl
  intro m _
  have hphase : Qaa α (p * m) = Qaa (α * p) m := by
    unfold Qaa
    congr 1
    push_cast
    ring
  rw [hphase]
  ring
lemma QeF (P : Finset ℕ) (M H k : ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hM : ∀ p ∈ P, (k + H) / p < M)
    (A B : ℕ → ℂ) (α : ℝ) :
    Qac (QaI P A B) H α k =
      Qak P M H 1 (QaN P B) A α k := by
  rw [QeE P M H k hP hM]
  exact (QdS P M H 1
    (fun m => B m / ((Qae P m + 1 : ℕ) : ℂ)) A α k).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qbh {p j : ℕ} (hp : 0 < p) (hj : Nat.log 2 p = j) :
    2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j := by
  have hl := Nat.pow_log_le_self 2 hp.ne'
  have hu := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  rw [hj] at hl hu
  rw [pow_succ] at hu
  exact ⟨hl, by omega⟩
lemma QbT {p : ℕ} (hp : 2 ≤ p) : 1 ≤ Nat.log 2 p := by
  apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
  simpa using hp
lemma Qd2 (J : Finset ℕ) (N : ℕ)
    (hJ : J ⊆ Icc 1 N) :
    (∑ j ∈ J, 1 / Real.log ((2 : ℝ) ^ j)) ≤
      (1 + Real.log (N : ℝ)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfull : (∑ j ∈ Icc 1 N, 1 / Real.log ((2 : ℝ) ^ j)) =
      (harmonic N : ℝ) / Real.log 2 := by
    simp only [Real.log_pow]
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast, sum_div]
    apply sum_congr rfl
    intro j _
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  calc
    _ ≤ ∑ j ∈ Icc 1 N, 1 / Real.log ((2 : ℝ) ^ j) := by
      apply sum_le_sum_of_subset_of_nonneg hJ
      intro j hj _
      rw [Real.log_pow]
      positivity
    _ = (harmonic N : ℝ) / Real.log 2 := hfull
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log N) hlog2.le
lemma Qe5 (J : Finset ℕ) (N : ℕ)
    (hJ : J ⊆ Icc 1 N) (K : ℝ) (hK : 0 ≤ K) (S : ℕ → ℝ)
    (hS : ∀ j ∈ J, S j ≤ K / Real.log ((2 : ℝ) ^ j)) :
    (∑ j ∈ J, S j) ≤ K * (1 + Real.log (N : ℝ)) / Real.log 2 := by
  calc
    _ ≤ ∑ j ∈ J, K / Real.log ((2 : ℝ) ^ j) := sum_le_sum hS
    _ = K * ∑ j ∈ J, 1 / Real.log ((2 : ℝ) ^ j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ K * ((1 + Real.log (N : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left (Qd2 J N hJ) hK
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qax (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => Nat.log 2 p = j)
lemma QbU (P : Finset ℕ) (j p : ℕ)
    (hp : p ∈ Qax P j) (hp0 : 0 < p) :
    2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j :=
  Qbh hp0 (mem_filter.mp hp).2
lemma QdN (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (M H d k : ℕ)
    (a c : ℕ → ℂ) (α : ℝ) :
    Qak P M H d a c α k =
      ∑ j ∈ J, Qak (Qax P j) M H d a c α k := by
  unfold Qak
  have hp (m : ℕ) : (∑ j ∈ J, ∑ p ∈ Qax P j,
      Qag M (d * p) k H (c p) (α * p) m) =
      ∑ p ∈ P, Qag M (d * p) k H (c p) (α * p) m :=
    sum_fiberwise_of_maps_to hJ _
  rw [sum_comm (s := J) (t := range M)]
  apply sum_congr rfl
  intro m _
  rw [← mul_sum, hp]
lemma QdM (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (M H d k : ℕ) (N : ℕ → ℕ)
    (hM : ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ j ∈ J, ∀ p ∈ Qax P j, (k + H) / (d * p) < N j)
    (a c : ℕ → ℂ) (α : ℝ) :
    Qak P M H d a c α k =
      ∑ j ∈ J, Qak (Qax P j) (N j) H d a c α k := by
  rw [QdN J P hJ]
  apply sum_congr rfl
  intro j hj
  exact QdK (Qax P j) M (N j) H d k
    (fun p hp => hM p (mem_filter.mp hp).1) (hN j hj) a c α
lemma QdO (J P : Finset ℕ)
    (hJ : ∀ p ∈ P, Nat.log 2 p ∈ J) (X M H d : ℕ) (N : ℕ → ℕ)
    (hM : ∀ k ∈ range X, ∀ p ∈ P, (k + H) / (d * p) < M)
    (hN : ∀ j ∈ J, ∀ k ∈ range X, ∀ p ∈ Qax P j,
      (k + H) / (d * p) < N j)
    (a c : ℕ → ℂ) (α : ℝ) :
    (∑ k ∈ range X, ‖Qak P M H d a c α k‖) ≤
      ∑ j ∈ J, ∑ k ∈ range X,
        ‖Qak (Qax P j) (N j) H d a c α k‖ := by
  calc
    _ ≤ ∑ k ∈ range X, ∑ j ∈ J,
        ‖Qak (Qax P j) (N j) H d a c α k‖ := by
      apply sum_le_sum
      intro k hk
      rw [QdM J P hJ M H d k N
        (hM k hk) (fun j hj => hN j hj k hk)]
      exact norm_sum_le _ _
    _ = _ := sum_comm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeS (P : Finset ℕ) (R N : ℕ) (hR : 0 < R)
    (hP : ∀ p ∈ P, R ≤ p ∧ p ≤ N) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 2 / (R : ℝ) := by
  have hsub : P ⊆ Ioo (R - 1) (N + 1) := by
    intro p hp
    have hh := hP p hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ p ∈ Ioo (R - 1) (N + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((R - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le (R - 1) (N + 1)
    _ = _ := by rw [Nat.cast_sub (by omega : 1 ≤ R)]; push_cast; ring
lemma Qep (X H n : ℕ) :
    ((range X).filter (fun k => k < n ∧ n ≤ k + H)).card ≤ H := by
  have hs : (range X).filter (fun k => k < n ∧ n ≤ k + H) ⊆ Ico (n - H) n := by
    intro k hk
    have h := (mem_filter.mp hk).2
    exact mem_Ico.mpr ⟨by omega, h.1⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Ico]
  omega
lemma Qe8 (X H : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ k ∈ range X, ∑ n ∈ Icc (k + 1) (k + H), w n) ≤
      (H : ℝ) * ∑ n ∈ Icc 1 (X + H), w n := by
  have he (k : ℕ) (hk : k ∈ range X) :
      (∑ n ∈ Icc (k + 1) (k + H), w n) =
        ∑ n ∈ Icc 1 (X + H), if k < n ∧ n ≤ k + H then w n else 0 := by
    have hf : (Icc 1 (X + H)).filter (fun n => k < n ∧ n ≤ k + H) =
        Icc (k + 1) (k + H) := by
      ext n
      have hkX := mem_range.mp hk
      simp only [mem_filter, mem_Icc]
      omega
    rw [← sum_filter, hf]
  calc
    _ = ∑ k ∈ range X, ∑ n ∈ Icc 1 (X + H),
        if k < n ∧ n ≤ k + H then w n else 0 := sum_congr rfl he
    _ = ∑ n ∈ Icc 1 (X + H), ∑ k ∈ range X,
        if k < n ∧ n ≤ k + H then w n else 0 := sum_comm
    _ = ∑ n ∈ Icc 1 (X + H),
        (((range X).filter (fun k => k < n ∧ n ≤ k + H)).card : ℝ) * w n := by
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Icc 1 (X + H), (H : ℝ) * w n := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (Qep X H n)) (hw n)
    _ = _ := (mul_sum _ _ _).symm
lemma QeB (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, Qau P n) ≤
      (N : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  unfold Qau
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [Qb6 (pow_pos (hP p hp).pos 2)]
  convert! (Nat.cast_div_le (m := N) (n := p ^ 2) :
    ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 : ℕ)) using 1
  push_cast
  ring
lemma QeP (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (E : ℕ → ℂ) (X H : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hE : ∀ n, 0 < n → n ≤ X + H → ‖E n‖ ≤ A * Qau P n)
    (α : ℝ) :
    (∑ k ∈ range X, ‖Qac E H α k‖) ≤
      A * (H : ℝ) * (X + H) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
  have hpoint (k : ℕ) (hk : k ∈ range X) :
      ‖Qac E H α k‖ ≤ A * ∑ n ∈ Icc (k + 1) (k + H),
        Qau P n := by
    rw [QaL]
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [norm_mul, QaP, mul_one]
    have hnI := mem_Icc.mp hn
    have hkX := mem_range.mp hk
    exact hE n (by omega) (by omega)
  calc
    _ ≤ ∑ k ∈ range X, A * ∑ n ∈ Icc (k + 1) (k + H), Qau P n :=
      sum_le_sum hpoint
    _ = A * ∑ k ∈ range X, ∑ n ∈ Icc (k + 1) (k + H), Qau P n :=
      (mul_sum _ _ _).symm
    _ ≤ A * ((H : ℝ) * ∑ n ∈ Icc 1 (X + H), Qau P n) :=
      mul_le_mul_of_nonneg_left (Qe8 X H _ (Qb3 P)) hA
    _ ≤ A * ((H : ℝ) * ((X + H : ℕ) * ∑ p ∈ P, 1 / (p : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact mul_le_mul_of_nonneg_left (QeB P hP (X + H)) (Nat.cast_nonneg H)
    _ = _ := by push_cast; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeW {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    (X H M : ℕ) (hM : ∀ p ∈ P j, ∀ k ∈ range X, (k + H) / p < M) (α : ℝ) :
    Qal (Qah J P F) X H α ≤
      (∑ k ∈ range X, ‖Qak (P j) M H 1
        (QaN (P j) (Qah (J.erase j) P F)) F α k‖) +
        3 * (H : ℝ) * (X + H) * ∑ p ∈ P j, 1 / (p : ℝ) ^ 2 := by
  let C := Qah J P F
  let B := Qah (J.erase j) P F
  let A := QaI (P j) F B
  let E := fun n => C n - A n
  have herr : (∑ k ∈ range X, ‖Qac E H α k‖) ≤
      3 * (H : ℝ) * (X + H) * ∑ p ∈ P j, 1 / (p : ℝ) ^ 2 := by
    apply QeP (P j) (hP j hj) E X H 3 (by norm_num)
    intro n hn _
    exact Qe0 J P hP hdis hj F hF hFb hn
  have hlin (k : ℕ) : Qac C H α k =
      Qac A H α k + Qac E H α k := by
    simp only [QaL]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [Qa9]
  calc
    _ ≤ ∑ k ∈ range X, (‖Qac A H α k‖ +
        ‖Qac E H α k‖) := by
      apply sum_le_sum
      intro k _
      rw [show Qah J P F = C from rfl, hlin]
      exact norm_add_le _ _
    _ = (∑ k ∈ range X, ‖Qak (P j) M H 1
          (QaN (P j) B) F α k‖) +
        ∑ k ∈ range X, ‖Qac E H α k‖ := by
      rw [sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro k hk
      exact congrArg norm (QeF (P j) M H k
        (fun p hp => (hP j hj p hp).pos) (fun p hp => hM p hp k hk) F B α)
    _ ≤ _ := add_le_add le_rfl herr
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qeh (H : ℕ) (hH : 1 ≤ H) :
    (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hH0 : H ≠ 0 := by omega
  have hp : (2 : ℝ) ^ Nat.log 2 H ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 hH0
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 H) hp
  rw [Real.log_pow] at hl
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hm := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Nat.log 2 H) :
    (0 : ℝ) ≤ Nat.log 2 H)
  nlinarith
lemma Qd1 (H : ℕ) (hH : 2 ≤ H)
    (hlogH : 1 ≤ Real.log (H : ℝ)) (hloglogH : 1 ≤ Real.log (Real.log (H : ℝ))) :
    1 + Real.log (Nat.log 2 H : ℝ) ≤ 3 * Real.log (Real.log (H : ℝ)) := by
  have hindex : 0 < Nat.log 2 H := lt_of_lt_of_le (by norm_num)
    (QbT hH)
  have hindex0 : (0 : ℝ) < Nat.log 2 H := by exact_mod_cast hindex
  have hlog0 : 0 < Real.log (H : ℝ) := by linarith
  have hh := Real.log_le_log hindex0 (Qeh H (by omega))
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlog0.ne'] at hh
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qdu {P Q : ℝ} {J : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P) :
    Set.PairwiseDisjoint (Icc 1 J : Set ℕ)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) := by
  intro i hi j hj hij
  have hdis := Qfm P Q J hP hPQ hLP
  exact hdis (x := ⟨i,hi⟩) (y := ⟨j,hj⟩) (by trivial) (by trivial)
    (fun h => hij (congrArg Subtype.val h))
lemma Qdv {P Q W : ℝ} {H R₀ p : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hPW : 2*W ≤ P) (hPR : (2*R₀:ℕ) ≤ P)
    (hQH : Q ≤ (H:ℝ)/W)
    (hp : p ∈ mrtPrimeBand (mrtBandLower P Q 1) (mrtBandUpper Q 1)) :
    p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (H:ℝ)/W := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hp' : p ∈ mrtPrimeBand P Q := by
    simpa only [Qfc P Q hP0,Qb2 Q hQ0] using hp
  have hb := Qa6 hP0.le hQ0.le hp'
  refine ⟨?_,?_,hPW.trans hb.1.le,hb.2.trans hQH⟩
  · intro he
    norm_num [he] at hb
    linarith [hb.1]
  · exact_mod_cast hPR.trans hb.1.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb8 (F : ℕ → ℂ) (a b v : ℕ) (α : ℝ) :
    Qac F (a+b) α v =
      Qac F a α v + Qac F b α (v+a:ℕ) := by
  simp only [QaL, sum_Icc_shift]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [Nat.add_assoc]
lemma QfW (F : ℕ → ℂ) (h K v : ℕ) (α : ℝ) :
    Qac F (K*h) α v =
      ∑ j ∈ range K, Qac F h α (v+j*h:ℕ) := by
  induction K with
  | zero =>
    simp only [zero_mul, QaL, sum_Icc_shift, sum_range_zero]
  | succ K ih =>
    rw [show (K+1)*h = K*h+h by ring, Qb8, ih, sum_range_succ]
lemma QfV (F : ℕ → ℂ) (hF : OneBounded F)
    (H h v : ℕ) (hh : 0 < h) (α : ℝ) :
    ‖Qac F H α v‖ ≤
      (∑ j ∈ range (H/h), ‖Qac F h α (v+j*h:ℕ)‖)+(h:ℝ) := by
  have he : H = (H/h)*h+H%h := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod H h).symm
  have hs := Qb8 F ((H/h)*h) (H%h) v α
  rw [← he] at hs
  have hsum : ‖∑ j ∈ range (H/h), Qac F h α (v+j*h:ℕ)‖ ≤
      ∑ j ∈ range (H/h), ‖Qac F h α (v+j*h:ℕ)‖ :=
    norm_sum_le _ _
  have hrest₀ : ‖Qac F (H%h) α (v+(H/h)*h:ℕ)‖ ≤ (H%h:ℕ) :=
    QbZ F hF (H%h) (v+(H/h)*h) α
  have hrest : ‖Qac F (H%h) α (v+(H/h)*h:ℕ)‖ ≤ (h:ℝ) :=
    hrest₀.trans (by exact_mod_cast (Nat.mod_lt H hh).le)
  rw [hs, QfW]
  exact (norm_add_le _ _).trans (add_le_add hsum hrest)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def mrtWorkingCap (W : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt W / 2)⌋₊
noncomputable def QaA (H : ℕ) (W : ℝ) : ℕ :=
  if (H : ℝ) ≤ Real.exp (Real.sqrt W) then H else mrtWorkingCap W
lemma Qbo (W : ℝ) :
    (mrtWorkingCap W : ℝ) ≤ Real.exp (Real.sqrt W / 2) :=
  Nat.floor_le (Real.exp_pos _).le
theorem Qf5 (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, W ^ a ≤ (mrtWorkingCap W : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
    (eventually_ge_atTop (8 * ((a : ℝ) + 1)))
  filter_upwards [hsmall, hlarge, eventually_ge_atTop (1 : ℝ)] with W hs ht hW
  have hW0 : 0 < W := by linarith
  have hlog : 0 ≤ Real.log W := Real.log_nonneg hW
  have ht0 : 0 ≤ W ^ (1 / 4 : ℝ) := Real.rpow_nonneg hW0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_nonneg ht0, one_mul] at hs
  have ht2 : (W ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW0.le, Real.sqrt_eq_rpow]
    norm_num
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have ham := mul_le_mul_of_nonneg_left hs ha
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmul := mul_nonneg ht0 (sub_nonneg.mpr ht)
  have he : Real.log 2 + (a : ℝ) * Real.log W ≤ Real.sqrt W / 2 := by
    nlinarith
  have hpow : 2 * W ^ a ≤ Real.exp (Real.sqrt W / 2) := by
    calc
      _ = Real.exp (Real.log 2 + (a : ℝ) * Real.log W) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_nat_mul, Real.exp_log hW0]
      _ ≤ _ := Real.exp_le_exp.mpr he
  have hp : 1 ≤ W ^ a := one_le_pow₀ hW
  have hf := Nat.lt_floor_add_one (Real.exp (Real.sqrt W / 2))
  change Real.exp (Real.sqrt W / 2) < (mrtWorkingCap W : ℝ) + 1 at hf
  linarith
lemma Qf9 {H : ℕ} {W : ℝ} :
    QaA H W ≤ H := by
  unfold QaA
  split_ifs with h
  · exact le_rfl
  · have hh : (mrtWorkingCap W : ℝ) ≤ H :=
      (Qbo W).trans
        ((Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W])).trans (le_of_not_ge h))
    exact_mod_cast hh
lemma mrt_working_length_exp_upper (H : ℕ) (W : ℝ) :
    (QaA H W : ℝ) ≤ Real.exp (Real.sqrt W) := by
  unfold QaA
  split_ifs with h
  · exact h
  · exact (Qbo W).trans
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W]))
lemma Qf8 {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1 : ℝ) < QaA H W) :
    Real.log (Real.log (QaA H W : ℝ)) ≤ (1 / 2 : ℝ) * Real.log W := by
  have hpos : (0 : ℝ) < QaA H W := by linarith
  have hlpos := Real.log_pos hH
  have hlog := Real.log_le_log hpos (mrt_working_length_exp_upper H W)
  rw [Real.log_exp] at hlog
  have hh := Real.log_le_log hlpos hlog
  rw [Real.log_sqrt hW.le] at hh
  linarith
theorem Qf4 :
    ∀ᶠ W : ℝ in atTop, Real.sqrt W / 4 ≤ Real.log (mrtWorkingCap W : ℝ) := by
  have hs := Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (max (4 * Real.log 2) (2 * Real.log 2)))
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with W hs hW
  have hroot : 4 * Real.log 2 ≤ Real.sqrt W := (le_max_left _ _).trans hs
  have hroot' : 2 * Real.log 2 ≤ Real.sqrt W := (le_max_right _ _).trans hs
  have hexp : (2 : ℝ) ≤ Real.exp (Real.sqrt W / 2) := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfloor := Nat.lt_floor_add_one (Real.exp (Real.sqrt W / 2))
  change Real.exp (Real.sqrt W / 2) < (mrtWorkingCap W : ℝ) + 1 at hfloor
  have hlo : Real.exp (Real.sqrt W / 2) / 2 ≤ (mrtWorkingCap W : ℝ) := by linarith
  have hh := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hlo
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hh
  linarith
theorem Qga (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℝ, 0 < H → 1 ≤ Real.log H →
      W ≤ (Real.log H) ^ (5 : ℕ) → W ^ a ≤ H := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop (a : ℝ))
  filter_upwards [hs, ht, eventually_ge_atTop (1 : ℝ)] with W hs ht hW
  have hW0 : 0 < W := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hW), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hW0.le _), one_mul] at hs
  intro H hH0 hlog hWH
  have hp : W ^ (1 / 5 : ℝ) ≤ Real.log H := by
    calc
      _ ≤ ((Real.log H) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow hW0.le hWH (by norm_num)
      _ = Real.log H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log H)]
        norm_num
  have ha : (a : ℝ) * Real.log W ≤ W ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ W ^ (1 / 10 : ℝ) * W ^ (1 / 10 : ℝ) :=
        mul_le_mul ht hs (Real.log_nonneg hW) (Real.rpow_nonneg hW0.le _)
      _ = _ := by rw [← Real.rpow_add hW0]; norm_num
  calc
    W ^ a = Real.exp ((a : ℝ) * Real.log W) := by
      rw [Real.exp_nat_mul, Real.exp_log hW0]
    _ ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr (ha.trans hp)
    _ = H := Real.exp_log hH0
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def Qab (H : ℕ) (W : ℝ) : ℕ :=
  QaA H (W^(2/5:ℝ))
lemma Qa5 {W : ℝ} (hW : 0 ≤ W) :
    Real.sqrt (W^(2/5:ℝ))=W^(1/5:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hW]
  norm_num
lemma Qbg (H : ℕ) (W : ℝ) :
    Qab H W ≤ H := Qf9
lemma QbP {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1:ℝ) < Qab H W) :
    Real.log (Real.log (Qab H W:ℝ)) ≤ (1/5:ℝ)*Real.log W := by
  have hh := Qf8 (Real.rpow_pos_of_pos hW (2/5)) hH
  rw [Real.log_rpow hW] at hh
  dsimp only [Qab]
  linarith
lemma Qbf (H : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (Qab H W:ℝ) ≤ Real.exp (W^(1/5:ℝ)) := by
  simpa only [Qab,Qa5 hW] using
    mrt_working_length_exp_upper H (W^(2/5:ℝ))
theorem QaS (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) →
      W ≤ Real.log (H:ℝ)^5 → W^a ≤ (Qab H W:ℝ) := by
  have ht : Tendsto (fun W:ℝ => W^(2/5:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually (Qf5 (5*a)),
    Qga a,eventually_ge_atTop (1:ℝ)] with W hcap horiginal hW
  intro H hH hlog hWH
  have hW0 : 0 < W := by linarith
  have hc : W^a ≤ (mrtWorkingCap (W^(2/5:ℝ)):ℝ) := by
    apply le_trans _ hcap
    rw [← Real.rpow_mul_natCast hW0.le (2/5:ℝ) (5*a)]
    rw [show (2/5:ℝ)*(5*a:ℕ)=(2:ℝ)*a by push_cast; ring]
    rw [Real.rpow_mul_natCast hW0.le,Real.rpow_two]
    exact pow_le_pow_left₀ hW0.le (by nlinarith) a
  unfold Qab QaA
  split_ifs
  · exact horiginal H (by exact_mod_cast hH) hlog hWH
  · exact hc
theorem QdC :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ,
      Qab H W=H ∨
        (Qab H W:ℝ)/H ≤ W^(-1/4:ℝ) := by
  have ht := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/5 by norm_num)).bound
    (show (0:ℝ)<2 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with W ht hW
  simp only [Real.norm_eq_abs] at ht
  rw [abs_of_nonneg (Real.rpow_nonneg hW.le _)] at ht
  have hlog : Real.log W ≤ 2*W^(1/5:ℝ) := (le_abs_self _).trans ht
  intro H
  unfold Qab QaA
  rw [Qa5 hW.le]
  split_ifs with h
  · exact Or.inl rfl
  · right
    have hH : Real.exp (W^(1/5:ℝ)) ≤ (H:ℝ) := le_of_not_ge h
    have hH0 : (0:ℝ) < H := (Real.exp_pos _).trans_le hH
    calc
      _ ≤ Real.exp (W^(1/5:ℝ)/2)/(H:ℝ) := by
        apply div_le_div_of_nonneg_right _ hH0.le
        simpa only [Qa5 hW.le] using Qbo (W^(2/5:ℝ))
      _ ≤ Real.exp (W^(1/5:ℝ)/2)/Real.exp (W^(1/5:ℝ)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hH
      _ = Real.exp (-W^(1/5:ℝ)/2) := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hW (-1/4:ℝ)]
        apply Real.exp_le_exp.mpr
        nlinarith
theorem QdA :
    ∀ᶠ W : ℝ in atTop, W^(1/5:ℝ)/4 ≤
      Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ) := by
  have ht : Tendsto (fun W:ℝ => W^(2/5:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually Qf4,eventually_ge_atTop (0:ℝ)] with W hcap hW
  simpa only [Qa5 hW] using hcap
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qf7 :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ H : ℕ, Qab H W+2 ≤ ⌈Real.sqrt (X:ℝ)⌉₊ := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<624/625 by norm_num)).eventually
    (eventually_ge_atTop (4:ℝ))
  filter_upwards [hlog.eventually hp,hlog.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop (2:ℕ)] with X hp hL hX
  change 4 ≤ (Real.log (X:ℝ))^(624/625:ℝ) at hp
  intro W hW hWX H
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hpow : (Real.log (X:ℝ))^(1/625:ℝ) ≤ Real.log (X:ℝ)/4 := by
    have he : (Real.log (X:ℝ))^(1/625:ℝ)*
        (Real.log (X:ℝ))^(624/625:ℝ)=Real.log (X:ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg hL0.le (1/625))
    rw [he] at hh
    linarith
  have hroot : W^(1/5:ℝ) ≤ Real.log (X:ℝ)/4 := by
    calc
      _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^(1/5:ℝ) :=
        Real.rpow_le_rpow (by linarith) hWX (by norm_num)
      _ = (Real.log (X:ℝ))^(1/625:ℝ) := by
        rw [← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := hpow
  have hsize : (Qab H W:ℝ) ≤ Real.exp (Real.log (X:ℝ)/4) :=
    (Qbf H (by linarith)).trans (Real.exp_le_exp.mpr hroot)
  have he : (Real.exp (Real.log (X:ℝ)/4))^2=Real.sqrt (X:ℝ) := by
    rw [pow_two,← Real.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hX0]
    congr 1
    ring
  have htwo : 2 ≤ Real.exp (Real.log (X:ℝ)/4) := by
    linarith [Real.add_one_le_exp (Real.log (X:ℝ)/4)]
  have hsum : (Qab H W:ℝ)+2 ≤ Real.sqrt (X:ℝ) := by
    nlinarith
  have hh := hsum.trans (Nat.le_ceil (Real.sqrt (X:ℝ)))
  exact_mod_cast hh
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QdD {H : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hH : 1 ≤ Real.log (H:ℝ))
    (hWH : W ≤ Real.log (H:ℝ)^5)
    (hcap : W^(1/5:ℝ)/4 ≤ Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ)) :
    W^(1/5:ℝ)/4 ≤ Real.log (Qab H W:ℝ) := by
  have hW0 : 0 < W := by linarith
  have hroot : W^(1/5:ℝ) ≤ Real.log (H:ℝ) := by
    calc
      _ ≤ (Real.log (H:ℝ)^5)^(1/5:ℝ) := Real.rpow_le_rpow hW0.le hWH (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ Real.log (H:ℝ))]
        norm_num
  unfold Qab QaA
  split_ifs
  · nlinarith [Real.rpow_nonneg hW0.le (1/5:ℝ)]
  · exact hcap
lemma QdG {H : ℕ} {W : ℝ} (hW : 2 ≤ W)
    (hpower : W^6 ≤ (Qab H W:ℝ)) :
    2 ≤ (Qab H W:ℝ)/W^3 ∧
    Real.log (Qab H W:ℝ)/2 ≤
      Real.log ((Qab H W:ℝ)/W^3) := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hthird : 2 ≤ W^3 := hW.trans (le_self_pow₀ hW1 (by decide))
  have hdiv : W^3 ≤ (Qab H W:ℝ)/W^3 := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    simpa only [← pow_add] using hpower
  have hpos : (0:ℝ) < Qab H W := (pow_pos hW0 6).trans_le hpower
  have hl := Real.log_le_log (pow_pos hW0 6) hpower
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  refine ⟨hthird.trans hdiv,?_⟩
  rw [Real.log_div hpos.ne' (pow_ne_zero 3 hW0.ne'),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith
lemma Qdy (A : ℕ) {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : 1 ≤ Real.log (H:ℝ))
    (hWH : W ≤ Real.log (H:ℝ)^5)
    (hpower : W^6 ≤ (Qab H W:ℝ))
    (hcap : W^(1/5:ℝ)/4 ≤ Real.log (mrtWorkingCap (W^(2/5:ℝ)):ℝ)) :
    Real.log (W^A)/Real.log ((Qab H W:ℝ)/W^3) ≤
      8*(A:ℝ)*Qaj W := by
  have hW0 : 0 < W := by linarith
  have hl := QdD (by linarith : 1 ≤ W) hH hWH hcap
  have hQ := (QdG hW hpower).2
  have hlow : W^(1/5:ℝ)/8 ≤ Real.log ((Qab H W:ℝ)/W^3) := by linarith
  have hlog : 0 ≤ Real.log W := Real.log_nonneg (by linarith)
  rw [Real.log_pow]
  calc
    _ ≤ ((A:ℝ)*Real.log W)/(W^(1/5:ℝ)/8) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = 8*(A:ℝ)*(Real.log W*W^(-1/5:ℝ)) := by
      rw [show (-1/5:ℝ)=-(1/5:ℝ) by ring,Real.rpow_neg hW0.le]
      ring
    _ ≤ _ := by
      unfold Qaj
      gcongr
      linarith
lemma Qdw {W h : ℝ} (hW : 1 ≤ W)
    (hh : 1 ≤ Real.log h) (hupper : Real.log h ≤ W^(1/5:ℝ)) :
    Real.log (Real.log h)*(Real.log h/W)^(1/4:ℝ) ≤ Qaj W := by
  have hW0 : 0 < W := by linarith
  have hlog0 : 0 < Real.log h := by linarith
  have hlog := Real.log_le_log hlog0 hupper
  rw [Real.log_rpow hW0] at hlog
  have hp : (Real.log h/W)^(1/4:ℝ) ≤ W^(-1/5:ℝ) := by
    calc
      _ ≤ (W^(1/5:ℝ)/W)^(1/4:ℝ) := Real.rpow_le_rpow
        (div_nonneg hlog0.le hW0.le) (div_le_div_of_nonneg_right hupper hW0.le) (by norm_num)
      _ = _ := by
        rw [div_eq_mul_inv,← Real.rpow_neg_one W,← Real.rpow_add hW0,← Real.rpow_mul hW0.le]
        norm_num
  unfold Qaj
  apply mul_le_mul _ hp (Real.rpow_nonneg (div_nonneg hlog0.le hW0.le) _) (by linarith [Real.log_nonneg hW])
  nlinarith [Real.log_nonneg hW]
lemma Qdx (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 10 ≤ Real.log W) (hW0 : 0 < W)
    (hQ : 1 < Q) (hQH : Q ≤ Qab H W) :
    8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 100 : ℝ) * Real.log (W ^ A) := by
  have hh : (1 : ℝ) < Qab H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (QbP hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (show 0 ≤ Real.log W by linarith)
  rw [Real.log_pow]
  nlinarith
lemma Qdz (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 1 ≤ W) (hQ : 1 < Q)
    (hQH : Q ≤ Qab H W) :
    W ^ (100 : ℕ) ≤ QaO (W ^ A) Q (1 / 100) := by
  have hW0 : 0 < W := by linarith
  have hh : (1 : ℝ) < Qab H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (QbP hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (Real.log_nonneg hW)
  rw [show W ^ (100 : ℕ) = Real.exp ((100 : ℝ) * Real.log W) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hW0]
    congr 1
    ring, QaO, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_nonneg hW]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma QfL :
    ∀ᶠ L : ℝ in atTop, (400*Real.log L+1)^3 ≤ Real.sqrt L/2 := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).bound
    (show (0:ℝ)<1/1600 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).eventually
    (eventually_ge_atTop (4:ℝ))
  filter_upwards [hb,hp,eventually_ge_atTop (1:ℝ)] with L hb hp hL
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hb
  have hh : 400*Real.log L+1 ≤ L^(1/6:ℝ)/2 := by linarith
  calc
    _ ≤ (L^(1/6:ℝ)/2)^3 := pow_le_pow_left₀ (by positivity) hh 3
    _ = Real.sqrt L/8 := by
      rw [div_pow,← Real.rpow_natCast,← Real.rpow_mul hL0.le,Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg L]
lemma QfK :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      400*Real.log L+1 ≤ Real.log P ∨
        Real.log (mrtBandUpper Q 2) ≤ Real.sqrt L/2 := by
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<249/500 by norm_num)).eventually
    (eventually_ge_atTop (2048:ℝ))
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hp hL hlogL
  have hL0 : 0 < L := by linarith
  intro P Q hQ hbudget
  by_cases hfirst : 400*Real.log L+1 ≤ Real.log P
  · exact Or.inl hfirst
  right
  have hnot : Real.log P < 400*Real.log L+1 := lt_of_not_ge hfirst
  have hsmall : Real.log (Real.log Q) ≤ Real.log L/1000 := by linarith
  have hQ0 : 0 < Real.log Q := by linarith
  have hq : Real.log Q ≤ L^(1/1000:ℝ) := by
    calc
      _ = Real.exp (Real.log (Real.log Q)) := (Real.exp_log hQ0).symm
      _ ≤ Real.exp (Real.log L/1000) := Real.exp_le_exp.mpr hsmall
      _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring
  have hu : Real.log (mrtBandUpper Q 2) ≤ 1024*L^(1/500:ℝ) := by
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log Q) hq 2
    have he : (L^(1/1000:ℝ))^2=L^(1/500:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
      norm_num
    rw [he] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1024)
    have heq : Real.log (mrtBandUpper Q 2)=1024*(Real.log Q)^2 := by
      norm_num [mrtBandUpper]
    rw [heq]
    exact hm
  apply hu.trans
  calc
    1024*L^(1/500:ℝ) ≤ (L^(249/500:ℝ)/2)*L^(1/500:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL0.le _)
    _ = Real.sqrt L/2 := by
      rw [div_mul_eq_mul_div,← Real.rpow_add hL0,Real.sqrt_eq_rpow]
      norm_num
lemma QfN {X n : ℕ} (hX : 2 ≤ X)
    (hn : ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n) :
    Real.log (X:ℝ)/2 ≤ Real.log (n:ℝ) ∧
      Real.sqrt (Real.log (X:ℝ))/2 ≤ Real.sqrt (Real.log (n:ℝ)) := by
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hnr : Real.sqrt (X:ℝ) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : 0 < (n:ℝ) := (Real.sqrt_pos.2 hX0).trans_le hnr
  have hsq : (X:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith [Real.sq_sqrt hX0.le,Real.sqrt_nonneg (X:ℝ)]
  have hl := Real.log_le_log hX0 hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hLX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤ X by omega))
  have hln : 0 ≤ Real.log (n:ℝ) := by linarith
  refine ⟨by linarith,?_⟩
  nlinarith [Real.sq_sqrt hLX,Real.sq_sqrt hln,
    Real.sqrt_nonneg (Real.log (X:ℝ)),Real.sqrt_nonneg (Real.log (n:ℝ))]
theorem QfM :
    ∀ᶠ X : ℕ in atTop, ∀ P Q : ℝ,
      1 ≤ Real.log P → 1 ≤ Real.log Q →
      Real.log Q ≤ Real.sqrt (Real.log X)/2 →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      ∃ J : ℕ, 1 ≤ J ∧
        200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) ∧
        Real.sqrt (Real.log X)/2 < Real.log (mrtBandUpper Q (J+1)) ∧
        (∀ i ∈ Icc 1 J, Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log X)/2) ∧
        ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 4*X →
          200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log n)) := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually QfL,
    hlog.eventually QfK,
    hlog.eventually (eventually_ge_atTop (2:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (4:ℕ)] with X htarget halt hL hLL hX
  change 1 ≤ Real.log (Real.log (X:ℝ)) at hLL
  intro P Q hP hQ hQU hbudget
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hLX : 0 < Real.log (X:ℝ) := by linarith
  have hlog4 : Real.log 4 ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hdouble : Real.log (4*(X:ℝ)) ≤ 2*Real.log (X:ℝ) := by
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hX0.ne']
    linarith
  have hll4 : Real.log (Real.log (4*(X:ℝ))) ≤ 2*Real.log (Real.log (X:ℝ)) := by
    have hpositive : 0 < Real.log (4*(X:ℝ)) := by
      rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hX0.ne']
      linarith [Real.log_nonneg (show (1:ℝ)≤4 by norm_num)]
    have hh := Real.log_le_log hpositive hdouble
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hLX.ne'] at hh
    linarith
  obtain ⟨J,hJ,hlo,hnext,hup⟩ := QfB hP hQ hQU htarget
    (halt P Q hQ hbudget)
  have hlow : 200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) := by
    linarith
  refine ⟨J,hJ,hlow,hnext,hup,?_⟩
  intro n hn hnX
  obtain ⟨hln,hroot⟩ := QfN (by omega : 2≤ X) hn
  have hn0 : 0 < Real.log (n:ℝ) := by linarith
  have hnpos : 0 < (n:ℝ) :=
    (Real.sqrt_pos.2 hX0).trans_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hl4 : Real.log (n:ℝ) ≤ Real.log (4*(X:ℝ)) :=
    Real.log_le_log hnpos (by exact_mod_cast hnX)
  refine ⟨(by linarith [Real.log_le_log hn0 hl4]),?_⟩
  intro i hi
  have he := Real.exp_le_exp.mpr ((hup i hi).trans hroot)
  rwa [Real.exp_log (show 0 < mrtBandUpper Q i from Real.exp_pos _)] at he
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem Qa8 :
    ∀ᶠ W : ℝ in atTop, 2 ≤ W ∧ ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      let P := W^(500000:ℕ)
      let Q := (Qab H W:ℝ)/W^3
      2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ QaO P Q (1/100) ∧
        2 ≤ QaO P Q (1/100) := by
  filter_upwards [QaS 500003,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))]
    with W hpower hW hlog
  refine ⟨hW,?_⟩
  intro H hH hLH hWH
  let P := W^(500000:ℕ)
  let Q := (Qab H W:ℝ)/W^3
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hlarge := hpower H hH hLH hWH
  have hP : 2 ≤ P := hW.trans (le_self_pow₀ hW1 (by decide))
  have hPQ : P ≤ Q := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    change W^500000*W^3 ≤ (Qab H W:ℝ)
    simpa only [← pow_add] using hlarge
  have hLP : 2 ≤ Real.log P := by
    change 2 ≤ Real.log (W^(500000:ℕ))
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hLQ : 1 ≤ Real.log Q :=
    (show (1:ℝ)≤2 by norm_num).trans (hLP.trans
      (Real.log_le_log (by linarith : 0< P) hPQ))
  have hQ : 1 < Q := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (hP.trans hPQ)
  have hQH : Q ≤ (Qab H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  have hbudget := Qdx 500000 le_rfl hlog hW0 hQ hQH
  have hres := Qdz 500000 le_rfl hW1 hQ hQH
  exact ⟨hP,hPQ,hLP,hLQ,hbudget,hres,
    (hW.trans (le_self_pow₀ hW1 (by decide))).trans hres⟩
theorem Qgb :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 2 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) → ∀ H : ℕ,
      let Q := (Qab H W:ℝ)/W^3
      0 < Q → Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧
        2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<623/1250 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hlog.eventually hp,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    Qf7] with X hp hL hlength
  change 2 ≤ (Real.log (X:ℝ))^(623/1250:ℝ) at hp
  intro W hW hWX H
  dsimp only
  intro hQ
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hroot : W^(1/5:ℝ) ≤ Real.sqrt (Real.log X)/2 := by
    have he : (Real.log (X:ℝ))^(1/625:ℝ)*
        (Real.log (X:ℝ))^(623/1250:ℝ)=Real.sqrt (Real.log X) := by
      rw [← Real.rpow_add hL0,Real.sqrt_eq_rpow]
      norm_num
    have hm := mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg hL0.le (1/625))
    rw [he] at hm
    have hw : W^(1/5:ℝ) ≤ (Real.log (X:ℝ))^(1/625:ℝ) := by
      calc
        _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^(1/5:ℝ) :=
          Real.rpow_le_rpow hW0.le hWX (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hL0.le]; norm_num
    linarith
  have hQH : (Qab H W:ℝ)/W^3 ≤ (Qab H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  constructor
  · have hh := Real.log_le_log hQ
      (hQH.trans (Qbf H hW0.le))
    rw [Real.log_exp] at hh
    exact hh.trans hroot
  · have hW3 : (2:ℝ) ≤ W^3 := hW.trans (le_self_pow₀ hW1 (by decide))
    have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg (Qab H W))
      (by norm_num : (0:ℝ)<2) hW3
    have hc : (Qab H W:ℝ)+2 ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
      exact_mod_cast hlength W hW1 hWX H
    linarith
theorem Qgc :
    ∃ W₀ : ℝ, ∃ X₀ : ℕ, ∀ W : ℝ, W₀ ≤ W →
    ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
    ∀ X : ℕ, X₀ ≤ X → W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      let P := W^(500000:ℕ)
      let Q := (Qab H W:ℝ)/W^3
      (2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ QaO P Q (1/100) ∧ 2 ≤ QaO P Q (1/100)) ∧
      (Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧ 2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ)) ∧
      ∃ J : ℕ, 1 ≤ J ∧
        200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) ∧
        Real.sqrt (Real.log X)/2 < Real.log (mrtBandUpper Q (J+1)) ∧
        (∀ i ∈ Icc 1 J, Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log X)/2) ∧
        ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 4*X →
          200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log n)) := by
  obtain ⟨W₀,hW₀⟩ := Filter.eventually_atTop.mp Qa8
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp
    (Qgb.and QfM)
  refine ⟨W₀,X₀,?_⟩
  intro W hW H hH hLH hWH X hX hWX
  have hw := hW₀ W hW
  have hb := hw.2 H hH hLH hWH
  let P := W^(500000:ℕ)
  let Q := (Qab H W:ℝ)/W^3
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (hb.1.trans hb.2.1)
  have hx := hX₀ X hX
  have ho := hx.1 W hw.1 hWX H hQ
  refine ⟨hb,ho,?_⟩
  exact hx.2 P Q ((show (1:ℝ)≤2 by norm_num).trans hb.2.2.1)
    hb.2.2.2.1 ho.1 hb.2.2.2.2.1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qf1 {H h j : ℕ} (hj : j ∈ range (H/h)) :
    j*h ≤ H-h := by
  have hs : (j+1)*h ≤ H :=
    (Nat.mul_le_mul_right h (Nat.succ_le_of_lt (mem_range.mp hj))).trans
      (Nat.div_mul_le_self H h)
  rw [Nat.add_mul,one_mul] at hs
  omega
theorem QfU (F : ℕ → ℂ) (hF : OneBounded F)
    (X H h : ℕ) (hh : 0 < h) (hhH : h ≤ H) (α : ℝ) :
    Qal F X H α ≤
      (H/h:ℕ)*Qal F (X+H-h) h α+(X:ℝ)*h := by
  have hshift (j : ℕ) (hj : j ∈ range (H/h)) :
      (∑ v ∈ range X, ‖Qac F h α (v+j*h:ℕ)‖) ≤
        ∑ v ∈ range (X+H-h), ‖Qac F h α v‖ := by
    have hle := Qf1 hj
    have hinj : Set.InjOn (fun v : ℕ => v+j*h) (range X) := by
      intro v _ w _ hvw
      exact Nat.add_right_cancel hvw
    calc
      _ = ∑ v ∈ (range X).image (fun v => v+j*h), ‖Qac F h α v‖ := by
        rw [sum_image hinj]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (by have hw' := mem_range.mp hw; omega)
        · intro v _ _
          exact norm_nonneg _
  simp only [Qa9]
  calc
    _ ≤ ∑ v ∈ range X,
        ((∑ j ∈ range (H/h), ‖Qac F h α (v+j*h:ℕ)‖)+(h:ℝ)) :=
      sum_le_sum (fun v _ => QfV F hF H h v hh α)
    _ = (∑ j ∈ range (H/h), ∑ v ∈ range X,
        ‖Qac F h α (v+j*h:ℕ)‖)+(X:ℝ)*h := by
      rw [sum_add_distrib,sum_comm]
      simp
    _ ≤ (∑ _j ∈ range (H/h), ∑ v ∈ range (X+H-h),
        ‖Qac F h α v‖)+(X:ℝ)*h :=
      add_le_add (sum_le_sum hshift) le_rfl
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
lemma Qet (D S X H R W : ℝ)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hH : 0 < H)
    (hlogH : 1 ≤ Real.log H) (hlogR : 0 < Real.log R) (hW : 0 < W)
    (hbound : S^4 ≤ D*X^4*H^4*(1+Real.log (2*H))/(W*Real.log R^4)) :
    S ≤ (3*D+1)*X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R := by
  have hlog : 1+Real.log (2*H) ≤ 3*Real.log H := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hK : 1 ≤ 3*D+1 := by linarith
  have hKpow : 3*D ≤ (3*D+1)^4 := by
    have hh := pow_le_pow_right₀ hK (by omega : 1 ≤ 4)
    simp only [pow_one] at hh
    linarith
  have hroot : ((Real.log H/W)^(1/4:ℝ))^4=Real.log H/W := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.log H/W)]
    norm_num
  have hs : S^4 ≤ 3*D*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 := by
    calc
      _ ≤ D*X^4*H^4*(1+Real.log (2*H))/(W*Real.log R^4) := hbound
      _ ≤ D*X^4*H^4*(3*Real.log H)/(W*Real.log R^4) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
      _ = _ := by
        rw [div_pow,mul_pow,mul_pow,hroot]
        field_simp
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ 3*D*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 := hs
    _ ≤ (3*D+1)^4*(X*H*(Real.log H/W)^(1/4:ℝ)/Real.log R)^4 :=
      mul_le_mul_of_nonneg_right hKpow (by positivity)
    _ = _ := by ring
theorem Qd3 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (P : Finset ℕ) (X H : ℕ), 1 ≤ H → H ≤ X → R ≤ X →
      1 ≤ Real.log (H:ℝ) →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ R ≤ p ∧ p ≤ 2*R) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ W : ℝ, 1 ≤ W → W ≤ (R:ℝ) → (R:ℝ) ≤ (H:ℝ)/W →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q → W ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ)/W →
      ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 →
      (∑ k ∈ range X, ‖Qak P ((X+H)/R+1) H 1 a c α k‖) ≤
        C*(X:ℝ)*H*(Real.log (H:ℝ)/W)^(1/4:ℝ)/Real.log (R:ℝ) := by
  obtain ⟨D,hD,hbound⟩ := Qd0
  refine ⟨3*D+1,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with R hbound hR
  intro P X H hH hHX hRX hlogH hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ
  have hH0 : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hlogR : 0 < Real.log (R:ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  exact Qet D _ X H R W hD.le (Nat.cast_nonneg X)
    hH0 hlogH hlogR (by linarith)
    (hbound P X H hH hHX hRX hP a c ha hc W hW hWR hRH r q hq hWq hqH α hcop happ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QdQ :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ (P J : Finset ℕ) (X H N : ℕ), 1 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → J ⊆ Icc 1 N →
      (∀ p ∈ P, Nat.log 2 p ∈ J) → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ j ∈ J, R₀ ≤ 2 ^ j ∧ 2 ^ j ≤ X) →
      ∀ W : ℝ, 1 ≤ W →
      (∀ j ∈ J, W ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (H : ℝ) / W) →
      ∀ (a c : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      W ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ k ∈ range X, ‖Qak P (X + H + 1) H 1 a c α k‖) ≤
        C * (X : ℝ) * H * (1 + Real.log (N : ℝ)) * (Real.log (H : ℝ)/W)^(1/4:ℝ) := by
  obtain ⟨D, hD, hbound⟩ := Qd3
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D / Real.log 2, div_pos hD hlog2, R₀, ?_⟩
  intro P J X H N hH hHX hlogH hJN hPJ hP hR W hW hgeom a c ha hc r q hq hWq hqH α hcop happ
  let M : ℕ → ℕ := fun j => (X + H) / 2 ^ j + 1
  have hcut : ∀ k ∈ range X, ∀ p ∈ P, (k + H) / (1 * p) < X + H + 1 := by
    intro k hk p _
    have hkX := mem_range.mp hk
    have hd := Nat.div_le_self (k + H) (1 * p)
    omega
  have hcuts : ∀ j ∈ J, ∀ k ∈ range X, ∀ p ∈ Qax P j,
      (k + H) / (1 * p) < M j := by
    intro j hj k hk p hp
    simp only [one_mul]
    exact QdW X H (2 ^ j) p k (by positivity)
      (QbU P j p hp (hP p (mem_filter.mp hp).1).1.pos).1
      (mem_range.mp hk)
  let K : ℝ := D * (X : ℝ) * H * (Real.log (H : ℝ)/W)^(1/4:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hblock : ∀ j ∈ J,
      (∑ k ∈ range X, ‖Qak (Qax P j) (M j) H 1 a c α k‖) ≤
        K / Real.log ((2 : ℝ) ^ j) := by
    intro j hj
    have hprime : ∀ p ∈ Qax P j,
        p.Prime ∧ p ≠ 2 ∧ 2 ^ j ≤ p ∧ p ≤ 2 * 2 ^ j := by
      intro p hp
      have hpP := (mem_filter.mp hp).1
      exact ⟨(hP p hpP).1, (hP p hpP).2,
        QbU P j p hp (hP p hpP).1.pos⟩
    have hh := hR₀ (2 ^ j) (hR j hj).1 (Qax P j) X H
      hH hHX (hR j hj).2 hlogH hprime a c ha
      (fun p hp => hc p (mem_filter.mp hp).1)
      W hW (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).1)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hgeom j hj).2)
      r q hq hWq hqH α hcop happ
    dsimp [M, K]
    convert! hh using 1
    push_cast
    ring
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ range X,
        ‖Qak (Qax P j) (M j) H 1 a c α k‖ :=
      QdO J P hPJ X (X + H + 1) H 1 M hcut hcuts a c α
    _ ≤ K * (1 + Real.log (N : ℝ)) / Real.log 2 :=
      Qe5 J N hJN K hK _ hblock
    _ = _ := by dsimp [K]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeY :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ {ι : Type*} (I : Finset ι) (P : ι → Finset ℕ),
      (∀ i ∈ I, ∀ p ∈ P i, p.Prime) → Set.PairwiseDisjoint (I : Set ι) P →
      ∀ i ∈ I, ∀ (J : Finset ℕ) (X H N : ℕ), 1 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → J ⊆ Icc 1 N →
      (∀ p ∈ P i, Nat.log 2 p ∈ J) → (∀ p ∈ P i, p ≠ 2) →
      (∀ j ∈ J, R₀ ≤ 2 ^ j ∧ 2 ^ j ≤ X) →
      ∀ W : ℝ, 1 ≤ W →
      (∀ j ∈ J, W ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (H : ℝ) / W) →
      ∀ (F : ℕ → ℂ), Multiplicative F → OneBounded F →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      W ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      Qal (Qah I P F) X H α ≤
        C * (X : ℝ) * H * (1 + Real.log (N : ℝ)) * (Real.log (H : ℝ)/W)^(1/4:ℝ) +
          3 * (H : ℝ) * (X + H) * ∑ p ∈ P i, 1 / (p : ℝ) ^ 2 := by
  obtain ⟨C, hC, R₀, hbound⟩ := QdQ
  refine ⟨C, hC, R₀, ?_⟩
  intro ι I P hP hdis i hi J X H N hH hHX hlogH hJN hPJ hodd hR W hW hgeom
    F hF hFb r q hq hWq hqH α hcop happ
  let B := Qah (I.erase i) P F
  let a := QaN (P i) B
  have ha : ∀ m, ‖a m‖ ≤ 1 :=
    QeC (P i) B
      (Qbn (I.erase i) P F hFb)
  have hc : ∀ p ∈ P i, ‖F p‖ ≤ 1 := fun p hp => hFb p (hP i hi p hp).pos
  have hbil := hbound (P i) J X H N hH hHX hlogH hJN hPJ
    (fun p hp => ⟨hP i hi p hp, hodd p hp⟩) hR W hW hgeom a F ha hc
    r q hq hWq hqH α hcop happ
  have hcut : ∀ p ∈ P i, ∀ k ∈ range X, (k + H) / p < X + H + 1 := by
    intro p _ k hk
    have hkX := mem_range.mp hk
    have hd := Nat.div_le_self (k + H) p
    omega
  have htyp := QeW I P hP hdis hi F hF hFb
    X H (X + H + 1) hcut α
  exact htyp.trans (add_le_add hbil le_rfl)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qeu (P : Finset ℕ) (H R₀ : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (W : ℝ) (hW : 1 ≤ W)
    (hrange : ∀ p ∈ P, 2 * R₀ ≤ p ∧
      2 * W ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (H : ℝ) / W) :
    let J := P.image (Nat.log 2)
    J ⊆ Icc 1 (Nat.log 2 H) ∧
      (∀ p ∈ P, Nat.log 2 p ∈ J) ∧
      (∀ j ∈ J, R₀ ≤ 2 ^ j ∧ 2 ^ j ≤ H) ∧
      (∀ j ∈ J, W ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (H : ℝ) / W) := by
  dsimp only
  have hpH (p : ℕ) (hp : p ∈ P) : p ≤ H := by
    have hh := (hrange p hp).2.2
    have hb : (p : ℝ) ≤ H := hh.trans (div_le_self (Nat.cast_nonneg H) hW)
    exact_mod_cast hb
  refine ⟨?_, fun p hp => mem_image.mpr ⟨p, hp, rfl⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨QbT (hP p hp).two_le,
      Nat.log_mono_right (hpH p hp)⟩
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have hd := Qbh (hP p hp).pos rfl
    constructor
    · nlinarith [(hrange p hp).1, hd.2]
    · exact hd.1.trans (hpH p hp)
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have hd := Qbh (hP p hp).pos rfl
    have hlo : (2 : ℝ) * (2 : ℝ) ^ Nat.log 2 p ≥ p := by exact_mod_cast hd.2
    have hhi : (2 : ℝ) ^ Nat.log 2 p ≤ p := by exact_mod_cast hd.1
    exact ⟨by linarith [(hrange p hp).2.1], hhi.trans (hrange p hp).2.2⟩
theorem QeX :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ {ι : Type*} (I : Finset ι) (P : ι → Finset ℕ),
      (∀ i ∈ I, ∀ p ∈ P i, p.Prime) → Set.PairwiseDisjoint (I : Set ι) P →
      ∀ i ∈ I, ∀ (X H : ℕ), 2 ≤ H → H ≤ X →
      1 ≤ Real.log (H : ℝ) → 1 ≤ Real.log (Real.log (H : ℝ)) →
      ∀ W : ℝ, 1 ≤ W →
      (∀ p ∈ P i, p ≠ 2 ∧ 2 * R₀ ≤ p ∧
        2 * W ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (H : ℝ) / W) →
      ∀ (F : ℕ → ℂ), Multiplicative F → OneBounded F →
      ∀ (r : ℤ) (q : ℕ), 2 ≤ q →
      W ≤ (q : ℝ) →
      (q : ℝ) ≤ (H : ℝ) / W →
      ∀ α : ℝ, IsCoprime (q : ℤ) r →
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      Qal (Qah I P F) X H α ≤
        C * (X : ℝ) * H * Real.log (Real.log (H : ℝ)) * (Real.log (H : ℝ)/W)^(1/4:ℝ) +
          3 * (H : ℝ) * (X + H) * ∑ p ∈ P i, 1 / (p : ℝ) ^ 2 := by
  obtain ⟨C, hC, R₀, hbound⟩ := QeY
  refine ⟨3 * C, by positivity, R₀, ?_⟩
  intro ι I P hP hdis i hi X H hH hHX hlogH hloglog W hW hrange F hF hFb
    r q hq hWq hqH α hcop happ
  obtain ⟨hJ, hPJ, hR, hgeom⟩ := Qeu (P i) H R₀ (hP i hi)
    W hW (fun p hp => (hrange p hp).2)
  have hbound' := hbound I P hP hdis i hi ((P i).image (Nat.log 2)) X H (Nat.log 2 H)
    (by omega) hHX hlogH hJ hPJ (fun p hp => (hrange p hp).1)
    (fun j hj => ⟨(hR j hj).1, (hR j hj).2.trans hHX⟩) W hW hgeom
    F hF hFb r q hq hWq hqH α hcop happ
  apply hbound'.trans
  apply add_le_add _ le_rfl
  have hh := mul_le_mul_of_nonneg_left (Qd1 H hH hlogH hloglog)
    (by positivity : 0 ≤ C * (X : ℝ) * H)
  have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (show 0 ≤ Real.log (H:ℝ)/W by positivity) (1/4:ℝ))
  convert! hh' using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qe1 :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ,
      ∀ {ι : Type*} (I : Finset ι) (P : ι → Finset ℕ),
      (∀ i ∈ I, ∀ p ∈ P i, p.Prime) → Set.PairwiseDisjoint (I:Set ι) P →
      ∀ i ∈ I, ∀ X H : ℕ, 2 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
      ∀ W : ℝ, 1 ≤ W → Real.log (H:ℝ) ≤ W^(1/5:ℝ) →
      (∀ p ∈ P i, p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (H:ℝ)/W) →
      ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
      ∀ r : ℤ, ∀ q : ℕ, 2 ≤ q → W ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ)/W →
      ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      Qal (Qah I P F) X H α ≤
        C*(X:ℝ)*H*Qaj W := by
  obtain ⟨C,hC,R₀,hbound⟩ := QeX
  refine ⟨C+12,by positivity,R₀,?_⟩
  intro ι I P hP hdis i hi X H hH hHX hLH hLL W hW hcap hrange F hFm hFb r q hq hWq hqH α hcop happ
  have hW0 : 0 < W := by linarith
  have hR : 0 < ⌈W⌉₊ := Nat.ceil_pos.mpr hW0
  have hpr : ∀ p ∈ P i, ⌈W⌉₊ ≤ p ∧ p ≤ H := by
    intro p hp
    have hr := hrange p hp
    refine ⟨Nat.ceil_le.mpr (by linarith [hr.2.2.1]),?_⟩
    exact_mod_cast hr.2.2.2.trans (div_le_self (Nat.cast_nonneg H) hW)
  have htail : (∑ p ∈ P i, 1/(p:ℝ)^2) ≤ 2/W := by
    apply (QeS (P i) ⌈W⌉₊ H hR hpr).trans
    exact div_le_div_of_nonneg_left (by norm_num) hW0 (Nat.le_ceil W)
  have hworking := Qdw hW hLH hcap
  have hinv : W⁻¹ ≤ Qaj W := by
    calc
      _ = W^(-1:ℝ) := (Real.rpow_neg_one W).symm
      _ ≤ W^(-1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
  have hx : (X:ℝ)+(H:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show X+H ≤ 2*X by omega)
  have hmain := mul_le_mul_of_nonneg_left hworking (show 0 ≤ C*(X:ℝ)*H by positivity)
  have he : 3*(H:ℝ)*(X+H)*(∑ p ∈ P i, 1/(p:ℝ)^2) ≤
      12*(X:ℝ)*H*Qaj W := by
    calc
      _ ≤ 3*(H:ℝ)*(X+H)*(2/W) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 3*(H:ℝ)*(2*X)*(2/W) := by gcongr
      _ = 12*(X:ℝ)*H*W⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  apply (hbound I P hP hdis i hi X H hH hHX hLH hLL W hW hrange
    F hFm hFb r q hq hWq hqH α hcop happ).trans
  have hh := add_le_add hmain he
  convert! hh using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QdJ (R₀ : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) →
      W ≤ Real.log (H:ℝ)^5 →
      let h := Qab H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      2 ≤ h ∧ 1 ≤ W ∧ W ≤ h ∧ 1 ≤ Real.log (h:ℝ) ∧
        1 ≤ Real.log (Real.log (h:ℝ)) ∧ Real.log (h:ℝ) ≤ W^(1/5:ℝ) ∧
        (∀ p ∈ mrtPrimeBand (mrtBandLower P Q 1) (mrtBandUpper Q 1),
          p ≠ 2 ∧ 2*R₀ ≤ p ∧ 2*W ≤ (p:ℝ) ∧ (p:ℝ) ≤ (h:ℝ)/W) := by
  have hlog : Tendsto (fun W:ℝ => Real.log W) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [Qa8,QaS 2,
    (hlog.comp hlog).eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop ((2*R₀:ℕ):ℝ)] with W hp hpower hLL hL hR
  intro H hH hLH hWH
  dsimp only
  obtain ⟨hW,hpar⟩ := hp
  obtain ⟨hP,hPQ,_,_,_,_,_⟩ := hpar H hH hLH hWH
  let h := Qab H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hhpow : W^2 ≤ (h:ℝ) := hpower H hH hLH hWH
  have hWh : W ≤ (h:ℝ) := (le_self_pow₀ hW1 (by decide : (2:ℕ)≠0)).trans hhpow
  have hh : 2 ≤ h := by exact_mod_cast hW.trans hWh
  have hLh : 1 ≤ Real.log (h:ℝ) := hL.trans (Real.log_le_log hW0 hWh)
  have hLLh : 1 ≤ Real.log (Real.log (h:ℝ)) :=
    hLL.trans (Real.log_le_log (by linarith : 0 < Real.log W)
      (Real.log_le_log hW0 hWh))
  have hcap : Real.log (h:ℝ) ≤ W^(1/5:ℝ) := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0< h by omega))
      (Qbf H hW0.le)
    simpa only [Real.log_exp] using hl
  refine ⟨hh,hW1,hWh,hLh,hLLh,hcap,?_⟩
  intro p hp
  have hPW : 2*W ≤ P :=
    (show 2*W ≤ W^2 by nlinarith only [hW]).trans
      (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤500000))
  have hPR : ((2*R₀:ℕ):ℝ) ≤ P :=
    hR.trans (le_self_pow₀ hW1 (by decide : (500000:ℕ)≠0))
  have hQH : Q ≤ (h:ℝ)/W := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hW0
    (le_self_pow₀ hW1 (by decide : (3:ℕ)≠0))
  exact Qdv hP hPQ hPW hPR hQH hp
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem QdI :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := Qar L H M
      let h := Qab H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∀ Y J : ℕ, h ≤ Y → 1 ≤ J →
    ∀ F : ℕ → ℂ, Multiplicative F → OneBounded F →
    ∀ r : ℤ, ∀ q : ℕ, W ≤ (q:ℝ) → (q:ℝ) ≤ (h:ℝ)/W →
    ∀ α : ℝ, IsCoprime (q:ℤ) r → |α-(r:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      Qal (Qah (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
      C*(Y:ℝ)*h*(Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
  obtain ⟨C,hC,R₀,hminor⟩ := Qe1
  obtain ⟨W₀,hW₀⟩ := eventually_atTop.mp
    ((QdJ R₀).and Qa8)
  refine ⟨21*C,by positivity,W₀,?_⟩
  filter_upwards [Qbe,eventually_ge_atTop (1:ℝ)] with L hrate hL
  intro H hH hLH hLL M hM
  dsimp only
  intro hWlarge Y J hhY hJ F hFm hFb r q hWq hqh α hcop happ
  let W := Qar L H M
  let h := Qab H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  obtain ⟨_,hWH,_,_⟩ := Qa4 hL hLH hM
  obtain ⟨hwindow,hprime⟩ := hW₀ W hWlarge
  obtain ⟨hh,hW,hWh,hLh,hLLh,hcap,hprimes⟩ := hwindow H hH hLH hWH
  obtain ⟨hP,hPQ,hLP,_,_,_,_⟩ := hprime.2 H hH hLH hWH
  have hq : 2 ≤ q := by exact_mod_cast hprime.1.trans hWq
  have hm := hminor (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => Qbm hp)
    (Qdu hP hPQ (by linarith)) 1
    (mem_Icc.mpr ⟨le_rfl,hJ⟩) Y h hh hhY hLh hLLh W hW hcap hprimes
    F hFm hFb r q hq hWq hqh α hcop happ
  have hs := hrate (H:ℝ) M hLH hLL hM
  rw [mul_div_assoc] at hs
  have he : Qaj W ≤
      21*(Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have herr : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    linarith only [hs,hshort,herr]
  apply hm.trans
  have hp := mul_le_mul_of_nonneg_left he (show 0≤ C*(Y:ℝ)*h by positivity)
  convert! hp using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma QeG (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (r : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / q| ≤ 1 / (((Q : ℝ) + 1) * q) ∧
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨a, ha, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hq0 : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have happrox : |α - (a.num : ℝ) / a.den| ≤ 1 / (((Q : ℝ) + 1) * a.den) := by
    simpa only [Rat.cast_def] using ha
  refine ⟨a.num, a.den, a.pos, hden, ?_, happrox, ?_⟩
  · apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using a.reduced.symm
  · apply happrox.trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hq0)
    have hden' : (a.den : ℝ) ≤ Q := by exact_mod_cast hden
    nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma QeO (α : ℝ) (H : ℕ) (W : ℝ)
    (hW : 0 < W) (hWH : W ≤ H) :
    ∃ (r : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ (H : ℝ) / W ∧
      IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / q| ≤ W / ((H : ℝ) * q) ∧
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  let Q : ℕ := ⌊(H : ℝ) / W⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr ((le_div_iff₀ hW).mpr (by simpa using hWH))
  obtain ⟨r, q, hq, hqQ, hcop, happ, hsquare⟩ := QeG α Q hQ
  have hcut : (q : ℝ) ≤ (H : ℝ) / W :=
    (by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans (Nat.floor_le (by positivity))
  have hH : (0 : ℝ) < H := hW.trans_le hWH
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hQlarge : (H : ℝ) ≤ ((Q : ℝ) + 1) * W :=
    (div_le_iff₀ hW).mp (Nat.lt_floor_add_one ((H : ℝ) / W)).le
  refine ⟨r, q, hq, hcut, hcop, happ.trans ?_, hsquare⟩
  apply (div_le_div_iff₀ (mul_pos hQ0 hq0) (mul_pos hH hq0)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hQlarge hq0.le]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
def MajorEstimate : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := Qar (Real.log X) H M
      let h := Qab H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X → ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
    ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      QaY F X H M → ∀ r : ℤ, ∀ q : ℕ,
      0 < q → (q:ℝ) ≤ W → ∀ β : ℝ, |β| ≤ W/((h:ℝ)*q) →
      Qal (Qah (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h ((r:ℝ)/q+β) ≤
      C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H)
theorem Qf2
    (major : MajorEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := Qar (Real.log X) H M
      let h := Qab H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∃ J : ℕ, 1 ≤ J ∧
        (∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ Real.sqrt (Real.log X)/2) ∧
      ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
        QaY F X H M → ∀ α : ℝ,
        Qal (Qah (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
        C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C₁,hC₁,W₁,X₁,hmajor⟩ := major
  obtain ⟨C₂,hC₂,W₂,hminor⟩ := QdI
  obtain ⟨W₃,X₃,hpar⟩ := Qgc
  obtain ⟨W₄,hpow⟩ := eventually_atTop.mp (QaS 1)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₄,hX₄⟩ := eventually_atTop.mp
    ((hlog.eventually hminor).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
        (eventually_ge_atTop (max X₁ X₃))))
  refine ⟨C₁+C₂,by positivity,max W₁ (max W₂ (max W₃ W₄)),X₄,?_⟩
  intro X H hX hH hHX hLH hLL M hM
  dsimp only
  intro hWlarge
  let W := Qar (Real.log X) H M
  let h := Qab H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  obtain ⟨hm,hLX,hXs⟩ := hX₄ X hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hXs
  have hX₃ : X₃ ≤ X := (le_max_right _ _).trans hXs
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans hWlarge
  have hW₂ : W₂ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hWlarge)
  have hW₃ : W₃ ≤ W := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hWlarge))
  have hW₄ : W₄ ≤ W := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hWlarge))
  obtain ⟨hW,hWH,hWX,_⟩ := Qa4 hLX hLH hM
  have hW0 : 0 < W := by linarith
  have hWh : W ≤ (h:ℝ) := by
    simpa only [pow_one] using hpow W hW₄ H (by omega) hLH hWH
  obtain ⟨_,_,J,hJ,_,_,hup,hbands⟩ := hpar W hW₃ H (by omega) hLH hWH X hX₃ hWX
  refine ⟨J,hJ,hup,?_⟩
  intro Y hXY hY F hF1 hFm hFb hd α
  have hE : 0 ≤ Real.exp (-M/20)+mrtShortError X H := by
    unfold mrtShortError
    positivity
  obtain ⟨r,q,hq,hqh,hcop,happ,hsq⟩ := QeO α h W hW0 hWh
  by_cases hqW : (q:ℝ) ≤ W
  · have hb : ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n)) := by
      intro n hn hnX
      exact hbands n hn (by omega)
    have ha := hmajor X H hX₁ hH hHX hLH hLL M hM hW₁ Y hXY hY J hJ hb
      F hF1 hFm hFb hd r q hq hqW (α-(r:ℝ)/q) happ
    rw [show (r:ℝ)/q+(α-(r:ℝ)/q)=α by ring] at ha
    apply ha.trans
    have hh := mul_le_mul_of_nonneg_right (show C₁ ≤ C₁+C₂ from le_add_of_nonneg_right hC₂.le)
      (show 0≤(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) by positivity)
    convert! hh using 1 <;> ring
  · have hWY : h ≤ Y := (Qbg H W).trans (hHX.trans hXY)
    have ha := hm H (by omega) hLH hLL M hM hW₂ Y J hWY hJ F hFm hFb
      r q (le_of_not_ge hqW) hqh α hcop hsq
    have ha' : Qal (Qah (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α ≤
        C₂*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
      simpa only [mrtShortError,add_assoc] using ha
    apply ha'.trans
    have hh := mul_le_mul_of_nonneg_right (show C₂ ≤ C₁+C₂ from le_add_of_nonneg_left hC₁.le)
      (show 0≤(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) by positivity)
    convert! hh using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped Classical
theorem Qfl :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (P Q : ℝ) (J : ℕ), 2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
        Real.exp (Real.sqrt (Real.log (X:ℝ))/2)) →
      ∀ (A N : ℕ) [NeZero N], X ≤ N →
      (Qas (Fin N)).probability
        (fun n => ¬mrtTypical (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
          (A+n.val)) ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C,hC,hd⟩ := Qf3
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [hlog.eventually hd,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X hd hL hX
  intro P Q J hP hPQ hQ hu A N _ hXN
  have hXp : (0:ℝ)< X := by exact_mod_cast (by omega : 0< X)
  have hu' : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
      Real.exp ((Real.log (X:ℝ))^(99/100:ℝ)) := by
    intro j hj
    apply (hu j hj).trans (Real.exp_le_exp.mpr ?_)
    exact (by nlinarith [Real.sqrt_nonneg (Real.log (X:ℝ))] :
      Real.sqrt (Real.log (X:ℝ))/2 ≤ Real.sqrt (Real.log (X:ℝ))).trans
      (Qft hL)
  have hsize : (1/2:ℝ)*Real.exp ((Real.log (X:ℝ))^(199/200:ℝ)) ≤ N := by
    calc
      _ ≤ Real.exp ((Real.log (X:ℝ))^(199/200:ℝ)) := by
        nlinarith [Real.exp_pos ((Real.log (X:ℝ))^(199/200:ℝ))]
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hL (by norm_num))
      _ = (X:ℝ) := Real.exp_log hXp
      _ ≤ N := by exact_mod_cast hXN
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  have heq (n:ℕ) : mrtTypical univ
      (fun j : {j:ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) n ↔
      mrtTypical (Icc 1 J) V n := by simp [mrtTypical]
  have hp := hd P Q J hP hPQ hQ hu' A N hsize
  change (Qas (Fin N)).probability
    (fun n => ¬mrtTypical univ
      (fun j : {j:ℕ // j ∈ (Icc 1 J : Finset ℕ)} => V j) (A+n.val)) ≤ _ at hp
  simpa only [heq] using hp
theorem Qf6 :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
      ∀ W : ℝ, W₀ ≤ W → ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      ∀ X : ℕ, X₀ ≤ X → ∀ J : ℕ,
      let P := W^(500000:ℕ)
      let Q := (Qab H W:ℝ)/W^3
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤
        Real.exp (Real.sqrt (Real.log (X:ℝ))/2)) →
      ∀ (A N : ℕ) [NeZero N], X ≤ N →
      (Qas (Fin N)).probability
        (fun n => ¬mrtTypical (Icc 1 J)
          (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
          (A+n.val)) ≤ C*Qaj W := by
  obtain ⟨C,hC,hd⟩ := Qfl
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp hd
  have hw := (Qa8.and
    ((QaS 6).and QdA))
  obtain ⟨W₀,hW₀⟩ := Filter.eventually_atTop.mp hw
  refine ⟨C*(8*500000),by positivity,W₀,X₀,?_⟩
  intro W hW H hH hLH hWH X hX J
  dsimp only
  intro hu A N _ hXN
  have hw := hW₀ W hW
  have hp := hw.1.2 H hH hLH hWH
  have hb := Qdy 500000 hw.1.1 hLH hWH
    (hw.2.1 H hH hLH hWH) hw.2.2
  have hd := hX₀ X hX (W^(500000:ℕ))
    ((Qab H W:ℝ)/W^3) J hp.1 hp.2.1 hp.2.2.2.1 hu A N hXN
  calc
    _ ≤ C*Real.log (W^(500000:ℕ))/
        Real.log ((Qab H W:ℝ)/W^3) := hd
    _ = C*(Real.log (W^(500000:ℕ))/
        Real.log ((Qab H W:ℝ)/W^3)) := by ring
    _ ≤ C*(8*(500000:ℝ)*Qaj W) :=
      mul_le_mul_of_nonneg_left hb hC.le
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
theorem Qfx
    (major : MajorEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := Qar (Real.log X) H M
      let h := Qab H W
      W₀ ≤ W → ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
        QaY F X H M → ∀ α : ℝ,
        Qal F Y h α ≤
        C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C₁,hC₁,W₁,X₁,htypical⟩ := Qf2 major
  obtain ⟨C₂,hC₂,W₂,X₂,hdensity⟩ := Qf6
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₃,hX₃⟩ := eventually_atTop.mp
    ((hlog.eventually Qbe).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
        (eventually_ge_atTop (max X₁ (max X₂ 2)))))
  refine ⟨C₁+42*C₂,by positivity,max W₁ W₂,X₃,?_⟩
  intro X H hX hH hHX hLH hLL M hM
  dsimp only
  intro hWlarge Y hXY hY F hF1 hFm hFb hd α
  let W := Qar (Real.log X) H M
  let h := Qab H W
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  let E := Real.exp (-M/20)+mrtShortError X H
  obtain ⟨hrate,hLX,hXs⟩ := hX₃ X hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hXs
  have hX₂ : X₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXs)
  have hXpos : 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXs)
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans hWlarge
  have hW₂ : W₂ ≤ W := (le_max_right _ _).trans hWlarge
  obtain ⟨hW,hWH,_,_⟩ := Qa4 hLX hLH hM
  obtain ⟨J,hJ,hup,ht⟩ := htypical X H hX₁ hH hHX hLH hLL M hM hW₁
  have ht' := ht Y hXY hY F hF1 hFm hFb hd α
  have hu : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log X)/2) := by
    intro j hj
    have hh := Real.exp_le_exp.mpr (hup j hj)
    change Real.exp (Real.log (mrtBandUpper Q j)) ≤ _ at hh
    rwa [Real.exp_log (show 0 < mrtBandUpper Q j from Real.exp_pos _)] at hh
  let : NeZero (Y+h) := ⟨by omega⟩
  have hden := hdensity W hW₂ H (by omega) hLH hWH X hX₂ J hu 1 (Y+h) (by omega)
  have hk : Qaj W ≤ 21*E := by
    have hh := hrate H M hLH hLL hM
    rw [mul_div_assoc] at hh
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have herr : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp only [E,mrtShortError]
    linarith only [hh,hshort,herr]
  have hE : 0 ≤ E := by dsimp [E,mrtShortError]; positivity
  have hN : ((Y+h:ℕ):ℝ) ≤ 2*(Y:ℝ) := by
    have hh : h ≤ Y := (Qbg H W).trans (hHX.trans hXY)
    exact_mod_cast (show Y+h ≤ 2*Y by omega)
  have he : (h:ℝ)*(Y+h)*(C₂*Qaj W) ≤ 42*C₂*(Y:ℝ)*h*E := by
    calc
      _ ≤ (h:ℝ)*(2*Y)*(C₂*Qaj W) := by
        have hκ : 0 ≤ Qaj W := mul_nonneg
          (by linarith [Real.log_nonneg hW]) (Real.rpow_nonneg (by linarith) _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using hN)
            (Nat.cast_nonneg h)) (mul_nonneg hC₂.le hκ)
      _ ≤ (h:ℝ)*(2*Y)*(C₂*(21*E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hC₂.le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ Qal (Qah (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h α+
        (h:ℝ)*(Y+h)*(C₂*Qaj W) :=
      QeJ _ _ F hFb Y h α _ hden
    _ ≤ C₁*(Y:ℝ)*h*E+42*C₂*(Y:ℝ)*h*E := add_le_add ht' he
    _ = _ := by dsimp only [E]; ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbL : 0 < Real.log (Real.log (10:ℝ)) := by
  apply Real.log_pos
  have hh := Real.log_lt_log (Real.exp_pos 1)
    (show Real.exp 1 < (10:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh
lemma Qde {B : ℝ} (hB : 10 ≤ B) {H : ℕ}
    (hH : 10 ≤ H) (hHB : (H:ℝ) ≤ B) :
    1 ≤ (Real.log B/Real.log (Real.log (10:ℝ)))*
      (Real.log (Real.log (H:ℝ))/Real.log H) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : 0 < (H:ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  have hlH : 0 < Real.log (H:ℝ) := Real.log_pos (by linarith)
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hc := QbL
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
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qa7 {H : ℕ} (hH : 10 ≤ H) :
    1 ≤ Real.log (H:ℝ) := by
  have hHr : (10:ℝ) ≤ H := by exact_mod_cast hH
  have hh := Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ (H:ℝ) by linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using hh
lemma Qfz {L M : ℝ} {H : ℕ} (hH : 10≤ H)
    (hlarge : Real.exp 5 ≤ Qar L H M) :
    1 ≤ Real.log (H:ℝ) ∧ 1 ≤ Real.log (Real.log (H:ℝ)) := by
  have hLH := Qa7 hH
  have hp : (Real.exp 1)^5 ≤ (Real.log (H:ℝ))^5 := by
    calc
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Qar L H M := hlarge
      _ ≤ _ := min_le_left _ _
  have he : Real.exp 1 ≤ Real.log (H:ℝ) :=
    (pow_le_pow_iff_left₀ (Real.exp_pos 1).le (by linarith) (by decide : 5≠0)).mp hp
  refine ⟨hLH,?_⟩
  have hh := Real.log_le_log (Real.exp_pos 1) he
  simpa only [Real.log_exp] using hh
lemma Qb7 {X H : ℕ} (hH : 10 ≤ H) (hHX : H ≤ X) :
    0 ≤ mrtShortError X H := by
  have hLH := Qa7 hH
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  unfold mrtShortError
  exact add_nonneg
    (div_nonneg (Real.log_nonneg hLH) (by linarith))
    (Real.rpow_nonneg (Real.log_nonneg hX1) _)
lemma QfZ {X H : ℕ} {B M : ℝ}
    (hB : 2 ≤ B) (hH : 10 ≤ H) (hHX : H ≤ X)
    (hsmall : Qar (Real.log (X:ℝ)) H M ≤ B) :
    (H:ℝ) ≤ Real.exp (B^(125:ℕ)) ∨ Real.exp (M/3) ≤ B := by
  have hLH := Qa7 hH
  have hLX := Qa7 (hH.trans hHX)
  have hHp : (0:ℝ)< H := by exact_mod_cast (show 0< H by omega)
  have hB1 : 1 ≤ B := by linarith
  have hconvert (hlog : Real.log (H:ℝ) ≤ B^(125:ℕ)) :
      (H:ℝ) ≤ Real.exp (B^(125:ℕ)) := by
    calc
      _ = Real.exp (Real.log (H:ℝ)) := (Real.exp_log hHp).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  simp only [Qar,min_le_iff] at hsmall
  rcases hsmall with hh | hx | hm
  · left
    apply hconvert
    exact (le_self_pow₀ hLH (by decide : 5 ≠ 0)).trans
      (hh.trans (le_self_pow₀ hB1 (by decide : 125 ≠ 0)))
  · left
    have hp : Real.log (X:ℝ) ≤ B^(125:ℕ) := by
      calc
        _ = ((Real.log (X:ℝ))^(1/125:ℝ))^(125:ℕ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤ Real.log (X:ℝ))]
          norm_num
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hx 125
    apply hconvert
    exact (Real.log_le_log hHp (by exact_mod_cast hHX)).trans hp
  · exact Or.inr hm
lemma Qf0 {B M : ℝ} (hB : 2 ≤ B)
    (hM : Real.exp (M/3) ≤ B) :
    1 ≤ B*Real.exp (-M/20) := by
  have hB0 : 0< B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hm := Real.log_le_log (Real.exp_pos (M/3)) hM
  rw [Real.log_exp] at hm
  have he : Real.exp (-Real.log B) ≤ Real.exp (-M/20) :=
    Real.exp_le_exp.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left he hB0.le
  rw [Real.exp_neg,Real.exp_log hB0,mul_inv_cancel₀ hB0.ne'] at hh
  exact hh
theorem QfX (B₀ : ℝ) (X₀ : ℕ) :
    ∃ C : ℝ, 0< C ∧ ∀ X H : ℕ, 10≤ H → H≤ X → ∀ M : ℝ,
      (Qar (Real.log (X:ℝ)) H M ≤ B₀ ∨ X≤ X₀) →
      1 ≤ C*(Real.exp (-M/20)+mrtShortError X H) := by
  let B := max 2 B₀
  let Z := max 10 (max (Real.exp (B^(125:ℕ))) (X₀:ℝ))
  let K := Real.log Z/Real.log (Real.log (10:ℝ))
  have hB : 2≤ B := le_max_left _ _
  have hZ : 10≤ Z := le_max_left _ _
  have hK : 0≤ K := div_nonneg
    (Real.log_nonneg (by linarith)) QbL.le
  refine ⟨K+B+1,by positivity,?_⟩
  intro X H hH hHX M hcase
  have hδ := Qb7 hH hHX
  have hR : 0 ≤ Real.exp (-M/20)+mrtShortError X H := by positivity
  have hbound (hHZ : (H:ℝ)≤ Z) :
      1 ≤ (K+B+1)*(Real.exp (-M/20)+mrtShortError X H) := by
    have hh := Qde hZ hH hHZ
    have hr : Real.log (Real.log (H:ℝ))/Real.log H ≤
        Real.exp (-M/20)+mrtShortError X H := by
      unfold mrtShortError
      linarith [Real.exp_pos (-M/20),
        Real.rpow_nonneg (Real.log_nonneg
          (show (1:ℝ)≤ X by exact_mod_cast (show 1≤ X by omega))) (-1/700:ℝ)]
    calc
      _ ≤ K*(Real.log (Real.log (H:ℝ))/Real.log H) := hh
      _ ≤ K*(Real.exp (-M/20)+mrtShortError X H) := mul_le_mul_of_nonneg_left hr hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  rcases hcase with hsmall | hX
  · rcases QfZ hB hH hHX
      (hsmall.trans (le_max_right _ _)) with hlength | hexp
    · apply hbound
      exact hlength.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hh := Qf0 hB hexp
      calc
        _ ≤ B*Real.exp (-M/20) := hh
        _ ≤ B*(Real.exp (-M/20)+mrtShortError X H) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  · apply hbound
    have hHXr : (H:ℝ)≤ X₀ := by exact_mod_cast hHX.trans hX
    exact hHXr.trans ((le_max_right _ _).trans (le_max_right _ _))
theorem QfY (B₀ : ℝ) (X₀ : ℕ) :
    ∃ C : ℝ, 0< C ∧ ∀ X H : ℕ, 10≤ H → H≤ X →
      ∀ F : ℕ → ℂ, OneBounded F → ∀ M : ℝ,
      (Qar (Real.log (X:ℝ)) H M ≤ B₀ ∨ X≤ X₀) →
      ∀ α : ℝ, Qal F X H α ≤
        C*(H:ℝ)*X*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C,hC,hbound⟩ := QfX B₀ X₀
  refine ⟨C,hC,?_⟩
  intro X H hH hHX F hF M hcase α
  have hh := mul_le_mul_of_nonneg_left (hbound X H hH hHX M hcase)
    (show 0≤(X:ℝ)*H by positivity)
  calc
    _ ≤ (X:ℝ)*H := QeN F hF X H α
    _ ≤ _ := by convert! hh using 1 <;> ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Multiplicative.one_zero_or_one {F : ℕ → ℂ} (hF : Multiplicative F) :
    F 1 = 0 ∨ F 1 = 1 := by
  apply eq_zero_or_one_of_sq_eq_self
  simpa only [pow_two,one_mul] using
    (hF 1 1 Nat.one_pos Nat.one_pos (by decide)).symm
lemma Multiplicative.Qh2 {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) {n : ℕ} (hn : 0 < n) : F n = 0 := by
  have hh := hF 1 n Nat.one_pos hn (Nat.coprime_one_left n)
  simpa only [one_mul,hF1,zero_mul] using hh
lemma QgM {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) (H : ℕ) (α x : ℝ) :
    Qac F H α x = 0 := by
  unfold Qac
  apply sum_eq_zero
  intro n hn
  have hp : 0 < n := by have hh := (mem_Icc.mp hn).1; omega
  rw [hF.Qh2 hF1 hp,zero_mul]
lemma QgK {F : ℕ → ℂ} (hF : Multiplicative F)
    (hF1 : F 1 = 0) (X H : ℕ) (α : ℝ) :
    Qal F X H α = 0 := by
  unfold Qal
  simp only [QgM hF hF1,norm_zero,
    intervalIntegral.integral_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QfT
    (major : MajorEstimate) :
    Qct := by
  obtain ⟨C,hC,W₀,X₀,hfull⟩ := Qfx major
  obtain ⟨W₁,hrem⟩ := eventually_atTop.mp QdC
  obtain ⟨W₂,hpower⟩ := eventually_atTop.mp (QaS 1)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁,hX₁⟩ := eventually_atTop.mp
    ((hlog.eventually Qbe).and
      ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and (eventually_ge_atTop X₀)))
  let B := max (Real.exp 5) (max W₀ (max W₁ W₂))
  obtain ⟨C₀,hC₀,htrivial⟩ := QfY B X₁
  refine ⟨C₀+2*C+21,by positivity,?_⟩
  intro X H hH hHX F hFm hFb M hd α
  let W := Qar (Real.log X) H M
  let h := Qab H W
  let E := Real.exp (-M/20)+mrtShortError X H
  have hE : 0 ≤ E := add_nonneg (Real.exp_pos _).le (Qb7 hH hHX)
  have hsmall (hcase : W ≤ B ∨ X ≤ X₁) :
      Qal F X H α ≤ (C₀+2*C+21)*(H:ℝ)*X*E := by
    have hs := htrivial X H hH hHX F hFb M hcase α
    apply hs.trans
    have hc : C₀ ≤ C₀+2*C+21 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg H))
        (Nat.cast_nonneg X)) hE
  by_cases hwsmall : W ≤ B
  · exact hsmall (Or.inl hwsmall)
  by_cases hxsmall : X ≤ X₁
  · exact hsmall (Or.inr hxsmall)
  have hBW : B ≤ W := (le_of_not_ge hwsmall)
  have hW₀ : W₀ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hBW)
  have hW₁ : W₁ ≤ W := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBW))
  have hW₂ : W₂ ≤ W := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBW))
  have heW : Real.exp 5 ≤ W := (le_max_left _ _).trans hBW
  have hM : 0 ≤ M := by
    have hWe : W ≤ Real.exp (M/3) := (min_le_right _ _).trans (min_le_right _ _)
    have hMe := Real.exp_le_exp.mp (heW.trans hWe)
    linarith
  obtain ⟨hLH,hLL⟩ := Qfz hH heW
  obtain ⟨hrate,hLX,hXX₀⟩ := hX₁ X (le_of_not_ge hxsmall)
  obtain ⟨hW,hWH,_,_⟩ := Qa4 hLX hLH hM
  have hW0 : 0 < W := by linarith
  have hWh : W ≤ (h:ℝ) := by
    simpa only [pow_one] using hpower W hW₂ H (by omega) hLH hWH
  have hh : 0 < h := by exact_mod_cast hW0.trans_le hWh
  have hhH : h ≤ H := Qbg H W
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0< H by omega)
  rcases hFm.one_zero_or_one with hzero | hone
  · rw [QgK hFm hzero]
    positivity
  have hmean := hfull X H hXX₀ hH hHX hLH hLL M hM hW₀
  have htail : W^(-1/4:ℝ) ≤ 21*E := by
    have hk := hrate H M hLH hLL hM
    rw [mul_div_assoc] at hk
    have hw : W^(-1/4:ℝ) ≤ Qaj W := by
      apply (Real.rpow_le_rpow_of_exponent_le hW (show (-1/4:ℝ)≤-1/5 by norm_num)).trans
      exact le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
    have hs : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have hl : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp only [E,mrtShortError]
    linarith only [hk,hw,hs,hl]
  have hlarge : Qal F X H α ≤ (2*C+21)*(X:ℝ)*H*E := by
    rcases hrem W hW₁ H with heq | hratio
    · have hm := hmean X le_rfl (by change X+h ≤ 2*X; omega) F hone hFm hFb hd α
      change h=H at heq
      change Qal F X h α ≤ C*(X:ℝ)*h*E at hm
      rw [heq] at hm
      have hconstant : C ≤ 2*C+21 := by linarith
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconstant
          (Nat.cast_nonneg X)) (Nat.cast_nonneg H)) hE)
    · let Y := X+H-h
      have hXY : X ≤ Y := by dsimp [Y]; omega
      have hY : Y+h ≤ 2*X := by dsimp [Y]; omega
      have hm := hmean Y hXY hY F hone hFm hFb hd α
      have hcount : ((H/h:ℕ):ℝ)*(h:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H h
      have hYreal : (Y:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show Y≤2*X by omega)
      have hmain : ((H/h:ℕ):ℝ)*Qal F Y h α ≤ 2*C*X*H*E := by
        calc
          _ ≤ ((H/h:ℕ):ℝ)*(C*(Y:ℝ)*h*E) :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
          _ = (C*(Y:ℝ)*E)*(((H/h:ℕ):ℝ)*h) := by ring
          _ ≤ (C*(2*X)*E)*(H:ℝ) := by gcongr
          _ = _ := by ring
      have hboundary : (X:ℝ)*h ≤ 21*(X:ℝ)*H*E := by
        have hb : (h:ℝ) ≤ (21*E)*H := (div_le_iff₀ hH0).mp (hratio.trans htail)
        have hs := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)
        convert! hs using 1; ring
      have hs := QfU F hFb X H h hh hhH α
      change Qal F X H α ≤
        ((H/h:ℕ):ℝ)*Qal F Y h α+(X:ℝ)*h at hs
      apply hs.trans
      have ht := add_le_add hmain hboundary
      convert! ht using 1; ring
  apply hlarge.trans
  have hc : 2*C+21 ≤ C₀+2*C+21 := by linarith
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X))
      (Nat.cast_nonneg H)) hE
  convert! hh using 1; ring
end TPC
end OAI
theorem OMA.solution : OMA.R_oeis_a349229_R1.H3 := OAI.TPC.QfT
