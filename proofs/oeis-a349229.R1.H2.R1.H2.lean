import OMAReductions.R_oeis_a349229_R1_H2_R1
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
def QaS (f : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ (N : ℝ) →
      K ≤ squaredDistance f (characterTwist χ t) N
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable def Qaz (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
open MeasureTheory
noncomputable def Qac (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)
noncomputable def Qaa (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * Qac α n
noncomputable def Qab (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖Qaa b H α y‖
noncomputable def QaA (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))
noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))
def Qav (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ QaA X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
theorem Qbv (α β : ℝ) (n : ℕ) :
    Qac (α + β) n = Qac α n * Qac β n := by
  unfold Qac
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QaR (b : ℕ → ℂ) (D : ℕ) (α : ℝ)
    (v : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (v : ℝ) (v + 1)) :
    Qaa b D α y = Qaa b D α v := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg v).trans hy.1
  have hf := Nat.floor_eq_on_Ico v y hy
  unfold Qaa
  rw [Nat.floor_add_natCast hy0, hf, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D, Nat.floor_natCast]
lemma shortExponentialSum_unit_integrable (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    IntervalIntegrable (fun y => ‖Qaa b D α y‖)
      volume (v : ℝ) (v + 1) := by
  apply (intervalIntegrable_const : IntervalIntegrable
    (fun _ : ℝ => ‖Qaa b D α v‖) volume (v : ℝ) (v + 1)).congr_uIoo
  intro y hy
  rw [Set.uIoo_of_le (by linarith : (v : ℝ) ≤ v + 1)] at hy
  exact congrArg norm (QaR b D α v ⟨hy.1.le, hy.2⟩).symm
lemma Qa1 (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) :
    (∫ y in (v : ℝ)..(v + 1), ‖Qaa b D α y‖) =
      ‖Qaa b D α v‖ := by
  calc
    _ = ∫ _y in (v : ℝ)..(v + 1), ‖Qaa b D α v‖ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro y hy
      exact congrArg norm (QaR b D α v ⟨hy.1.le, hy.2⟩)
    _ = _ := by simp
theorem Qas (b : ℕ → ℂ) (X D : ℕ) (α : ℝ) :
    Qab b X D α =
      ∑ v ∈ range X, ‖Qaa b D α v‖ := by
  unfold Qab
  symm
  calc
    _ = ∑ v ∈ range X, ∫ y in (v : ℝ)..((v + 1 : ℕ) : ℝ),
        ‖Qaa b D α y‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Qa1 b D α v).symm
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
lemma Qau (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qaa b D α v =
      ∑ n ∈ Icc (v + 1) (v + D), b n * Qac α n := by
  simp only [Qaa, Nat.floor_natCast,
    Nat.floor_add_natCast (Nat.cast_nonneg v) D]
lemma QaX (α : ℝ) (m n : ℕ) :
    Qac α (m + n) = Qac α m * Qac α n := by
  unfold Qac
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma QaB (α : ℝ) (n : ℕ) : ‖Qac α n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _
noncomputable def shortWindowSum (b : ℕ → ℂ) (D : ℕ) (α : ℝ) (v : ℕ) : ℂ :=
  ∑ m ∈ range D, b (v + m + 1) * Qac α (m + 1)
lemma QdT (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    Qaa b D α v = Qac α v * shortWindowSum b D α v := by
  rw [Qau, sum_Icc_shift]
  unfold shortWindowSum
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [show v + m + 1 = v + (m + 1) by omega, QaX]
  ring
lemma QaQ (b : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖Qaa b D α v‖ = ‖shortWindowSum b D α v‖ := by
  rw [QdT, norm_mul, QaB, one_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
def mrtTypical {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, ∃ p ∈ P j, p ∣ n
lemma Qbf (P : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hP : ∀ p ∈ P, d < p) : mrtPrimeAvoids P d := by
  intro p hp hpd
  exact (not_le_of_gt (hP p hp)) (Nat.le_of_dvd hd hpd)
theorem Qbg {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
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
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
lemma QdW (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma QdV (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma QaW {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  QdW Q p (mem_sdiff.mp hp).1
lemma QcK {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, QdV Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    QaW hp⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def Qad {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if mrtTypical J P n then F n else 0
lemma QaE {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) :
    OneBounded (Qad J P F) := by
  intro n hn
  unfold Qad
  split_ifs
  · exact hF n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def fromPrimePowers (F : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod F
@[simp] theorem QaL (F : ℕ → ℕ → ℂ) : fromPrimePowers F 1 = 1 := by
  simp [fromPrimePowers]
theorem QaT (F : ℕ → ℕ → ℂ) :
    Multiplicative (fromPrimePowers F) := by
  intro m n hm hn hcop
  unfold fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  apply Finsupp.prod_add_index_of_disjoint
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors
theorem Qbz (F : ℕ → ℕ → ℂ)
    (hF : ∀ p k, Nat.Prime p → 0 < k → ‖F p k‖ ≤ 1) :
    OneBounded (fromPrimePowers F) := by
  intro n hn
  unfold fromPrimePowers Finsupp.prod
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro p hp
    exact norm_nonneg _
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hk : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact hF p _ hprime hk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def mrtCompletePart (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (fun p k => f p ^ k)
noncomputable def Qaq (f : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else f (p ^ k) - f p * f (p ^ (k - 1))
noncomputable def mrtCorrection (f : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (Qaq f)
lemma QaZ (F : ℕ → ℕ → ℂ)
    (hF : ∀ p, F p 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fromPrimePowers F (p ^ k) = F p k := by
  unfold fromPrimePowers
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hF p)
lemma Qbc (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCompletePart f (p ^ k) = f p ^ k :=
  QaZ _ (fun _ => pow_zero _) hp k
lemma QcC (f : ℕ → ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mrtCompletePart f (m * n) = mrtCompletePart f m * mrtCompletePart f n := by
  unfold mrtCompletePart fromPrimePowers
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
lemma QaU (f : ℕ → ℂ) (hf : OneBounded f) :
    OneBounded (mrtCompletePart f) := by
  apply Qbz
  intro p k hp _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf p hp.pos)
@[simp] lemma QcG (f : ℕ → ℂ) (p : ℕ) :
    Qaq f p 0 = 1 := by
  simp [Qaq]
@[simp] lemma QcE (f : ℕ → ℂ) (h1 : f 1 = 1) (p : ℕ) :
    Qaq f p 1 = 0 := by
  simp [Qaq, h1]
lemma QcF (f : ℕ → ℂ) (p k : ℕ) :
    Qaq f p (k + 1) = f (p ^ (k + 1)) - f p * f (p ^ k) := by
  simp [Qaq]
lemma Qbe (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mrtCorrection f (p ^ k) = Qaq f p k :=
  QaZ _ (QcG f) hp k
lemma Qbd (f : ℕ → ℂ) (hf : OneBounded f)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖Qaq f p k‖ ≤ 2 := by
  rw [Qaq, if_neg hk.ne']
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hpow := hf (p ^ k) (pow_pos hp.pos k)
  have hprev := hf (p ^ (k - 1)) (pow_pos hp.pos (k - 1))
  have hmul := mul_le_mul (hf p hp.pos) hprev (norm_nonneg _) zero_le_one
  nlinarith
lemma Qdm (f : ℕ → ℂ) (h1 : f 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), f p ^ i * Qaq f p (k - i)) =
      f (p ^ k) := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, QcF,
      Nat.add_sub_add_right, pow_succ']
    simp only [mul_assoc]
    rw [← mul_sum, ih]
    ring
noncomputable def mrtArithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩
@[simp] lemma Qar (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    mrtArithmetic f n = f n := if_neg hn.ne'
lemma QaO (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) : (mrtArithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [h1], ?_⟩
  intro m n hm hn hcop
  simp only [Qar _ (Nat.pos_of_ne_zero hm),
    Qar _ (Nat.pos_of_ne_zero hn),
    Qar _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))]
  exact hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop
theorem Qdp (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) :
    mrtArithmetic (mrtCompletePart f) * mrtArithmetic (mrtCorrection f) =
      mrtArithmetic f := by
  have hc : (mrtArithmetic (mrtCompletePart f)).IsMultiplicative :=
    QaO _ (QaT _) (QaL _)
  have hh : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    QaO _ (QaT _) (QaL _)
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hc.mul hh)
    _ (QaO f hf h1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => mrtArithmetic (mrtCompletePart f) a * mrtArithmetic (mrtCorrection f) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), f p ^ i * Qaq f p (k - i) := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [Nat.pow_div hik hp.pos, Qar _ (pow_pos hp.pos i),
        Qar _ (pow_pos hp.pos (k - i)),
        Qbc f hp, Qbe f hp]
    _ = _ := by rw [Qdm f h1, Qar _ (pow_pos hp.pos k)]
theorem Qdq (f : ℕ → ℂ) (hf : Multiplicative f)
    (h1 : f 1 = 1) {n : ℕ} (hn : 0 < n) :
    f n = ∑ d ∈ n.divisors, mrtCorrection f d * mrtCompletePart f (n / d) := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (Qdp f hf h1)
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (mrtCorrection f) a * mrtArithmetic (mrtCompletePart f) b)] at he
  rw [Qar _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [Qar _ hd0, Qar _ hquot]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
theorem QdF (a : ℕ → ℝ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (ha : ∀ n, 0 ≤ a n)
    (hmul : ∀ {m n}, m.Coprime n → a (m * n) = a m * a n)
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => a (p ^ k)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime →
      (∑' k : ℕ, a (p ^ k)) ≤ Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ)))) :
    Summable a ∧
      (∑' n : ℕ, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hpseries : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact Real.summable_nat_rpow.mpr (by norm_num)
  have hprefix (N : ℕ) :
      (∑ n ∈ range N, a n) ≤ Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have hlocnorm : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖a (p ^ k)‖) := by
      intro p hp
      simpa only [Real.norm_eq_abs, abs_of_nonneg (ha _)] using hloc p hp
    obtain ⟨_, hprod⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum ha1 hmul hlocnorm N
    have hi := hasSum_subtype_iff_indicator.mp hprod
    have hsum : (∑ n ∈ range N, a n) =
        ∑ n ∈ range N, (Nat.smoothNumbers N).indicator a n := by
      apply sum_congr rfl
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0, ha0, Set.indicator_apply]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
          (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)) a).symm
    rw [hsum]
    calc
      _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, a (p ^ k) := by
        rw [← hi.tsum_eq]
        apply hi.summable.sum_le_tsum
        intro n _
        exact Set.indicator_nonneg (fun n _ => ha n) n
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (C * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        apply prod_le_prod
        · intro p _
          exact tsum_nonneg (fun _ => ha _)
        · intro p hp
          exact hbound p (Nat.prime_of_mem_primesBelow hp)
      _ = Real.exp (C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [mul_sum, Real.exp_sum]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hC
        exact hpseries.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨summable_of_sum_range_le ha hprefix, Real.tsum_le_of_sum_range_le ha hprefix⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical BigOperators
noncomputable def Qai (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (mrtCorrection f) n‖ * (n : ℝ) ^ (-(3 / 4 : ℝ))
noncomputable def QaD : ℝ :=
  2 / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
noncomputable def Qah : ℝ :=
  Real.exp (QaD * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)))
lemma QaP (f : ℕ → ℂ) (n : ℕ) :
    0 ≤ Qai f n := by
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
lemma QcJ (f : ℕ → ℂ) : Qai f 0 = 0 := by
  simp [Qai]
lemma QcI (f : ℕ → ℂ) : Qai f 1 = 1 := by
  simp [Qai, mrtCorrection, mrtArithmetic]
lemma QcH (f : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    Qai f (m * n) = Qai f m * Qai f n := by
  have hmult : (mrtArithmetic (mrtCorrection f)).IsMultiplicative :=
    QaO _ (QaT _) (QaL _)
  unfold Qai
  rw [hmult.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
lemma QaV (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Qai f (p ^ k) =
      ‖Qaq f p k‖ * ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
  unfold Qai
  rw [Qar _ (pow_pos hp.pos k), Qbe f hp,
    Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]
lemma QcD : 0 ≤ QaD := by
  have hlt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hlt.le)
lemma Qbi (f : ℕ → ℂ) (hf : OneBounded f)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => Qai f (p ^ k)) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp.one_lt) (by norm_num)
  apply Summable.of_nonneg_of_le (fun k => QaP f (p ^ k))
    (f := fun k => 2 * r ^ k)
  · intro k
    rw [QaV f hp]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 k)
    rcases k with _ | k
    · simp
    · exact Qbd f hf hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one hr0 hr1).mul_left 2
lemma Qc5 (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, Qai f (p ^ k)) ≤
      Real.exp (QaD * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  let rho : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrho : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrle : r ≤ rho := Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by exact_mod_cast hp.two_le) (by norm_num)
  have hr1 : r < 1 := hrle.trans_lt hrho
  have hsum := Qbi f hf hp
  have htail := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
  have ht : (∑' k : ℕ, Qai f (p ^ (k + 2))) ≤
      (2 * r ^ 2) * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
      (fun k => ?_) htail
    change Qai f (p ^ (k + 2)) ≤ _
    rw [QaV f hp, pow_add]
    have hb := Qbd f hf hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * (r ^ k * r ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hs : (∑' k : ℕ, Qai f (p ^ k)) ≤
      1 + (2 * r ^ 2) * (1 - r)⁻¹ := by
    calc
      _ = 1 + ∑' k : ℕ, Qai f (p ^ (k + 2)) := by
        simpa [sum_range_succ, QaV f hp,
          QcE f h1] using (hsum.sum_add_tsum_nat_add 2).symm
      _ ≤ _ := add_le_add le_rfl ht
  have hinv : (1 - r)⁻¹ ≤ (1 - rho)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hrho) (sub_le_sub_left hrle 1)
  have hsq : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    norm_num
  calc
    _ ≤ 1 + (2 * r ^ 2) * (1 - r)⁻¹ := hs
    _ ≤ 1 + (2 * r ^ 2) * (1 - rho)⁻¹ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 2 * r ^ 2 by positivity))
    _ = 1 + QaD * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hsq]
      unfold QaD
      dsimp [rho]
      ring
    _ ≤ _ := by
      simpa only [add_comm] using (Real.add_one_le_exp
        (QaD * (p : ℝ) ^ (-(3 / 2 : ℝ))))
theorem Qda (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1) :
    Summable (Qai f) ∧
      (∑' n : ℕ, Qai f n) ≤ Qah := by
  exact QdF _ (QcJ f)
    (QcI f) (QaP f)
    (QcH f) (fun _ hp => Qbi f hf hp)
    _ QcD
    (fun _ hp => Qc5 f hf h1 hp)
theorem mrt_correction_tail_bound (f : ℕ → ℂ) (hf : OneBounded f) (h1 : f 1 = 1)
    {W : ℕ} (hW : 0 < W) (S : Finset ℕ) (hS : ∀ n ∈ S, W ≤ n) :
    (∑ n ∈ S, ‖mrtCorrection f n‖ / (n : ℝ)) ≤
      Qah * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hsum := Qda f hf h1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  calc
    _ ≤ ∑ n ∈ S, Qai f n * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hn0 : 0 < n := hW.trans_le (hS n hn)
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
      have hid : ‖mrtCorrection f n‖ / (n : ℝ) =
          Qai f n * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        unfold Qai
        rw [Qar _ hn0, mul_assoc, ← Real.rpow_add hnr]
        norm_num
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hid]
      apply mul_le_mul_of_nonneg_left _ (QaP f n)
      exact Real.rpow_le_rpow_of_nonpos hWr (by exact_mod_cast hS n hn) (by norm_num)
    _ = (∑ n ∈ S, Qai f n) * (W : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hsum.1.sum_le_tsum S (fun n _ => QaP f n)).trans hsum.2)
      (Real.rpow_nonneg hWr.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
lemma QbA (f : ℕ → ℂ) (g : ℕ → ℂ) (N : ℕ) :
    squaredDistance (mrtCompletePart f) g N = squaredDistance f g N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  have hprime : p.Prime := (mem_filter.mp hp).2
  have he : mrtCompletePart f p = f p := by
    simpa using Qbc f hprime 1
  rw [he]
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
lemma QcB (P Q : ℝ) (hP : 0 < P) : mrtBandLower P Q 1 = P := by
  simp [mrtBandLower, Real.exp_log hP]
lemma QcS (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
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
lemma QcT (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (mrtBandUpper Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [mrtBandUpper, Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaj (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcV {Q : ℝ} (hQ : 1 ≤ Real.log Q)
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
theorem Qdn {Q B : ℝ} (hQ : 1 ≤ Real.log Q)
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
    (QcV hQ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).trans hJB⟩
  by_contra hh
  have hnext : Real.log (mrtBandUpper Q (J+1)) ≤ B := le_of_not_gt hh
  have hnextB : J+1 ≤ ⌊B⌋₊ := Nat.le_floor
    ((QcT Q (J+1) (by omega) hQ).trans hnext)
  have hnextmem : J+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnextB⟩,hnext⟩
  have hh' : J+1 ≤ J := le_max' S (J+1) hnextmem
  omega
lemma Qdv {P Q : ℝ}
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
theorem Qdo {P Q B K : ℝ}
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hB : Real.log Q ≤ B) (hK : K^3 ≤ B)
    (hfirst : K ≤ Real.log P ∨ Real.log (mrtBandUpper Q 2) ≤ B) :
    ∃ J : ℕ, 1 ≤ J ∧ K ≤ Real.log (mrtBandLower P Q J) ∧
      B < Real.log (mrtBandUpper Q (J+1)) ∧
      ∀ j ∈ Icc 1 J, Real.log (mrtBandUpper Q j) ≤ B := by
  obtain ⟨J,hJ,_,hnext,hall⟩ := Qdn hQ hB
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
    exact hK.trans (hnext.le.trans (Qdv hP hQ hJ2))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcN (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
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
lemma QcU (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((QcS P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (QcN P Q k (hi.trans hk) hP hPQ hlogP).le)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qae (a : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if a ∣ n then f (n / a) else 0
lemma Qbw (α : ℝ) (a m : ℕ) :
    Qac α (a * m) = Qac (a * α) m := by
  unfold Qac
  congr 1
  push_cast
  ring
lemma QdS (f : ℕ → ℂ) (a D v : ℕ)
    (ha : 0 < a) (α : ℝ) :
    Qaa (Qae a f) D α v =
      Qaa f ((v + D) / a - v / a) (a * α) ((v / a : ℕ) : ℝ) := by
  have hle : v / a ≤ (v + D) / a := Nat.div_le_div_right (Nat.le_add_right _ _)
  rw [Qau, Qau,
    Nat.add_sub_of_le hle]
  have hleft : (∑ n ∈ Icc (v + 1) (v + D),
      Qae a f n * Qac α n) =
      ∑ n ∈ (Icc (v + 1) (v + D)).filter (fun n => a ∣ n),
        f (n / a) * Qac α n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold Qae
    split_ifs <;> simp
  rw [hleft]
  symm
  apply sum_bij (fun m _ => a * m)
  · intro m hm
    obtain ⟨hm0, hm1⟩ := mem_Icc.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right a m⟩
    · have ht : v < a * m := by
        have hh := (Nat.div_lt_iff_lt_mul ha).mp (show v / a < m by omega)
        simpa only [Nat.mul_comm] using hh
      omega
    · have hh := (Nat.le_div_iff_mul_le ha).mp hm1
      simpa only [Nat.mul_comm] using hh
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left ha he
  · intro n hn
    obtain ⟨hnI, hd⟩ := mem_filter.mp hn
    obtain ⟨hn0, hn1⟩ := mem_Icc.mp hnI
    refine ⟨n / a, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn1⟩,
      Nat.mul_div_cancel' hd⟩
    have he : v < a * (n / a) := by rw [Nat.mul_div_cancel' hd]; omega
    have hh : v / a < n / a := (Nat.div_lt_iff_lt_mul ha).mpr (by
      simpa only [Nat.mul_comm] using he)
    omega
  · intro m _
    rw [Nat.mul_div_cancel_left _ ha, Qbw]
lemma QdR (a D v : ℕ) (_ha : 0 < a) :
    (v + D) / a - v / a = D / a ∨ (v + D) / a - v / a = D / a + 1 := by
  have hlo : v / a + D / a ≤ (v + D) / a := Nat.div_add_div_le_add_div
  have hhi := Nat.add_div_le_div_add_div_add_one v D a
  generalize (v + D) / a = t at *
  generalize v / a = u at *
  generalize D / a = w at *
  omega
lemma QdP (f : ℕ → ℂ) (hf : OneBounded f)
    (D v : ℕ) (α : ℝ) :
    ‖shortWindowSum f D α v‖ ≤ ‖shortWindowSum f (D + 1) α v‖ + 1 := by
  have he : shortWindowSum f (D + 1) α v = shortWindowSum f D α v +
      f (v + D + 1) * Qac α (D + 1) := by
    simp only [shortWindowSum, sum_range_succ]
  have hn : ‖f (v + D + 1) * Qac α (D + 1)‖ ≤ 1 := by
    rw [norm_mul, QaB, mul_one]
    exact hf _ (by omega)
  have ht := norm_sub_le (shortWindowSum f (D + 1) α v)
    (f (v + D + 1) * Qac α (D + 1))
  have ht' : ‖shortWindowSum f D α v‖ ≤
      ‖shortWindowSum f (D + 1) α v‖ +
        ‖f (v + D + 1) * Qac α (D + 1)‖ := by
    simpa only [he, add_sub_cancel_right] using ht
  linarith
lemma Qbs (f : ℕ → ℂ) (hf : OneBounded f)
    (a D v : ℕ) (ha : 0 < a) (α : ℝ) :
    ‖Qaa (Qae a f) D α v‖ ≤
      ‖shortWindowSum f (D / a + 1) (a * α) (v / a)‖ + 1 := by
  rw [QdS f a D v ha α,
    QaQ]
  rcases QdR a D v ha with he | he
  · rw [he]
    exact QdP f hf _ _ _
  · rw [he]
    exact le_add_of_nonneg_right zero_le_one
lemma Qbt (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (a Y : ℕ) (ha : 0 < a) :
    (∑ v ∈ range Y, F (v / a)) ≤
      (a : ℝ) * ∑ m ∈ range (Y / a + 1), F m := by
  have hb : (∑ v ∈ range Y, F (v / a)) ≤
      ∑ x ∈ range (Y / a + 1) ×ˢ range a, F x.1 := by
    apply sum_le_sum_of_injOn (fun v => (v / a, v % a))
    · intro v _ w _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      nlinarith [Nat.div_add_mod v a, Nat.div_add_mod w a]
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (by
        have hh : v / a ≤ Y / a := Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hv))
        exact Nat.lt_succ_of_le hh),
        mem_range.mpr (Nat.mod_lt _ ha)⟩
    · intro v _
      exact le_rfl
    · intro x _ _
      exact hF x.1
  apply hb.trans_eq
  rw [sum_product]
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdU (f g : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    shortWindowSum (fun n => f n - g n) D α v =
      shortWindowSum f D α v - shortWindowSum g D α v := by
  simp only [shortWindowSum, sub_mul, sum_sub_distrib]
lemma QdO (f : ℕ → ℂ) (D v : ℕ) (α : ℝ) :
    ‖shortWindowSum f D α v‖ ≤ ∑ m ∈ range D, ‖f (v + m + 1)‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, QaB, mul_one, le_refl]
lemma QdY (f g : ℕ → ℂ) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) (hfg : ∀ n, 0 < n → ‖f n - g n‖ ≤ e n)
    (D Y : ℕ) (α : ℝ) :
    (∑ v ∈ range Y, ‖shortWindowSum f D α v - shortWindowSum g D α v‖) ≤
      (D : ℝ) * ∑ n ∈ range (Y + D), e (n + 1) := by
  calc
    _ ≤ ∑ v ∈ range Y, ∑ m ∈ range D, e (v + m + 1) := by
      apply sum_le_sum
      intro v _
      rw [← QdU]
      exact (QdO _ _ _ _).trans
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
open Finset MeasureTheory
open scoped Classical
lemma Qa0 (F : ℕ → ℂ) (A N H : ℕ) (α : ℝ) :
    (∫ x in (A:ℝ)..(A+N:ℕ), ‖Qaa F H α x‖) =
      ∑ v ∈ range N, ‖Qaa F H α (A+v:ℕ)‖ := by
  symm
  calc
    _ = ∑ v ∈ range N, ∫ x in (A+v:ℕ)..(A+v+1:ℕ),
        ‖Qaa F H α x‖ := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Qa1 F H α (A+v)).symm
    _ = _ := by
      simpa only [Nat.add_zero, Nat.add_assoc] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => ((A+n:ℕ):ℝ)) (n := N)
          (fun v _ => by simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using
            shortExponentialSum_unit_integrable F H α (A+v)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma QbH (F : ℕ → ℂ) (A N H : ℕ) (α : ℝ) :
    (∫ x in (A:ℝ)..(A+N:ℕ), ‖Qaa F H α x‖^2) =
      ∑ v ∈ range N, ‖Qaa F H α (A+v:ℕ)‖^2 := by
  have hi (v : ℕ) : IntervalIntegrable (fun x => ‖Qaa F H α x‖^2)
      volume (v:ℝ) (v+1) := by
    apply (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => ‖Qaa F H α v‖^2) volume (v:ℝ) (v+1)).congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le (by linarith : (v:ℝ) ≤ v+1)] at hx
    dsimp only
    rw [QaR F H α v ⟨hx.1.le, hx.2⟩]
  have he (v : ℕ) : (∫ x in (v:ℝ)..(v+1), ‖Qaa F H α x‖^2) =
      ‖Qaa F H α v‖^2 := by
    calc
      _ = ∫ _x in (v:ℝ)..(v+1), ‖Qaa F H α v‖^2 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        dsimp only
        rw [QaR F H α v ⟨hx.1.le, hx.2⟩]
      _ = _ := by simp
  symm
  calc
    _ = ∑ v ∈ range N, ∫ x in (A+v:ℕ)..(A+v+1:ℕ),
        ‖Qaa F H α x‖^2 := by
      apply sum_congr rfl
      intro v _
      simpa only [Nat.cast_add, Nat.cast_one] using (he (A+v)).symm
    _ = _ := by
      simpa only [Nat.add_zero, Nat.add_assoc] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun n : ℕ => ((A+n:ℕ):ℝ)) (n := N)
          (fun v _ => by simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_assoc] using hi (A+v)))
lemma QbF (F : ℕ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) (α : ℝ) :
    ((∫ x in (N:ℝ)..(2*N), ‖Qaa F H α x‖) / ((N:ℝ)*H))^2 ≤
      (∫ x in (N:ℝ)..(2*N), ‖Qaa F H α x‖^2) / ((N:ℝ)*(H:ℝ)^2) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hs := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun v => ‖Qaa F H α (N+v:ℕ)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  have he : (2*(N:ℝ)) = ((N+N:ℕ):ℝ) := by push_cast; ring
  rw [he, Qa0, QbH]
  calc
    _ = (∑ v ∈ range N, ‖Qaa F H α (N+v:ℕ)‖)^2 /
        ((N:ℝ)^2*(H:ℝ)^2) := by rw [div_pow, mul_pow]
    _ ≤ ((N:ℝ)*(∑ v ∈ range N, ‖Qaa F H α (N+v:ℕ)‖^2)) /
        ((N:ℝ)^2*(H:ℝ)^2) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open scoped ComplexConjugate
open Filter
noncomputable def QaK {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q * r) :=
  χ.changeLevel (Nat.dvd_mul_right q r) * ψ.changeLevel (Nat.dvd_mul_left r q)
def QaG {q : ℕ} (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ q :=
  χ.ringHomComp (starRingEnd ℂ)
@[simp] lemma QaY {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    QaG χ n = conj (χ n) := rfl
lemma QdQ {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    QaK χ ψ (n : ZMod (q * r)) = χ (n : ZMod q) * ψ (n : ZMod r) := by
  unfold QaK
  simp only [MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases hcop : n.Coprime (q * r)
  · have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (Nat.dvd_mul_right q r) hcop.isCoprime
    have hψ := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ
      (Nat.dvd_mul_left r q) hcop.isCoprime
    simpa only [Int.cast_natCast] using congrArg₂ (· * ·) hχ hψ
  · have hunit : ¬IsUnit (n : ZMod (q * r)) := by
      simpa only [ZMod.isUnit_iff_coprime] using hcop
    rw [MulChar.map_nonunit _ hunit, zero_mul]
    by_cases hnq : n.Coprime q
    · have hnr : ¬n.Coprime r := by
        intro hnr
        exact hcop (hnq.mul_right hnr)
      have hunitr : ¬IsUnit (n : ZMod r) := by
        simpa only [ZMod.isUnit_iff_coprime] using hnr
      rw [MulChar.map_nonunit ψ hunitr, mul_zero]
    · have hunitq : ¬IsUnit (n : ZMod q) := by
        simpa only [ZMod.isUnit_iff_coprime] using hnq
      rw [MulChar.map_nonunit χ hunitq, zero_mul]
noncomputable def Qaf {q : ℕ} (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := f n * χ (n : ZMod q)
lemma Qbx {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (t : ℝ) (n : ℕ) :
    characterTwist (QaK χ ψ) t n =
      characterTwist χ t n * ψ (n : ZMod r) := by
  unfold characterTwist
  rw [QdQ]
  ring
lemma QdX {q r : ℕ} (f : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ r) (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    squaredDistance (TPC.Qaf f ψ) (characterTwist χ t) N =
      squaredDistance f (characterTwist (QaK χ (QaG ψ)) t) N := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro p hp
  rw [Qbx]
  simp only [TPC.Qaf, map_mul, QaY, Complex.conj_conj]
  congr 2
  congr 1
  ring
lemma QaS.Qaf {r : ℕ} {f : ℕ → ℂ}
    (hf : QaS f) (ψ : DirichletCharacter ℂ r) (hr : 0 < r) :
    QaS (TPC.Qaf f ψ) := by
  intro q hq χ K
  filter_upwards [hf (q * r) (Nat.mul_pos hq hr)
    (QaK χ (QaG ψ)) K] with N hN
  intro t ht
  rw [QdX]
  exact hN t ht
lemma OneBounded.Qaf {q : ℕ} {f : ℕ → ℂ}
    (hf : OneBounded f) (χ : DirichletCharacter ℂ q) : OneBounded (TPC.Qaf f χ) := by
  intro n hn
  unfold TPC.Qaf
  rw [norm_mul]
  exact (mul_le_mul (hf n hn) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
    (by norm_num)
lemma Multiplicative.Qaf {q : ℕ} {f : ℕ → ℂ}
    (hf : Multiplicative f) (χ : DirichletCharacter ℂ q) :
    Multiplicative (TPC.Qaf f χ) := by
  intro m n hm hn hcop
  simp only [TPC.Qaf, hf m n hm hn hcop, Nat.cast_mul, map_mul]
  ring
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def dilate (a : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  if a ∣ m then f (m / a) else 0
end TPC
end OAI
namespace OAI
open scoped BigOperators ComplexConjugate
namespace TPC
noncomputable def QaJ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q)
lemma Qby {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  rw [show conj (χ a) = χ⁻¹ a from MulChar.star_apply' χ a, MulChar.inv_apply]
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
lemma Qco {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    {d : ℕ} (hd : 0 < d) (havoid : mrtPrimeAvoids (J.biUnion P) d)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    Qad J P F n * dilate d (QaJ χ) n =
      F d * Qae d (Qad J P (Qaf F χ)) n := by
  by_cases hdn : d ∣ n
  · have hm : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
    have he : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    have ht := Qbg J P hP havoid (n / d)
    simp only [dilate, Qae, if_pos hdn, QaJ]
    unfold Qad Qaf
    rw [he] at ⊢
    rw [Nat.mul_div_cancel_left _ hd, ht, hF d (n / d) hd hm]
    split_ifs <;> simp [mul_assoc]
  · simp [dilate, Qae, hdn]
lemma QbZ (F : ℕ → ℂ) (hF : OneBounded F)
    (d X H : ℕ) (hd : 0 < d) :
    (∑ v ∈ range X, ‖Qaa (Qae d F) H 0 v‖) ≤
      (d : ℝ) * Qab F (X / d + 1) (H / d + 1) 0 + X := by
  calc
    _ ≤ ∑ v ∈ range X, (‖shortWindowSum F (H / d + 1) 0 (v / d)‖ + 1) := by
      apply sum_le_sum
      intro v _
      simpa using Qbs F hF d H v hd 0
    _ = (∑ v ∈ range X, ‖shortWindowSum F (H / d + 1) 0 (v / d)‖) + X := by
      rw [sum_add_distrib]
      simp
    _ ≤ (d : ℝ) * (∑ m ∈ range (X / d + 1),
        ‖shortWindowSum F (H / d + 1) 0 m‖) + X :=
      add_le_add (Qbt _ (fun _ => norm_nonneg _) d X hd) le_rfl
    _ = _ := by
      rw [Qas]
      simp_rw [QaQ]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa7 (q d n : ℕ) (hq : 0 < q)
    (hdq : d∣q) (hdn : d∣n) :
    IsUnit ((n/d:ℕ) : ZMod (q/d)) ↔ n.gcd q=d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have hquot : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  let : NeZero (q/d) := ⟨hquot.ne'⟩
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hc
    have he : n.gcd q=d*((n/d).gcd (q/d)) := by
      conv_lhs => rw [←Nat.mul_div_cancel' hdn,←Nat.mul_div_cancel' hdq]
      exact Nat.gcd_mul_left d (n/d) (q/d)
    simpa only [hc.gcd_eq_one,mul_one] using he
  · intro he
    have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hq)
    rwa [he] at hc
lemma Qb9 (q n : ℕ) (hq : 0 < q) (r : ℤ) :
    Qac ((r:ℝ)/((q/n.gcd q:ℕ):ℝ)) (n/n.gcd q) =
      Qac ((r:ℝ)/q) n := by
  have hd : 0 < n.gcd q := Nat.gcd_pos_of_pos_right n hq
  have hd0 : (n.gcd q:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hncast : ((n/n.gcd q:ℕ):ℝ)=(n:ℝ)/(n.gcd q:ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_left n q) hd0
  have hqcast : ((q/n.gcd q:ℕ):ℝ)=(q:ℝ)/(n.gcd q:ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_right n q) hd0
  unfold Qac
  rw [hncast,hqcast]
  congr 2
  field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qb2 (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, (d:ℝ)⁻¹) ≤ 1+Real.log q := by
  have hs : q.divisors ⊆ Icc 1 q := by
    intro d hd
    have hdq := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdq hq,Nat.le_of_dvd hq hdq⟩
  calc
    _  ≤  ∑ d ∈ Icc 1 q, (d:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic q:ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _  ≤  _ := harmonic_le_one_add_log q
lemma Qb4 (q : ℕ) (hq : 0 < q) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ d ∈ q.divisors, Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+B))  ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*B) := by
  calc
    _  ≤  ∑ d ∈ q.divisors, Real.sqrt (q:ℝ)*(A/(d:ℝ)+B) := by
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.div_le_self q d
    _ = Real.sqrt (q:ℝ)*(A*(∑ d ∈ q.divisors,(d:ℝ)⁻¹)+(q.divisors.card:ℝ)*B) := by
      rw [mul_sum]
      simp only [div_eq_mul_inv,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    _  ≤  _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply add_le_add
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (Qb2 q hq) hA
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self q) hB
lemma Qa3 {W : ℝ} (hW : 1 ≤ W) :
    1+Real.log W ≤ 101*W^(1/100:ℝ) := by
  have hp : 1 ≤ W^(1/100:ℝ) := Real.one_le_rpow hW (by norm_num)
  have hl := Real.log_le_rpow_div (show 0 ≤ W by linarith) (show (0:ℝ) < 1/100 by norm_num)
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc4 (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) :
    F n = ∑ d ∈ Icc 1 B,
      mrtCorrection F d*Qae d (mrtCompletePart F) n := by
  rw [Qdq F hF hF1 hn]
  have hsub : n.divisors ⊆ Icc 1 B := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hn,(Nat.le_of_dvd hn hdvd).trans hnB⟩
  calc
    _ = ∑ d ∈ n.divisors, mrtCorrection F d*Qae d (mrtCompletePart F) n := by
      apply sum_congr rfl
      intro d hd
      simp only [Qae,(Nat.mem_divisors.mp hd).1,ite_true]
    _ = _ := sum_subset hsub (by
      intro d _ hd
      have hnot : ¬d ∣ n := fun h => hd (Nat.mem_divisors.mpr ⟨h,hn.ne'⟩)
      simp only [Qae,hnot,ite_false,mul_zero])
lemma Qdj (d B : ℕ) (hd : 0 < d) :
    (∑ n ∈ range B, if d ∣ n+1 then (1:ℝ) else 0) = (B/d:ℕ) := by
  have he : (∑ n ∈ range B, if d ∣ n+1 then (1:ℝ) else 0) =
      ∑ n ∈ Icc 1 B, if d ∣ n then (1:ℝ) else 0 := by
    apply sum_bij (fun n _ => n+1)
    · intro n hn
      exact mem_Icc.mpr ⟨by omega,by have hh := mem_range.mp hn; omega⟩
    · intro n _ m _ hnm
      omega
    · intro n hn
      obtain ⟨hn1,hnB⟩ := mem_Icc.mp hn
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro n _
      rfl
  rw [he,← sum_filter]
  calc
    _ = ∑ _m ∈ Icc 1 (B/d), (1:ℝ) := by
      symm
      apply sum_bij (fun m _ => d*m)
      · intro m hm
        obtain ⟨hm1,hmB⟩ := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm1,
          by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmB⟩,
          dvd_mul_right d m⟩
      · intro m _ n _ hmn
        exact Nat.eq_of_mul_eq_mul_left hd hmn
      · intro n hn
        obtain ⟨hnI,hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn1,hnB⟩ := mem_Icc.mp hnI
        exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdiv) hd,
          Nat.div_le_div_right hnB⟩,Nat.mul_div_cancel' hdiv⟩
      · intro _ _
        rfl
    _ = _ := by simp
lemma Qdk (G : ℕ → ℂ) (hG : OneBounded G)
    (d X H : ℕ) (hd : 0 < d) (α : ℝ) :
    Qab (Qae d G) X H α ≤ (H:ℝ)*( (X+H)/d:ℕ) := by
  have hpoint (n : ℕ) (hn : 0 < n) :
      ‖Qae d G n-(0:ℂ)‖ ≤ if d ∣ n then (1:ℝ) else 0 := by
    by_cases hdn : d ∣ n
    · simpa only [Qae,hdn,ite_true,sub_zero] using
        hG (n/d) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd)
    · simp only [Qae,hdn,ite_false,sub_self,norm_zero,le_refl]
  have hz (v : ℕ) : shortWindowSum (fun _ => (0:ℂ)) H α v = 0 := by
    simp only [shortWindowSum,zero_mul,sum_const_zero]
  have he := QdY (Qae d G) (fun _ => (0:ℂ))
    (fun n => if d ∣ n then (1:ℝ) else 0) (fun _ => by split_ifs <;> positivity)
    hpoint H X α
  rw [Qdj d (X+H) hd] at he
  simpa only [Qas,QaQ,hz,sub_zero] using he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qan {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (d n : ℕ) : ℂ :=
  if mrtTypical J P (d*n) then mrtCompletePart F n else 0
lemma Qc6 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (d n : ℕ) :
    Qae d (Qan J P F d) n =
      if mrtTypical J P n then Qae d (mrtCompletePart F) n else 0 := by
  unfold Qae Qan
  by_cases hd : d ∣ n
  · simp only [hd,ite_true,Nat.mul_div_cancel' hd]
  · simp only [hd,ite_false,ite_self]
lemma Qc8 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F) (d : ℕ) :
    OneBounded (Qan J P F d) := by
  intro n hn
  unfold Qan
  split_ifs
  · exact QaU F hF n hn
  · simp
lemma Qc7 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) {d : ℕ} (hd : mrtPrimeAvoids (J.biUnion P) d) :
    Qan J P F d = Qad J P (mrtCompletePart F) := by
  funext n
  unfold Qan Qad
  rw [Qbg J P hP hd n]
lemma Qdb {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) :
    Qad J P F n = ∑ d ∈ Icc 1 B, mrtCorrection F d*
      Qae d (Qan J P F d) n := by
  simp only [Qc6]
  unfold Qad
  by_cases ht : mrtTypical J P n
  · simpa only [ht,ite_true] using Qc4 F hF hF1 hn hnB
  · simp only [ht,ite_false,mul_zero,sum_const_zero]
theorem Qdf {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    (H v B : ℕ) (hv : v+H ≤ B) (α : ℝ) :
    Qaa (Qad J P F) H α (v:ℕ) =
      ∑ d ∈ Icc 1 B, mrtCorrection F d*
        Qaa (Qae d (Qan J P F d))
          H α (v:ℕ) := by
  simp only [Qau]
  calc
    _ = ∑ n ∈ Icc (v+1) (v+H),
        (∑ d ∈ Icc 1 B, mrtCorrection F d*
          Qae d (Qan J P F d) n)*Qac α n := by
      apply sum_congr rfl
      intro n hn
      rw [Qdb J P F hF hF1
        (by have hh := (mem_Icc.mp hn).1; omega) ((mem_Icc.mp hn).2.trans hv)]
    _ = _ := by
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
lemma Qdc {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : Multiplicative F) (hF1 : F 1=1)
    (X H : ℕ) (α : ℝ) :
    Qab (Qad J P F) X H α ≤
      ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        Qab
          (Qae d (Qan J P F d)) X H α := by
  simp only [Qas]
  calc
    _ ≤ ∑ v ∈ range X, ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        ‖Qaa (Qae d (Qan J P F d))
          H α (v:ℕ)‖ := by
      apply sum_le_sum
      intro v hv
      rw [Qdf J P F hF hF1 H v (X+H)
        (by have hh := mem_range.mp hv; omega) α]
      simpa only [norm_mul] using norm_sum_le (Icc 1 (X+H))
        (fun d => mrtCorrection F d*Qaa
          (Qae d (Qan J P F d)) H α (v:ℕ))
    _ = _ := by rw [sum_comm]; simp only [mul_sum]
theorem Qdg {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1=1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (havoid : ∀ d : ℕ, 0 < d → d ≤ W → mrtPrimeAvoids (J.biUnion P) d)
    (α : ℝ) :
    Qab (Qad J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        Qab
          (Qae d (Qad J P (mrtCompletePart F))) X H α) +
      2*Qah*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
  let U := (Icc 1 (X+H)).filter (fun d => ¬d ≤ W)
  have htail : (∑ d ∈ U, ‖mrtCorrection F d‖*
      Qab (Qae d (Qan J P F d)) X H α) ≤
      2*Qah*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
    have hm := mrt_correction_tail_bound F hFb hF1 hW U
      (fun d hd => by have hh := (mem_filter.mp hd).2; omega)
    calc
      _ ≤ (H:ℝ)*(X+H)*(∑ d ∈ U, ‖mrtCorrection F d‖/(d:ℝ)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hi := Qdk (Qan J P F d)
          (Qc8 J P F hFb d) d X H hd0 α
        calc
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H)/d:ℕ)) :=
            mul_le_mul_of_nonneg_left hi (norm_nonneg _)
          _ ≤ ‖mrtCorrection F d‖*((H:ℝ)*((X+H:ℕ):ℝ)/(d:ℝ)) := by
            have hh₀ : (((X+H)/d:ℕ):ℝ) ≤ ((X+H:ℕ):ℝ)/(d:ℝ) := Nat.cast_div_le
            have hh : (H:ℝ)*((X+H)/d:ℕ) ≤ (H:ℝ)*(((X+H:ℕ):ℝ)/(d:ℝ)) :=
              mul_le_mul_of_nonneg_left hh₀ (Nat.cast_nonneg H)
            simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (norm_nonneg (mrtCorrection F d))
          _ = _ := by push_cast; ring
      _ ≤ (H:ℝ)*(X+H)*(Qah*(W:ℝ)^(-(1/4:ℝ))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        have hHXr : (H:ℝ) ≤ X := by exact_mod_cast hHX
        have hC : 0 ≤ Qah*(W:ℝ)^(-(1/4:ℝ)) := by
          unfold Qah
          positivity
        have hh := mul_le_mul_of_nonneg_right hHXr (mul_nonneg (Nat.cast_nonneg H) hC)
        nlinarith
  have hsmall : (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
      Qab (Qae d (Qan J P F d)) X H α) =
      ∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        Qab
          (Qae d (Qad J P (mrtCompletePart F))) X H α := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hdI,hdW⟩ := mem_filter.mp hd
    rw [Qc7 J P hP F (havoid d (mem_Icc.mp hdI).1 hdW)]
  calc
    _ ≤ ∑ d ∈ Icc 1 (X+H), ‖mrtCorrection F d‖*
        Qab (Qae d (Qan J P F d)) X H α :=
      Qdc J P F hF hF1 X H α
    _ = _ + ∑ d ∈ U, ‖mrtCorrection F d‖*
        Qab (Qae d (Qan J P F d)) X H α :=
      (sum_filter_add_sum_filter_not _ (fun d => d ≤ W) _).symm
    _ ≤ _ := by rw [hsmall]; exact add_le_add le_rfl htail
theorem Qdh {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1=1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α : ℝ) :
    Qab (Qad J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X+H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖*
        Qab
          (Qae d (Qad J P (mrtCompletePart F))) X H α) +
      2*Qah*X*H*(W:ℝ)^(-(1/4:ℝ)) := by
  apply Qdg J P hP F hF hFb hF1 X H W hW hHX _ α
  intro d hd hdW
  apply Qbf _ hd
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  exact hdW.trans_lt (hlarge j hj p hp)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdi (G : ℕ → ℂ) (hG : OneBounded G)
    (d X H : ℕ) (hd : 0 < d) (α : ℝ) :
    Qab (Qae d G) X H α ≤
      (d : ℝ) * Qab G (X / d + 1) (H / d + 1) (d * α) + X := by
  rw [Qas]
  calc
    _ ≤ ∑ v ∈ range X, (‖shortWindowSum G (H / d + 1) (d * α) (v / d)‖ + 1) := by
      apply sum_le_sum
      intro v _
      exact Qbs G hG d H v hd α
    _ = (∑ v ∈ range X, ‖shortWindowSum G (H / d + 1) (d * α) (v / d)‖) + X := by
      rw [sum_add_distrib]
      simp
    _ ≤ (d : ℝ) * (∑ m ∈ range (X / d + 1),
        ‖shortWindowSum G (H / d + 1) (d * α) m‖) + X :=
      add_le_add (Qbt _ (fun _ => norm_nonneg _) d X hd) le_rfl
    _ = _ := by
      rw [Qas]
      simp_rw [QaQ]
theorem Qde {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1 = 1)
    (X H W : ℕ) (hW : 0 < W) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α : ℝ) :
    Qab (Qad J P F) X H α ≤
      (∑ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖ *
        ((d : ℝ) * Qab (Qad J P (mrtCompletePart F))
          (X / d + 1) (H / d + 1) (d * α) + X)) +
      2 * Qah * X * H * (W : ℝ) ^ (-(1 / 4 : ℝ)) := by
  apply (Qdh J P hP F hF hFb hF1
    X H W hW hHX hlarge α).trans
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left
    (Qdi (Qad J P (mrtCompletePart F))
      (QaE J P _ (QaU F hFb))
      d X H (mem_Icc.mp (mem_filter.mp hd).1).1 α) (norm_nonneg _)
lemma QaI {d A : ℕ} (hd : 0 < d) (hdA : d ≤ A) :
    ((A / d + 1 : ℕ) : ℝ) ≤ 2 * ((A : ℝ) / d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio : (1 : ℝ) ≤ (A : ℝ) / d :=
    (le_div_iff₀ hdr).mpr (by simpa only [one_mul] using (show (d : ℝ) ≤ A by exact_mod_cast hdA))
  have hdiv : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := Nat.cast_div_le
  simp only [Nat.cast_add, Nat.cast_one]
  linarith
lemma QdD (F G : ℕ → ℂ)
    (hFb : OneBounded F) (hF1 : F 1 = 1) (X H W : ℕ)
    (hWH : W ≤ H) (hHX : H ≤ X) (α ε : ℝ) (hε : 0 ≤ ε)
    (hmean : ∀ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W),
      Qab G (X / d + 1) (H / d + 1) (d * α) ≤
        ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ)) :
    (∑ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W), ‖mrtCorrection F d‖ *
      ((d : ℝ) * Qab G (X / d + 1) (H / d + 1) (d * α) + X)) ≤
      Qah * ((4 * ε * X * H) + (W : ℝ) * X) := by
  let S := (Icc 1 (X + H)).filter (fun d => d ≤ W)
  have hmass : (∑ d ∈ S, ‖mrtCorrection F d‖ / (d : ℝ)) ≤ Qah := by
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using
      mrt_correction_tail_bound F hFb hF1 (W := 1) (by omega) S
        (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
  have hsum : (∑ d ∈ S, ‖mrtCorrection F d‖ *
      ((d : ℝ) * Qab G (X / d + 1) (H / d + 1) (d * α) + X)) ≤
      ((4 * ε * X * H) + (W : ℝ) * X) *
        (∑ d ∈ S, ‖mrtCorrection F d‖ / (d : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdI, hdW⟩ := mem_filter.mp hd
    have hd0 : 0 < d := (mem_Icc.mp hdI).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have hdH : d ≤ H := hdW.trans hWH
    have hdX : d ≤ X := hdH.trans hHX
    have hx := QaI hd0 hdX
    have hh := QaI hd0 hdH
    have hprod : ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ) ≤
        ε * (2 * ((X : ℝ) / d)) * (2 * ((H : ℝ) / d)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hx hε
      · exact hh
      · positivity
      · positivity
    have hi : (d : ℝ) * Qab G
        (X / d + 1) (H / d + 1) (d * α) ≤ (4 * ε * X * H) / d := by
      calc
        _ ≤ (d : ℝ) * (ε * (2 * ((X : ℝ) / d)) * (2 * ((H : ℝ) / d))) :=
          mul_le_mul_of_nonneg_left ((hmean d hd).trans hprod) hdr.le
        _ = _ := by field_simp; ring
    have he : (X : ℝ) ≤ ((W : ℝ) * X) / d := by
      apply (le_div_iff₀ hdr).mpr
      have hdWr : (d : ℝ) ≤ W := by exact_mod_cast hdW
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdWr (Nat.cast_nonneg X)
    calc
      _ ≤ ‖mrtCorrection F d‖ * ((4 * ε * X * H) / d + ((W : ℝ) * X) / d) :=
        mul_le_mul_of_nonneg_left (add_le_add hi he) (norm_nonneg _)
      _ = _ := by ring
  apply hsum.trans
  calc
    _ ≤ ((4 * ε * X * H) + (W : ℝ) * X) * Qah :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := mul_comm _ _
theorem Qdd {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F) (hF1 : F 1 = 1)
    (X H W : ℕ) (hW : 0 < W) (hWH : W ≤ H) (hHX : H ≤ X)
    (hlarge : ∀ j ∈ J, ∀ p ∈ P j, W < p) (α ε : ℝ) (hε : 0 ≤ ε)
    (hmean : ∀ d ∈ (Icc 1 (X + H)).filter (fun d => d ≤ W),
      Qab (Qad J P (mrtCompletePart F))
        (X / d + 1) (H / d + 1) (d * α) ≤ ε * (X / d + 1 : ℕ) * (H / d + 1 : ℕ)) :
    Qab (Qad J P F) X H α ≤
      Qah * X * H *
        (4 * ε + (W : ℝ) / H + 2 * (W : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hs := QdD F
    (Qad J P (mrtCompletePart F)) hFb hF1
    X H W hWH hHX α ε hε hmean
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (hW.trans_le hWH).ne'
  calc
    _ ≤ _ := Qde J P hP F hF hFb hF1
      X H W hW hHX hlarge α
    _ ≤ Qah * ((4 * ε * X * H) + (W : ℝ) * X) +
        2 * Qah * X * H * (W : ℝ) ^ (-(1 / 4 : ℝ)) :=
      add_le_add hs le_rfl
    _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qak (W : ℝ) : ℕ := ⌊W ^ (5 : ℕ)⌋₊
lemma Qc3 {W : ℝ} (hW : 0 ≤ W) :
    (W ^ (5 : ℕ)) ^ (-(1 / 4 : ℝ)) = W ^ (-(5 / 4 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hW]
  norm_num
lemma Qc2 {W H : ℝ} (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H) :
    W ^ (5 : ℕ) / H ≤ W ^ (-(5 / 4 : ℝ)) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (pow_pos hW0 250).trans_le hH
  apply (div_le_iff₀ hH0).mpr
  calc
    W ^ (5 : ℕ) = W ^ (-(5 / 4 : ℝ)) * W ^ (25 / 4 : ℝ) := by
      rw [← Real.rpow_add hW0]
      norm_num
    _ ≤ W ^ (-(5 / 4 : ℝ)) * W ^ (250 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hW0.le _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg hW0.le _)
lemma QaF {W : ℝ} (hW : 2 ≤ W) :
    1 ≤ Qak W ∧
      W ^ (5 : ℕ) / 2 ≤ (Qak W : ℝ) ∧
      (Qak W : ℝ) ≤ W ^ (5 : ℕ) := by
  have hW1 : 1 ≤ W := by linarith
  have hpow : 2 ≤ W ^ (5 : ℕ) :=
    hW.trans (le_self_pow₀ hW1 (by norm_num : (5 : ℕ) ≠ 0))
  have hlt := Nat.lt_floor_add_one (W ^ (5 : ℕ))
  refine ⟨?_, ?_, Nat.floor_le (pow_nonneg (by linarith) _)⟩
  · exact (Nat.one_le_floor_iff _).mpr (by linarith)
  · change W ^ (5 : ℕ) / 2 ≤ (⌊W ^ (5 : ℕ)⌋₊ : ℝ)
    linarith
lemma Qc1 {W : ℝ} (hW : 2 ≤ W) :
    (Qak W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * W ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨_, hlo, _⟩ := QaF hW
  have hW0 : 0 < W := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ ≤ (W ^ (5 : ℕ) / 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = W ^ (-(5 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow (pow_nonneg hW0.le _) (by norm_num), Qc3 hW0.le]
    _ ≤ _ := by
      apply (div_le_iff₀ htwo).mpr
      nlinarith [Real.rpow_nonneg hW0.le (-(5 / 4 : ℝ))]
lemma Qc0 {W : ℝ} {H : ℕ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    0 < Qak W ∧ Qak W ≤ H ∧
      (Qak W : ℝ) / H ≤ W ^ (-(5 / 4 : ℝ)) ∧
      (Qak W : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * W ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨hpos, _, hupper⟩ := QaF hW
  have hW1 : 1 ≤ W := by linarith
  have hpow : W ^ (5 : ℕ) ≤ W ^ (250 : ℕ) :=
    pow_le_pow_right₀ hW1 (by norm_num)
  have hH0 : (0 : ℝ) < H := (pow_pos (by linarith : 0 < W) 250).trans_le hH
  refine ⟨by omega, ?_, ?_, Qc1 hW⟩
  · exact_mod_cast hupper.trans (hpow.trans hH)
  · exact (div_le_div_of_nonneg_right hupper hH0.le).trans (Qc2 hW1 hH)
lemma Qc9 {W H : ℝ} {h d : ℕ}
    (hW : 0 < W) (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    H / W ^ (7 : ℕ) ≤ (h / d + 1 : ℕ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hquot : (h : ℝ) / d < (h / d + 1 : ℕ) := by
    apply (div_lt_iff₀ hdr).mpr
    have ht : (h : ℝ) < (d : ℝ) * (h / d + 1 : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ h hd
    simpa only [mul_comm] using ht
  calc
    H / W ^ (7 : ℕ) = (H / W ^ (2 : ℕ)) / W ^ (5 : ℕ) := by
      rw [div_div, ← pow_add]
    _ ≤ (h : ℝ) / W ^ (5 : ℕ) := div_le_div_of_nonneg_right hh (pow_nonneg hW.le _)
    _ ≤ (h : ℝ) / d := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdr hdW
    _ ≤ _ := hquot.le
lemma Qbj {W H : ℝ} {h d : ℕ}
    (hW : 1 ≤ W) (hH : W ^ (250 : ℕ) ≤ H)
    (hd : 0 < d) (hdW : (d : ℝ) ≤ W ^ (5 : ℕ))
    (hh : H / W ^ (2 : ℕ) ≤ (h : ℝ)) :
    W ^ (243 : ℕ) ≤ (h / d + 1 : ℕ) := by
  have hW0 : 0 < W := by linarith
  calc
    W ^ (243 : ℕ) = W ^ (250 : ℕ) / W ^ (7 : ℕ) := by
      rw [show (250 : ℕ) = 243 + 7 by decide, pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H / W ^ (7 : ℕ) := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := Qc9 hW0 hd hdW hh
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qbo {W : ℝ} (hW : 0 < W) :
    Real.sqrt W * W ^ (1 / 100 : ℝ) = W ^ (51 / 100 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hW]
  norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def Qat (L H M : ℝ) : ℝ :=
  min ((Real.log H)^5) (min (L^(1/125:ℝ)) (Real.exp (M/3)))
lemma Qa4 {L H M : ℝ} (hL : 1 ≤ L)
    (hH : 1 ≤ Real.log H) (hM : 0 ≤ M) :
    1 ≤ Qat L H M ∧
      Qat L H M ≤ (Real.log H)^5 ∧
      Qat L H M ≤ L^(1/125:ℝ) ∧
      Qat L H M ≤ Real.exp (M/3) := by
  exact ⟨le_min (one_le_pow₀ hH) (le_min
    (Real.one_le_rpow hL (by norm_num)) (Real.one_le_exp (by positivity))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
noncomputable def Qal (W : ℝ) : ℝ :=
  (1+Real.log W)*W^(-1/5:ℝ)
lemma Qcz {H : ℝ} (hH : 1 ≤ Real.log H)
    (hHH : 1 ≤ Real.log (Real.log H)) :
    Qal ((Real.log H)^5) ≤ 6*Real.log (Real.log H)/Real.log H := by
  have hL : 0 < Real.log H := by linarith
  have hp : ((Real.log H)^5)^(-1/5:ℝ) = (Real.log H)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le]
    norm_num [Real.rpow_neg_one]
  unfold Qal
  rw [hp,Real.log_pow]
  rw [mul_inv_le_iff₀ hL]
  field_simp
  norm_num
  linarith
lemma Qcv {M : ℝ} (hM : 0 ≤ M) :
    Qal (Real.exp (M/3)) ≤ 21*Real.exp (-M/20) := by
  have hh := Real.add_one_le_exp (M/60)
  have hcoef : 1+M/3 ≤ 21*Real.exp (M/60) := by
    have he : 1 ≤ Real.exp (M/60) := Real.one_le_exp (by positivity)
    linarith
  unfold Qal
  rw [Real.log_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  calc
    _ ≤ (21*Real.exp (M/60))*Real.exp (M/3*(-1/5)) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
lemma Qcx :
    ∀ᶠ L : ℝ in atTop,
      Qal (L^(1/125:ℝ)) ≤ L^(-1/700:ℝ) := by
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
  unfold Qal
  rw [Real.log_rpow hL0,hp]
  calc
    _ ≤ L^(3/17500:ℝ)*L^(-1/625:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
      nlinarith [Real.log_nonneg hL]
    _ = _ := by rw [← Real.rpow_add hL0]; norm_num
lemma Qbb {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Qal (min a b) ≤ Qal a+Qal b := by
  have hfa : 0 ≤ Qal a :=
    mul_nonneg (by linarith [Real.log_nonneg ha]) (Real.rpow_nonneg (by linarith) _)
  have hfb : 0 ≤ Qal b :=
    mul_nonneg (by linarith [Real.log_nonneg hb]) (Real.rpow_nonneg (by linarith) _)
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact le_add_of_nonneg_right hfb
  · rw [min_eq_right hba]
    exact le_add_of_nonneg_left hfa
lemma Qa5 :
    ∀ᶠ L : ℝ in atTop, ∀ H M : ℝ, 1 ≤ Real.log H →
      1 ≤ Real.log (Real.log H) → 0 ≤ M →
      Qal (Qat L H M) ≤
        6*Real.log (Real.log H)/Real.log H + L^(-1/700:ℝ)+21*Real.exp (-M/20) := by
  filter_upwards [Qcx,eventually_ge_atTop (1:ℝ)] with L houter hL
  intro H M hH hHH hM
  have ha : 1 ≤ (Real.log H)^5 := one_le_pow₀ hH
  have hb : 1 ≤ L^(1/125:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hc : 1 ≤ Real.exp (M/3) := Real.one_le_exp (by positivity)
  have hi := Qbb hb hc
  have hj := Qbb ha (le_min hb hc)
  change Qal (Qat L H M) ≤ _ at hj
  linarith [Qcz hH hHH,Qcv hM]
theorem Qck :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, 1 ≤ W → W ≤ L^(1/125:ℝ) →
      Real.sqrt W*(1+Real.log W)*Real.sqrt (Real.log L/L^(1/80:ℝ)) ≤
        101*L^(-1/700:ℝ) := by
  have hs := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with L hs hL
  have hL0 : 0 < L := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hL0.le _),one_mul] at hs
  intro W hW hWL
  have hW0 : 0 < W := by linarith
  have hmod : Real.sqrt W*W^(1/100:ℝ) ≤ L^(51/12500:ℝ) := by
    rw [Qbo hW0]
    calc
      _ ≤ (L^(1/125:ℝ))^(51/100:ℝ) := Real.rpow_le_rpow hW0.le hWL (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL0.le]; norm_num
  have hratio : Real.log L/L^(1/80:ℝ) ≤ L^(-23/2000:ℝ) := by
    calc
      _ ≤ L^(1/1000:ℝ)/L^(1/80:ℝ) := div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by rw [← Real.rpow_sub hL0]; norm_num
  have hroot : Real.sqrt (Real.log L/L^(1/80:ℝ)) ≤ L^(-23/4000:ℝ) := by
    calc
      _ ≤ Real.sqrt (L^(-23/2000:ℝ)) := Real.sqrt_le_sqrt hratio
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]; norm_num
  calc
    _ ≤ Real.sqrt W*(101*W^(1/100:ℝ))*Real.sqrt (Real.log L/L^(1/80:ℝ)) := by
      gcongr
      exact Qa3 hW
    _ = 101*((Real.sqrt W*W^(1/100:ℝ))*Real.sqrt (Real.log L/L^(1/80:ℝ))) := by ring
    _ ≤ 101*(L^(51/12500:ℝ)*L^(-23/4000:ℝ)) := by
      gcongr
    _ = 101*L^(-167/100000:ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
lemma Qcj {W M : ℝ} (hW : 1 ≤ W) (hM : 0 ≤ M)
    (hWM : W ≤ Real.exp (M/3)) :
    Real.sqrt W*(1+Real.log W)*Real.exp (-2*M/5) ≤ 101*Real.exp (-M/20) := by
  have hW0 : 0 < W := by linarith
  calc
    _ ≤ Real.sqrt W*(101*W^(1/100:ℝ))*Real.exp (-2*M/5) := by
      gcongr
      exact Qa3 hW
    _ = 101*(W^(51/100:ℝ)*Real.exp (-2*M/5)) := by
      rw [← Qbo hW0]
      ring
    _ ≤ 101*((Real.exp (M/3))^(51/100:ℝ)*Real.exp (-2*M/5)) := by
      gcongr
    _ = 101*Real.exp (-23*M/100) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hM])) (by norm_num)
lemma Qce {W : ℝ} (hW : 1 ≤ W) :
    Real.sqrt W*(1+Real.log W)*W⁻¹ ≤ Qal W := by
  have hW0 : 0 < W := by linarith
  calc
    _ = (1+Real.log W)*W^(-1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one W]
      calc
        _ = (1+Real.log W)*(W^(1/2:ℝ)*W^(-1:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hW0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hW (by norm_num))
      (by linarith [Real.log_nonneg hW])
theorem Qcs :
    ∀ᶠ L : ℝ in atTop, ∀ W M : ℝ, 1 ≤ W → W ≤ L^(1/125:ℝ) →
      0 ≤ M → W ≤ Real.exp (M/3) →
      Real.sqrt W*(1+Real.log W)*
        (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤
      101*Real.exp (-M/20)+101*L^(-1/700:ℝ)+Qal W := by
  filter_upwards [Qck] with L henergy
  intro W M hW hWL hM hWM
  have hm := Qcj hW hM hWM
  have he := henergy W hW hWL
  have hi := Qce hW
  calc
    _ = Real.sqrt W*(1+Real.log W)*Real.exp (-2*M/5)+
        Real.sqrt W*(1+Real.log W)*Real.sqrt (Real.log L/L^(1/80:ℝ))+
        Real.sqrt W*(1+Real.log W)*W⁻¹ := by ring
    _ ≤ _ := add_le_add (add_le_add hm he) hi
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qcm {B s t r : ℝ}
    (hB : 0 ≤ B) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Real.sqrt (B*(s^2+t^2+r^2)) ≤ (B+1)*(s+t+r) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have hcoef : B ≤ (B+1)^2 := by nlinarith [sq_nonneg B]
  have hsum : s^2+t^2+r^2 ≤ (s+t+r)^2 := by
    nlinarith [mul_nonneg hs ht,mul_nonneg hs hr,mul_nonneg ht hr]
  calc
    _ ≤ (B+1)^2*(s^2+t^2+r^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ (B+1)^2*(s+t+r)^2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
noncomputable def QaM (C : ℝ) : ℝ :=
  (139968/(2*Real.pi))*(12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)+1
lemma Qb7 {C : ℝ} (hC : 0 ≤ C) :
    0 < QaM C := by
  unfold QaM
  positivity
lemma Qcl {C W R P H Q M δ : ℝ}
    (hC : 0 ≤ C) (hW : 1 ≤ W) (hR : W^9 ≤ R) (hP : W^2 ≤ P)
    (hH : W ≤ H) (hQ : Q/H ≤ W^7) (hδ : 0 ≤ δ) :
    Real.sqrt ((139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+δ)+
      33792*Real.exp 1*R⁻¹+2*P⁻¹+1024*Real.exp 2*R⁻¹*(1+Q/H))+
      2048*Real.exp 1/H^2)) ≤
      QaM C*(Real.exp (-2*M/5)+Real.sqrt δ+W⁻¹) := by
  have hW0 : 0 < W := by linarith
  have hR0 : 0 < R := (pow_pos hW0 9).trans_le hR
  have hP0 : 0 < P := (pow_pos hW0 2).trans_le hP
  have hH0 : 0 < H := hW0.trans_le hH
  have hW5 : 1 ≤ W^7 := one_le_pow₀ hW
  have hRR : R⁻¹ ≤ (W^2)⁻¹ := by
    apply inv_anti₀ (pow_pos hW0 2)
    exact (pow_le_pow_right₀ hW (by omega : 2 ≤ 9)).trans hR
  have hPP : P⁻¹ ≤ (W^2)⁻¹ := inv_anti₀ (pow_pos hW0 2) hP
  have hHH : 1/H^2 ≤ (W^2)⁻¹ := by
    simpa only [one_div] using inv_anti₀ (pow_pos hW0 2) (pow_le_pow_left₀ hW0.le hH 2)
  have hRQ : R⁻¹*(1+Q/H) ≤ 2*(W^2)⁻¹ := by
    have hi : R⁻¹ ≤ (W^9)⁻¹ := inv_anti₀ (pow_pos hW0 9) hR
    calc
      _ ≤ R⁻¹*(2*W^7) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR0.le)
      _ ≤ (W^9)⁻¹*(2*W^7) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by field_simp
  let B := (139968/(2*Real.pi))*(12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)
  let S := Real.exp (-4*M/5)+δ+(W^2)⁻¹
  have hterm : Real.exp (-4*M/5)+δ ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg W))
  have hinv : (W^2)⁻¹ ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_left (add_nonneg (Real.exp_pos _).le hδ)
  have hbounds :
      C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
        1024*Real.exp 2*R⁻¹*(1+Q/H) ≤
      (C+33792*Real.exp 1+2+2048*Real.exp 2)*S := by
    have ha := mul_le_mul_of_nonneg_left hterm hC
    have hb := mul_le_mul_of_nonneg_left (hRR.trans hinv) (show 0 ≤ 33792*Real.exp 1 by positivity)
    have hc := mul_le_mul_of_nonneg_left (hPP.trans hinv) (show (0:ℝ) ≤ 2 by norm_num)
    have hd := mul_le_mul_of_nonneg_left (hRQ.trans (mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ)≤2)))
      (show 0 ≤ 1024*Real.exp 2 by positivity)
    nlinarith only [ha,hb,hc,hd]
  have he : (139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+δ)+
      33792*Real.exp 1*R⁻¹+2*P⁻¹+1024*Real.exp 2*R⁻¹*(1+Q/H))+
      2048*Real.exp 1/H^2) ≤ B*S := by
    have ht := mul_le_mul_of_nonneg_left (hHH.trans hinv) (show 0 ≤ 2048*Real.exp 1 by positivity)
    have hi : 12*(C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
        1024*Real.exp 2*R⁻¹*(1+Q/H))+2048*Real.exp 1/H^2 ≤
      (12*(C+33792*Real.exp 1+2+2048*Real.exp 2)+2048*Real.exp 1)*S := by
      calc
        _ = 12*(C*(Real.exp (-4*M/5)+δ)+33792*Real.exp 1*R⁻¹+2*P⁻¹+
            1024*Real.exp 2*R⁻¹*(1+Q/H))+2048*Real.exp 1*(1/H^2) := by ring
        _ ≤ 12*((C+33792*Real.exp 1+2+2048*Real.exp 2)*S)+2048*Real.exp 1*S :=
          add_le_add (mul_le_mul_of_nonneg_left hbounds (by norm_num)) ht
        _ = _ := by ring
    simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_left hi (show 0 ≤ 139968/(2*Real.pi) by positivity)
  have hs : S=(Real.exp (-2*M/5))^2+(Real.sqrt δ)^2+(W⁻¹)^2 := by
    dsimp [S]
    rw [Real.sq_sqrt hδ,inv_pow]
    have hx : (Real.exp (-2*M/5))^2=Real.exp (-4*M/5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hx]
  calc
    _ ≤ Real.sqrt (B*S) := Real.sqrt_le_sqrt he
    _ ≤ (B+1)*(Real.exp (-2*M/5)+Real.sqrt δ+W⁻¹) := by
      rw [hs]
      exact Qcm (by dsimp [B]; positivity)
        (Real.exp_pos _).le (Real.sqrt_nonneg _) (inv_nonneg.mpr hW0.le)
    _ = _ := rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
def EnergyEstimate : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 → ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (Qaz u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖Qaa (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) H 0 x‖^2)/
        ((N:ℝ)*(H:ℝ)^2)  ≤
      (139968/(2*Real.pi))*(12*(C*(Real.exp (-4*M/5)+
        Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))+
        33792*Real.exp 1*(Qaj P Q (1/100))⁻¹+2*P⁻¹+
        1024*Real.exp 2*(Qaj P Q (1/100))⁻¹*(1+Q/H))+
        2048*Real.exp 1/(H:ℝ)^2)
theorem QbL
    (hep : EnergyEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) →
      ∀ J : ℕ, 1 ≤ J →
      (∀ k ∈ ({N,2*N}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ X : ℕ, N ≤ X → X ≤ N^3 → ∀ H : ℕ, 4 ≤ H → H ≤ N → 2*Q ≤ (N:ℝ) →
      ∀ W : ℝ, 1 ≤ W → W^9 ≤ Qaj P Q (1/100) →
        W^2 ≤ P → W ≤ (H:ℝ) → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (Qaz u) X) →
      (∫ x in (N:ℝ)..(2*N), ‖Qaa (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) H 0 x‖)/((N:ℝ)*H) ≤
      K*(Real.exp (-2*M/5)+Real.sqrt
        (Real.log (Real.log N)/(Real.log N)^(1/80:ℝ))+W⁻¹) := by
  obtain ⟨C,hC,henergy⟩ := hep
  refine ⟨QaM C,Qb7 hC.le,?_⟩
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [henergy,hl,eventually_ge_atTop 1] with N henergy hl hN
  intro P Q hP hPQ hlP hlQ hbudget hres J hJ hbands X hNX hXN H hH hHN hsize
    W hW hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  have he := henergy P Q hP hPQ hlP hlQ hbudget hres J hJ hbands
    X hNX hXN H hH hHN hsize F hF1 hFc hFb M hM hd
  have hs := QbF (Qad (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
    (show 0 < N by omega) (show 0 < H by omega) 0
  have hmean := Real.le_sqrt_of_sq_le (hs.trans he)
  apply hmean.trans
  exact Qcl hC.le hW hWR hWP hWH hWQ
    (div_nonneg (Real.log_nonneg hl) (Real.rpow_nonneg (by linarith) _))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QaN (F : ℕ → ℂ) (hF : OneBounded F)
    (H k : ℕ) (α : ℝ) : ‖Qaa F H α k‖ ≤ H := by
  rw [Qau]
  calc
    _ ≤ ∑ n ∈ Icc (k + 1) (k + H), ‖F n * Qac α n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k + 1) (k + H), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, QaB, mul_one]
      exact hF n (by have hh := (mem_Icc.mp hn).1; omega)
    _ = H := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      congr 1
      omega
lemma QcA (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (α : ℝ) : Qab F X H α ≤ (X : ℝ) * H := by
  rw [Qas]
  calc
    _ ≤ ∑ _k ∈ range X, (H : ℝ) :=
      sum_le_sum (fun k _ => QaN F hF H k α)
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qdl (f : ℕ → ℝ) (X W : ℕ) (H ε : ℝ)
    (hW : 1 ≤ W) (hH : 0 ≤ H) (hε : 0 ≤ ε) (hbudget : 1 ≤ ε*W)
    (hpos : ∀ n, 0 ≤ f n) (hbound : ∀ n, f n ≤ H)
    (hdyadic : ∀ n : ℕ, W ≤ n → 2*n ≤ X →
      (∑ k ∈ Ico n (2*n), f k) ≤ ε*n*H) :
    (∑ n ∈ range X, f n) ≤ 2*ε*X*H+2*W*H := by
  have hprefix : ∀ m : ℕ, m ≤ X →
      (∑ n ∈ range m, f n) ≤ 2*ε*m*H+2*W*H := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmX
      by_cases hm : m < 2*W
      · have hmR : (m:ℝ) ≤ 2*W := by exact_mod_cast (show m ≤ 2*W by omega)
        calc
          _ ≤ ∑ _n ∈ range m, H := sum_le_sum (fun n _ => hbound n)
          _ = (m:ℝ)*H := by simp
          _ ≤ 2*W*H := mul_le_mul_of_nonneg_right hmR hH
          _ ≤ 2*ε*m*H+2*W*H := le_add_of_nonneg_left (by positivity)
      · let n := m/2
        have hnW : W ≤ n := by dsimp [n]; omega
        have hnlt : n < m := by dsimp [n]; omega
        have hnX : n ≤ X := (Nat.le_of_lt hnlt).trans hmX
        have hnm : 2*n ≤ m := by dsimp [n]; omega
        have hmn : m ≤ 2*n+1 := by dsimp [n]; omega
        have hi := ih n hnlt hnX
        have hd := hdyadic n hnW (hnm.trans hmX)
        have hs : (∑ k ∈ range m, f k) ≤
            (∑ k ∈ range n, f k)+(∑ k ∈ Ico n (2*n), f k)+H := by
          calc
            _ ≤ ∑ k ∈ range (2*n+1), f k :=
              sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun k _ _ => hpos k)
            _ = (∑ k ∈ range (2*n), f k)+f (2*n) := sum_range_succ _ _
            _ ≤ (∑ k ∈ range (2*n), f k)+H := add_le_add le_rfl (hbound _)
            _ = _ := by rw [sum_range_add_sum_Ico _ (by omega : n ≤ 2*n)]
        have hnWR : (W:ℝ) ≤ n := by exact_mod_cast hnW
        have hen : 1 ≤ ε*n := hbudget.trans (mul_le_mul_of_nonneg_left hnWR hε)
        have hmR : 2*(n:ℝ) ≤ m := by exact_mod_cast hnm
        have hgap : H ≤ ε*n*H := by simpa using mul_le_mul_of_nonneg_right hen hH
        calc
          _ ≤ (2*ε*n*H+2*W*H)+(ε*n*H)+H := hs.trans (by linarith)
          _ ≤ 4*ε*n*H+2*W*H := by linarith
          _ ≤ 2*ε*m*H+2*W*H := by
            have hh := mul_le_mul_of_nonneg_left hmR (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hε) hH)
            nlinarith
  exact hprefix X le_rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
lemma QbE (B : ℕ → ℂ) (n H : ℕ) (α : ℝ) :
    (∑ k ∈ Ico n (2*n), ‖Qaa B H α k‖) =
      ∫ x in (n:ℝ)..(2*n), ‖Qaa B H α x‖ := by
  have he := Qa0 B n n H α
  rw [show n+n=2*n by omega] at he
  rw [show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; ring,he]
  symm
  apply sum_bij (fun v : ℕ => fun _ => n+v)
  · intro v hv
    exact mem_Ico.mpr ⟨by omega,by have := mem_range.mp hv; omega⟩
  · intro v _ w _ h
    omega
  · intro k hk
    have := mem_Ico.mp hk
    exact ⟨k-n,mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl
lemma QbC {L l : ℝ} (hL : 1 ≤ L)
    (hlo : L/2 ≤ l) (hhi : l ≤ L) :
    Real.log l/l^(1/80:ℝ) ≤ 2*(Real.log L/L^(1/80:ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hlog := Real.log_le_log hl0 hhi
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < L/2 by positivity) hlo
    (show (-1/80:ℝ) ≤ 0 by norm_num)
  have htwo : (2:ℝ)^(1/80:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2 by norm_num) (show (1/80:ℝ) ≤ 1 by norm_num)
  have he : (2:ℝ)^(-1/80:ℝ)=((2:ℝ)^(1/80:ℝ))⁻¹ := by
    rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [Real.div_rpow hL0.le (by norm_num : (0:ℝ)≤2),he,div_inv_eq_mul] at hpow
  have hp : l^(-1/80:ℝ) ≤ 2*L^(-1/80:ℝ) := by
    exact hpow.trans (by nlinarith only
      [mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hL0.le (-1/80))])
  have hll : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlp : 0 ≤ l^(-1/80:ℝ) := Real.rpow_nonneg hl0.le _
  have hh := mul_le_mul hlog hp hlp hll
  have hinv (x : ℝ) (hx : 0 ≤ x) : x^(-1/80:ℝ)=(x^(1/80:ℝ))⁻¹ := by
    rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg hx]
  rw [hinv l hl0.le,hinv L hL0.le] at hh
  convert! hh using 1 <;> ring
lemma QbD {L l : ℝ} (hL : 1 ≤ L)
    (hlo : L/2 ≤ l) (hhi : l ≤ L) :
    Real.sqrt (Real.log l/l^(1/80:ℝ)) ≤ 2*Real.sqrt (Real.log L/L^(1/80:ℝ)) := by
  have hδ : 0 ≤ Real.log L/L^(1/80:ℝ) := div_nonneg (Real.log_nonneg hL) (by positivity)
  apply (Real.sqrt_le_sqrt (QbC hL hlo hhi)).trans
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hδ]⟩
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbB {X N : ℕ} (hX : 2 ≤ X)
    (hN : Real.sqrt (X:ℝ) ≤ N) :
    X ≤ N^3 ∧ Real.log (X:ℝ)/2 ≤ Real.log N := by
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hN0 : 0 < (N:ℝ) := (Real.sqrt_pos.2 hX0).trans_le hN
  have hn : 1 ≤ N := by exact_mod_cast (show 0< N by exact_mod_cast hN0)
  have hsq : (X:ℝ) ≤ (N:ℝ)^2 := by
    nlinarith [Real.sq_sqrt hX0.le,Real.sqrt_nonneg (X:ℝ)]
  have hsqN : X ≤ N^2 := by exact_mod_cast hsq
  refine ⟨hsqN.trans (pow_le_pow_right₀ hn (by norm_num : 2≤3)),?_⟩
  have hl := Real.log_le_log hX0 hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
theorem QbJ
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X Y H K : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → Y ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K → 4 ≤ H → H ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → 2*n ≤ Y → ∀ k ∈ ({n,2*n}:Finset ℕ),
        200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ Qaj P Q (1/100) →
        W^2 ≤ P → W ≤ H → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (Qaz u) X) →
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y H 0 ≤
        C*(Y:ℝ)*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+2*(K:ℝ)*H := by
  obtain ⟨C,hC,hmean⟩ := QbL hep
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hmean
  refine ⟨4*(C+1),by positivity,N₀,?_⟩
  intro X Y H K hX hLX hYX hKN hK hKX hH hHK P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  let B := Qad (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  let R := Real.exp (-2*M/5)+Real.sqrt
    (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := 2*(C+1)*R
  have hW0 : 0 < W := by linarith
  have hRinv : W⁻¹ ≤ R := by
    dsimp only [R]
    linarith [Real.exp_pos (-2*M/5),Real.sqrt_nonneg
      (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))]
  have hR : 0 ≤ R := (inv_pos.mpr hW0).le.trans hRinv
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hRe : R ≤ ε := by dsimp only [ε]; nlinarith
  have hbudget' : 1 ≤ ε*K := by
    have hh : 1 ≤ W⁻¹*(K:ℝ) := by
      have hh : 1 ≤ (K:ℝ)/W := (le_div_iff₀ hW0).mpr (by simpa using hWK)
      simpa only [div_eq_mul_inv,mul_comm] using hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hRinv.trans hRe) (Nat.cast_nonneg K))
  rw [Qas]
  have hpref := Qdl (fun n => ‖Qaa B H 0 n‖)
    Y K H ε hK (Nat.cast_nonneg H) hε hbudget' (fun _ => norm_nonneg _)
    (fun n => QaN B (QaE _ _ F hFb) H n 0) ?_
  · convert! hpref using 1
    dsimp [ε,R]
    ring
  intro n hn hny
  have hn0 : 0 < n := by omega
  have hnX : n ≤ X := by omega
  have hnxr : Real.sqrt (X:ℝ) ≤ n := hKX.trans (by exact_mod_cast hn)
  obtain ⟨hXN,hlogn⟩ := QbB hX hnxr
  have hm := hN₀ n (hKN.trans hn) P Q hP hPQ hLP hLQ hbudget hres J hJ
    (hbands n hn hny) X hnX hXN H hH (hHK.trans hn)
    (hQK.trans (by exact_mod_cast hn)) W hW hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  have hupper : Real.log (n:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnX)
  have herr := QbD hLX hlogn hupper
  have hcmp : C*(Real.exp (-2*M/5)+Real.sqrt
      (Real.log (Real.log n)/(Real.log n)^(1/80:ℝ))+W⁻¹) ≤ ε := by
    have hr : Real.exp (-2*M/5)+Real.sqrt
        (Real.log (Real.log n)/(Real.log n)^(1/80:ℝ))+W⁻¹ ≤ 2*R := by
      dsimp only [R]
      linarith [Real.exp_pos (-2*M/5),inv_pos.mpr hW0]
    exact (mul_le_mul_of_nonneg_left hr hC.le).trans (by dsimp [ε]; nlinarith)
  rw [QbE]
  have hs := hm.trans hcmp
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hhr : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  simpa only [B,mul_assoc] using (div_le_iff₀ (mul_pos hnr hhr)).mp hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbG (B : ℕ → ℂ) (hB : OneBounded B)
    (Y Z D H : ℕ) (hYZ : Y ≤ Z+D) (α : ℝ) :
    Qab B Y H α ≤
      Qab B Z H α+(D:ℝ)*H := by
  simp only [Qas]
  calc
    _ ≤ ∑ n ∈ range (Z+D), ‖Qaa B H α n‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono hYZ) (fun _ _ _ => norm_nonneg _)
    _ = (∑ n ∈ range Z, ‖Qaa B H α n‖)+
        ∑ n ∈ range D, ‖Qaa B H α ((Z+n : ℕ) : ℝ)‖ :=
      sum_range_add _ _ _
    _ ≤ (∑ n ∈ range Z, ‖Qaa B H α n‖)+
        ∑ _n ∈ range D, (H:ℝ) :=
      add_le_add le_rfl (sum_le_sum (fun n _ => QaN B hB H (Z+n) α))
    _ = _ := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbI (B : ℕ → ℂ) (hB : OneBounded B)
    (X Y H D : ℕ) (hY : Y ≤ X+D) (a b : ℝ) (ha : 0 ≤ a)
    (hmean : ∀ Z : ℕ, Z ≤ Y → Z ≤ X →
      Qab B Z H 0 ≤ a*(Z:ℝ)+b) :
    Qab B Y H 0 ≤ a*(Y:ℝ)+b+(D:ℝ)*H := by
  have hz : Y ≤ min Y X+D := by omega
  have hm := hmean (min Y X) (min_le_left _ _) (min_le_right _ _)
  have hv : ((min Y X:ℕ):ℝ) ≤ Y := by exact_mod_cast min_le_left Y X
  calc
    _ ≤ Qab B (min Y X) H 0+(D:ℝ)*H :=
      QbG B hB Y (min Y X) D H hz 0
    _ ≤ (a*((min Y X:ℕ):ℝ)+b)+(D:ℝ)*H := add_le_add hm le_rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv ha]
theorem QbK
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X Y H K D : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → Y ≤ 2*X+D → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K → 4 ≤ H → H ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ Qaj P Q (1/100) →
        W^2 ≤ P → W ≤ H → Q/(H:ℝ) ≤ W^7 →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M →
      (∀ u : ℝ, |u| ≤ X → M ≤ squaredDistance F (Qaz u) X) →
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y H 0 ≤
        C*(Y:ℝ)*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+(2*(K:ℝ)+D)*H := by
  obtain ⟨C,hC,N₀,hmean⟩ := QbJ hep
  refine ⟨C,hC,N₀,?_⟩
  intro X Y H K D hX hLX hY hKN hK hKX hH hHK P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hWH hWQ F hF1 hFc hFb M hM hd
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := Qad (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F
  have hs := QbI B
    (QaE (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F hFb) (2*X) Y H D hY
    (C*H*R) (2*(K:ℝ)*H) (by positivity) ?_
  · dsimp only [R,B] at hs
    convert! hs using 1
    ring
  intro Z _ hZX
  have hb : ∀ n : ℕ, K ≤ n → 2*n ≤ Z → ∀ k ∈ ({n,2*n}:Finset ℕ),
      200*Real.log (Real.log k)+1 ≤ Real.log (mrtBandLower P Q J) ∧
      ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log k)) := by
    intro n hn hnZ k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with hk | hk
    · subst k
      exact hbands n hn (by omega)
    · subst k
      exact hbands (2*n) (by omega) (by omega)
  have hm := hmean X Z H K hX hLX hZX hKN hK hKX hH hHK
    P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hb W hW hWK hWR hWP hWH hWQ
    F hF1 hFc hFb M hM hd
  convert! hm using 1
  dsimp [R]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa6 (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    Qac ((r : ℝ) / q) n =
      ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
  rw [← Int.cast_natCast n, ← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold Qac
  congr 1
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical ComplexConjugate
noncomputable def Qam {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b * conj (χ b)
lemma QcX {q : ℕ} [NeZero q] (b z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ b) * χ z) =
      if b = z then if IsUnit z then (q.totient : ℂ) else 0 else 0 := by
  by_cases hb : IsUnit b
  · simp_rw [Qby _ hb]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb z]
    by_cases he : b = z
    · subst z
      simp [hb]
    · simp [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ b = 0 := χ.map_nonunit hb
    simp only [hz, map_zero, zero_mul, sum_const_zero]
    by_cases he : b = z
    · subst z
      simp [hb]
    · simp [he]
theorem Qbh {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, Qam A χ * χ z) =
      if IsUnit z then A z else 0 := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have he (χ : DirichletCharacter ℂ q) : Qam A χ * χ z =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b * (conj (χ b) * χ z) := by
    unfold Qam
    rw [mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro b _
    ring
  calc
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, A b *
        ∑ χ : DirichletCharacter ℂ q, conj (χ b) * χ z := by
      simp_rw [he]
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (q.totient : ℂ)⁻¹ *
        (A z * (if IsUnit z then (q.totient : ℂ) else 0)) := by
      simp only [QcX, mul_ite, mul_zero]
      rw [sum_eq_single z]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    _ = _ := by
      by_cases hz : IsUnit z <;> simp [hz, hφ, mul_comm]
lemma QcW {q : ℕ} [NeZero q]
    (A : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    conj (Qam A χ) =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, conj (A b) * χ b := by
  simp only [Qam, map_mul, map_inv₀, map_sum,
    map_natCast, Complex.conj_conj]
theorem QcZ {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖Qam A χ‖ ^ 2) =
      (q.totient : ℝ)⁻¹ * ∑ b : ZMod q, if IsUnit b then ‖A b‖ ^ 2 else 0 := by
  have he (χ : DirichletCharacter ℂ q) :
      Qam A χ * conj (Qam A χ) =
      (q.totient : ℂ)⁻¹ * ∑ b : ZMod q,
        conj (A b) * (Qam A χ * χ b) := by
    rw [QcW]
    calc
      _ = (q.totient : ℂ)⁻¹ *
          (Qam A χ * ∑ b : ZMod q, conj (A b) * χ b) := by ring
      _ = _ := by
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro b _
        ring
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,
        Qam A χ * conj (Qam A χ) := by
      apply sum_congr rfl
      intro χ _
      exact (Complex.mul_conj' _).symm
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q, conj (A b) *
        ∑ χ : DirichletCharacter ℂ q, Qam A χ * χ b := by
      simp_rw [he]
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ = (q.totient : ℂ)⁻¹ * ∑ b : ZMod q,
        conj (A b) * (if IsUnit b then A b else 0) := by
      simp only [Qbh]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro b _
      by_cases hb : IsUnit b
      · simpa only [hb, ite_true, Complex.ofReal_pow] using Complex.conj_mul' (A b)
      · simp [hb]
theorem QcY {q : ℕ} [NeZero q] (A : ZMod q → ℂ)
    (hA : ∀ b, ‖A b‖ ≤ 1) :
    (∑ χ : DirichletCharacter ℂ q, ‖Qam A χ‖) ≤
      Real.sqrt (q : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ q))
    (fun _ => (1 : ℝ)) (fun χ => ‖Qam A χ‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard] at hc
  rw [QcZ, ← mul_assoc, mul_inv_cancel₀ hφ.ne', one_mul] at hc
  have hm : (∑ b : ZMod q, if IsUnit b then ‖A b‖ ^ 2 else 0) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _b : ZMod q, (1 : ℝ) := by
        apply sum_le_sum
        intro b _
        by_cases hb : IsUnit b
        · simp only [hb, ite_true]
          nlinarith [norm_nonneg (A b), hA b]
        · simp [hb]
      _ = _ := by simp [ZMod.card]
  have hs := hc.trans hm
  have hn : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖Qam A χ‖ :=
    sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q), Real.sqrt_nonneg (q : ℝ)]
noncomputable def Qao (q : ℕ) [NeZero q] (r : ℤ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  Qam (fun b : ZMod q => Qac ((r : ℝ) / q) b.val) χ
theorem QcL (q : ℕ) [NeZero q] (r : ℤ) (z : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, Qao q r χ * χ z) =
      if IsUnit z then Qac ((r : ℝ) / q) z.val else 0 :=
  Qbh _ z
theorem QcM (q : ℕ) [NeZero q] (r : ℤ) :
    (∑ χ : DirichletCharacter ℂ q, ‖Qao q r χ‖) ≤
      Real.sqrt (q : ℝ) := by
  apply QcY
  intro b
  exact (QaB _ _).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qci (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    Qac ((r:ℝ)/q) (n:ZMod q).val = Qac ((r:ℝ)/q) n := by
  rw [Qa6,Qa6]
  simp
lemma QbR (q : ℕ) [NeZero q] (r : ℤ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, Qao q r χ*QaJ χ n) =
      if IsUnit (n:ZMod q) then Qac ((r:ℝ)/q) n else 0 := by
  rw [show (∑ χ : DirichletCharacter ℂ q,
      Qao q r χ*QaJ χ n) =
    ∑ χ : DirichletCharacter ℂ q, Qao q r χ*χ (n:ZMod q) by rfl]
  rw [QcL,Qci]
lemma QaC {q : ℕ} (hq : 0 < q)
    (d : {d : ℕ // d ∈ q.divisors}) : 0 < q/d.val := by
  have hdq := (Nat.mem_divisors.mp d.property).1
  exact Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
noncomputable def Qax {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (n : ℕ) : ℂ := by
  letI : NeZero (q/d.val) := ⟨(QaC hq d).ne'⟩
  exact F d.val * ∑ χ : DirichletCharacter ℂ (q/d.val),
    Qao (q/d.val) r χ *
      Qae d.val (Qad J P (Qaf F χ)) n
lemma Qb3 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (d : {d : ℕ // d ∈ q.divisors})
    (havoid : mrtPrimeAvoids (J.biUnion P) d.val) (n : ℕ) (hn : 0 < n) :
    Qax J P F q hq r d n =
      if n.gcd q=d.val then
        Qad J P F n*Qac ((r:ℝ)/q) n else 0 := by
  let : NeZero (q/d.val) := ⟨(QaC hq d).ne'⟩
  have hdq := (Nat.mem_divisors.mp d.property).1
  have hd : 0 < d.val := Nat.pos_of_dvd_of_pos hdq hq
  have he : Qax J P F q hq r d n =
      Qad J P F n *
        ∑ χ : DirichletCharacter ℂ (q/d.val),
          Qao (q/d.val) r χ*dilate d.val (QaJ χ) n := by
    unfold Qax
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro χ _
    have hh := Qco J P hP F hF hd havoid χ hn
    calc
      _ = Qao (q/d.val) r χ *
          (F d.val*Qae d.val (Qad J P (Qaf F χ)) n) := by ring
      _ = _ := by rw [←hh]; ring
  rw [he]
  by_cases hdn : d.val∣n
  · simp only [dilate,hdn,ite_true]
    rw [QbR]
    by_cases hu : IsUnit ((n/d.val:ℕ):ZMod (q/d.val))
    · have hg := (Qa7 q d.val n hq hdq hdn).mp hu
      rw [if_pos hu,if_pos hg]
      have hp := Qb9 q n hq r
      rw [hg] at hp
      rw [hp]
    · have hg : n.gcd q≠d.val := fun h => hu
        ((Qa7 q d.val n hq hdq hdn).mpr h)
      rw [if_neg hu,if_neg hg,mul_zero]
  · simp only [dilate,hdn,ite_false,mul_zero,sum_const_zero]
    have hg : n.gcd q≠d.val := by
      intro hg
      exact hdn (hg ▸ Nat.gcd_dvd_left n q)
    rw [if_neg hg]
theorem Qb1 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (q : ℕ) (hq : 0 < q) (r : ℤ)
    (havoid : ∀ d ∈ q.divisors, mrtPrimeAvoids (J.biUnion P) d)
    (n : ℕ) (hn : 0 < n) :
    Qad J P F n*Qac ((r:ℝ)/q) n =
      ∑ d : {d : ℕ // d ∈ q.divisors}, Qax J P F q hq r d n := by
  simp_rw [Qb3 J P hP F hF q hq r _ (havoid _ (Subtype.property _)) n hn]
  let dg : {d : ℕ // d ∈ q.divisors} := ⟨n.gcd q,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q,hq.ne'⟩⟩
  rw [sum_eq_single dg]
  · simp [dg]
  · intro d _ hd
    have hg : n.gcd q≠d.val := by
      intro hg
      apply hd
      exact Subtype.ext hg.symm
    rw [if_neg hg]
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qay {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (v H : ℕ) : ℂ := by
  letI : NeZero (q/d.val) := ⟨(QaC hq d).ne'⟩
  exact F d.val * ∑ χ : DirichletCharacter ℂ (q/d.val),
    Qao (q/d.val) r χ *
      Qaa (Qae d.val (Qad J P (Qaf F χ))) H 0 v
lemma Qb5 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (r : ℤ)
    (d : {d : ℕ // d ∈ q.divisors}) (v H : ℕ) :
    (∑ n ∈ Icc (v+1) (v+H), Qax J P F q hq r d n) =
      Qay J P F q hq r d v H := by
  let : NeZero (q/d.val) := ⟨(QaC hq d).ne'⟩
  unfold Qax Qay
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [Qau]
  simp [Qac,mul_sum]
lemma Qb6 {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (d : {d : ℕ // d ∈ q.divisors}) (X H : ℕ)
    (A : ℝ) (hA : 0 ≤ A)
    (hshort : ∀ χ : DirichletCharacter ℂ (q/d.val),
      (d.val:ℝ)*Qab (Qad J P (Qaf F χ))
        (X/d.val+1) (H/d.val+1) 0  ≤  A/(d.val:ℝ)) :
    (∑ v ∈ range X, ‖Qay J P F q hq r d v H‖)  ≤
      Real.sqrt ((q/d.val:ℕ):ℝ)*(A/(d.val:ℝ)+X) := by
  let : NeZero (q/d.val) := ⟨(QaC hq d).ne'⟩
  have hd : 0 < d.val := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.property).1 hq
  have hb : ∀ v : ℕ, ‖Qay J P F q hq r d v H‖  ≤
      ∑ χ : DirichletCharacter ℂ (q/d.val), ‖Qao (q/d.val) r χ‖*
        ‖Qaa (Qae d.val
          (Qad J P (Qaf F χ))) H 0 v‖ := by
    intro v
    unfold Qay
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hF d.val hd)).trans
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl (fun χ _ => norm_mul _ _))
  calc
    _  ≤  ∑ v ∈ range X, ∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖Qao (q/d.val) r χ‖*
          ‖Qaa (Qae d.val
            (Qad J P (Qaf F χ))) H 0 v‖ := sum_le_sum (fun v _ => hb v)
    _ = ∑ χ : DirichletCharacter ℂ (q/d.val), ‖Qao (q/d.val) r χ‖*
        (∑ v ∈ range X, ‖Qaa (Qae d.val
          (Qad J P (Qaf F χ))) H 0 v‖) := by
      rw [sum_comm]
      simp only [mul_sum]
    _  ≤  ∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖Qao (q/d.val) r χ‖*(A/(d.val:ℝ)+X) := by
      apply sum_le_sum
      intro χ _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (QbZ _
        (QaE J P _ (hF.Qaf χ)) d.val X H hd).trans
          (add_le_add (hshort χ) le_rfl)
    _ = (∑ χ : DirichletCharacter ℂ (q/d.val),
        ‖Qao (q/d.val) r χ‖)*(A/(d.val:ℝ)+X) := (sum_mul _ _ _).symm
    _  ≤  _ := mul_le_mul_of_nonneg_right (QcM (q/d.val) r) (by positivity)
theorem Qcr {ι : Type*} (J : Finset ι)
    (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (F : ℕ → ℂ) (hFm : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) (hF : OneBounded F)
    (q : ℕ) (hq : 0 < q) (r : ℤ) (X H : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (havoid : ∀ d ∈ q.divisors, mrtPrimeAvoids (J.biUnion P) d)
    (hshort : ∀ d : {d : ℕ // d ∈ q.divisors}, ∀ χ : DirichletCharacter ℂ (q/d.val),
      (d.val:ℝ)*Qab (Qad J P (Qaf F χ))
        (X/d.val+1) (H/d.val+1) 0  ≤  A/(d.val:ℝ)) :
    Qab (Qad J P F) X H ((r:ℝ)/q)  ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*A+(q:ℝ)*X) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hw (v : ℕ) : Qaa (Qad J P F) H ((r:ℝ)/q) v =
      ∑ d : {d : ℕ // d ∈ q.divisors}, Qay J P F q hq r d v H := by
    rw [Qau]
    have he (n : ℕ) (hn : n ∈ Icc (v+1) (v+H)) :=
      Qb1 J P hP F hFm q hq r havoid n
        (show 0 < n by have := (mem_Icc.mp hn).1; omega)
    calc
      _ = ∑ n∈Icc (v+1) (v+H), ∑ d : {d : ℕ // d∈q.divisors},
          Qax J P F q hq r d n := sum_congr rfl he
      _ = ∑ d : {d : ℕ // d∈q.divisors}, ∑ n∈Icc (v+1) (v+H),
          Qax J P F q hq r d n := sum_comm
      _ = _ := sum_congr rfl (fun d _ => Qb5 J P F q hq r d v H)
  rw [Qas]
  calc
    _  ≤  ∑ v ∈ range X, ∑ d : {d : ℕ // d ∈ q.divisors}, ‖Qay J P F q hq r d v H‖ := by
      apply sum_le_sum
      intro v _
      rw [hw]
      exact norm_sum_le _ _
    _ = ∑ d : {d : ℕ // d ∈ q.divisors}, ∑ v ∈ range X, ‖Qay J P F q hq r d v H‖ := sum_comm
    _  ≤  ∑ d : {d : ℕ // d ∈ q.divisors}, Real.sqrt ((q/d.val:ℕ):ℝ)*(A/(d.val:ℝ)+X) :=
      sum_le_sum (fun d _ => Qb6 J P F hF q hq r d X H A hA (hshort d))
    _ = ∑ d ∈ q.divisors, Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+X) := by
      exact Finset.sum_coe_sort q.divisors (fun d : ℕ => Real.sqrt ((q/d:ℕ):ℝ)*(A/(d:ℝ)+(X:ℝ)))
    _  ≤  _ := Qb4 q hq A X hA (Nat.cast_nonneg X)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbM (a w : ℕ → ℂ) (N : ℕ) (L : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ 1)
    (hstep : ∀ n, ‖w (n + 1) - w n‖ ≤ L) :
    ‖∑ n ∈ range N, a n * w n‖ ≤ ‖∑ n ∈ range N, a n‖ +
      L * ∑ n ∈ range (N - 1), ‖∑ j ∈ range (n + 1), a j‖ := by
  have he := sum_range_by_parts w a N
  simp only [smul_eq_mul, mul_comm (w _), mul_comm (w _ - w _)] at he
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw _)
  · calc
      _ ≤ ∑ n ∈ range (N - 1),
          ‖(∑ j ∈ range (n + 1), a j) * (w (n + 1) - w n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range (N - 1), L * ‖∑ j ∈ range (n + 1), a j‖ := by
        apply sum_le_sum
        intro n _
        rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hstep n) (norm_nonneg _)
      _ = _ := (mul_sum _ _ _).symm
lemma QbS (β : ℝ) (n : ℕ) :
    ‖Qac β (n + 1) - Qac β n‖ ≤
      2 * Real.pi * |β| := by
  have he : Qac β (n + 1) - Qac β n =
      Qac β n * (Qac β 1 - 1) := by
    rw [QaX]
    ring
  rw [he, norm_mul, QaB, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
  have harg : Qac β 1 = Complex.exp (Complex.I * (2 * Real.pi * β : ℝ)) := by
    unfold Qac
    congr 1
    push_cast
    ring
  rw [harg]
  convert! h using 1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num
lemma Qb8 (a : ℕ → ℂ) (H v : ℕ) (α β : ℝ) :
    ‖Qaa a H (α + β) v‖ ≤
      ‖Qaa a H α v‖ + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), ‖Qaa a (h + 1) α v‖ := by
  have hb := QbM
    (fun n => a (v + n + 1) * Qac α (v + n + 1))
    (fun n => Qac β (v + n + 1)) H (2 * Real.pi * |β|)
    (fun n => (QaB β _).le)
    (fun n => by
      simpa only [Nat.add_assoc] using QbS β (v + n + 1))
  simp only [Qau, sum_Icc_shift]
  convert! hb using 1
  apply congrArg norm
  apply sum_congr rfl
  intro n _
  rw [Qbv]
  ring
theorem Qcb (a : ℕ → ℂ) (X H : ℕ) (α β : ℝ) :
    Qab a X H (α + β) ≤
      Qab a X H α + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), Qab a X (h + 1) α := by
  simp only [Qas]
  calc
    _ ≤ ∑ v ∈ range X, (‖Qaa a H α v‖ + 2 * Real.pi * |β| *
        ∑ h ∈ range (H - 1), ‖Qaa a (h + 1) α v‖) :=
      sum_le_sum (fun v _ => Qb8 a H v α β)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_comm]
lemma Qcc (a : ℕ → ℂ) (X H : ℕ)
    (hH : 0 < H) (α β K : ℝ) (hK : 0 ≤ K)
    (hprefix : ∀ h : ℕ, 1 ≤ h → h ≤ H → Qab a X h α ≤ K) :
    Qab a X H (α + β) ≤
      (1 + 2 * Real.pi * |β| * H) * K := by
  apply (Qcb a X H α β).trans
  have hs : (∑ h ∈ range (H - 1), Qab a X (h + 1) α) ≤
      (H : ℝ) * K := by
    calc
      _ ≤ ∑ _h ∈ range (H - 1), K := by
        apply sum_le_sum
        intro h hh
        exact hprefix (h + 1) (by omega) (by have := mem_range.mp hh; omega)
      _ = ((H - 1 : ℕ) : ℝ) * K := by simp
      _ ≤ (H : ℝ) * K := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le H 1) hK
  calc
    _ ≤ K + 2 * Real.pi * |β| * ((H : ℝ) * K) :=
      add_le_add (hprefix H hH le_rfl) (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbQ (F : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    squaredDistance (Qaf F χ) (Qaz t) N =
      squaredDistance F (characterTwist (QaG χ) t) N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p _
  simp only [Qaf, Qaz, characterTwist,
    QaY, map_mul, Complex.conj_conj, mul_assoc]
lemma Qav.major_arc_character {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : Qav F X H M) (q : ℕ) (hq : 0 < q)
    (hqmax : (q : ℝ) ≤ QaA X H)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ (X : ℝ)) :
    M ≤ squaredDistance (Qaf F χ) (Qaz t) X := by
  rw [QbQ]
  exact hd q hq hqmax (QaG χ) t ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qcn {q : ℕ} (F : ℕ → ℂ)
    (hF : ∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b)
    (χ : DirichletCharacter ℂ q) :
    ∀ a b, 0 < a → 0 < b → Qaf F χ (a*b)=Qaf F χ a*Qaf F χ b := by
  intro a b ha hb
  simp only [Qaf,hF a b ha hb,Nat.cast_mul,map_mul]
  ring
lemma Qb0 {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : Qav F X H M) (q : ℕ) (hq : 0 < q)
    (hqmax : (q:ℝ) ≤ QaA X H)
    (d : {d : ℕ // d ∈ q.divisors}) (χ : DirichletCharacter ℂ (q/d.val))
    (t : ℝ) (ht : |t| ≤ X) :
    M ≤ squaredDistance (Qaf F χ) (Qaz t) X := by
  apply hd.major_arc_character (q/d.val) (QaC hq d) _ χ t ht
  exact (show ((q/d.val:ℕ):ℝ) ≤ q by exact_mod_cast Nat.div_le_self q d.val).trans hqmax
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbT {C R I : ℝ} {V H K q d : ℕ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hd : 0 < d) (hdq : d ≤ q)
    (hdV : d ≤ V) (hdH : d ≤ H)
    (hmean : I ≤ C*(V/d+1:ℕ)*(H/d+1:ℕ)*R+
      (2*(K:ℝ)+1)*(H/d+1:ℕ)) :
    (d:ℝ)*I ≤ (4*C*V*H*R+2*(q:ℝ)*(2*(K:ℝ)+1)*H)/(d:ℝ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hx := QaI hd hdV
  have hh := QaI hd hdH
  have hmain : C*(V/d+1:ℕ)*(H/d+1:ℕ)*R ≤
      C*(2*((V:ℝ)/d))*(2*((H:ℝ)/d))*R := by gcongr
  have herr : (2*(K:ℝ)+1)*(H/d+1:ℕ) ≤
      (2*(K:ℝ)+1)*(2*((H:ℝ)/d)) := by gcongr
  have hq : (d:ℝ) ≤ q := by exact_mod_cast hdq
  calc
    _ ≤ (d:ℝ)*(C*(2*((V:ℝ)/d))*(2*((H:ℝ)/d))*R+
        (2*(K:ℝ)+1)*(2*((H:ℝ)/d))) :=
      mul_le_mul_of_nonneg_left (hmean.trans (add_le_add hmain herr)) hdr.le
    _ = (4*C*V*H*R+2*(d:ℝ)*(2*(K:ℝ)+1)*H)/(d:ℝ) := by field_simp; ring
    _ ≤ _ := by gcongr
theorem Qcq
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → V ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ Qaj P Q (1/100) → W^2 ≤ P →
      ∀ q : ℕ, 0 < q → q ≤ V → q ≤ H → (q:ℝ) ≤ QaA X H₀ →
      (∀ d ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d) →
      (∀ d ∈ q.divisors, 4 ≤ H/d+1 ∧ H/d+1 ≤ K ∧
        W ≤ (H/d+1:ℕ) ∧ Q/(H/d+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → Qav F X H₀ M → ∀ r : ℤ,
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q) ≤
      Real.sqrt (q:ℝ)*((1+Real.log q)*
        (4*C*V*H*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+
          2*(q:ℝ)*(2*(K:ℝ)+1)*H)+(q:ℝ)*V) := by
  obtain ⟨C,hC,N₀,hglobal⟩ := QbK hep
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP q hq hqV hqH hqmax havoid hwindow F hF1 hFc hFb M hM hd r
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply Qcr _ _
    (fun j _ p hp => QaW hp) F hFc hFb q hq r V H
    (4*C*V*H*R+2*(q:ℝ)*(2*(K:ℝ)+1)*H) (by positivity) havoid
  intro d χ
  have hd0 : 0 < d.val := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.property).1 hq
  have hdq : d.val ≤ q := Nat.le_of_dvd hq (Nat.mem_divisors.mp d.property).1
  have hwin := hwindow d.val d.property
  have hY : V/d.val+1 ≤ 2*X+1 := (Nat.add_le_add_right (Nat.div_le_self V d.val) 1).trans
    (Nat.add_le_add_right hV 1)
  have hχ1 : Qaf F χ 1=1 := by simp [Qaf,hF1]
  have hm := hglobal X (V/d.val+1) (H/d.val+1) K 1 hX hLX hY hKN hK hKX
    hwin.1 hwin.2.1 P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands
    W hW hWK hWR hWP hwin.2.2.1 hwin.2.2.2
    (Qaf F χ) hχ1 (Qcn F hFc χ) (hFb.Qaf χ) M hM
    (fun t ht => Qb0 hd q hq hqmax d χ t ht)
  apply QbT hC.le hR hd0 hdq (hdq.trans hqV) (hdq.trans hqH)
  simpa only [R,Nat.cast_one] using hm
end TPC
end OAI
namespace OAI
namespace TPC
lemma QbP {W q V H K : ℝ}
    (hW : 1 ≤ W) (hq : 1 ≤ q) (hqW : q ≤ W)
    (hK : (2*K+1)/V ≤ (W^4)⁻¹) (hH : W^3 ≤ H) :
    2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V)+Real.sqrt q*q/H ≤ 3/W := by
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := by linarith
  have hH0 : 0 < H := (pow_pos hW0 3).trans_le hH
  have hroot : Real.sqrt q ≤ W :=
    (Real.sqrt_le_self_iff.mpr (Or.inr hq)).trans hqW
  have hlog : 1+Real.log q ≤ W := by
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hlog0 : 0 ≤ 1+Real.log q := by linarith [Real.log_nonneg hq]
  have hfirst : 2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V) ≤ 2/W := by
    calc
      _ ≤ 2*Real.sqrt q*(1+Real.log q)*q*(W^4)⁻¹ :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ 2*W*W*W*(W^4)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hsecond : Real.sqrt q*q/H ≤ 1/W := by
    apply (div_le_iff₀ hH0).mpr
    calc
      _ ≤ W*W := mul_le_mul hroot hqW hq0.le hW0.le
      _ ≤ (1/W)*H := by
        rw [div_mul_eq_mul_div,one_mul]
        apply (le_div_iff₀ hW0).mpr
        simpa only [pow_succ,pow_two,pow_zero,one_mul] using hH
  calc
    _ ≤ 2/W+1/W := add_le_add hfirst hsecond
    _ = _ := by ring
lemma Qca {I C R W q V H K : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 1 ≤ W) (hq : 1 ≤ q) (hqW : q ≤ W)
    (hV : 0 < V) (hK : (2*K+1)/V ≤ (W^4)⁻¹) (hH : W^3 ≤ H)
    (hi : I ≤ Real.sqrt q*((1+Real.log q)*
      (4*C*V*H*R+2*q*(2*K+1)*H)+q*V)) :
    I ≤ V*H*(4*C*(Real.sqrt W*(1+Real.log W))*R+3/W) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := (pow_pos hW0 3).trans_le hH
  have hq0 : 0 < q := by linarith
  have hweight : Real.sqrt q*(1+Real.log q) ≤ Real.sqrt W*(1+Real.log W) := by
    apply mul_le_mul (Real.sqrt_le_sqrt hqW)
      (by linarith [Real.log_le_log hq0 hqW])
      (by linarith [Real.log_nonneg hq]) (Real.sqrt_nonneg W)
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight (show 0 ≤ 4*C by positivity)) hR
  have herr := QbP hW hq hqW hK hH
  calc
    I ≤ Real.sqrt q*((1+Real.log q)*(4*C*V*H*R+2*q*(2*K+1)*H)+q*V) := hi
    _ = V*H*(4*C*(Real.sqrt q*(1+Real.log q))*R+
        (2*Real.sqrt q*(1+Real.log q)*q*((2*K+1)/V)+Real.sqrt q*q/H)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hmain herr) (mul_nonneg hV.le hH0.le)
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qcg (B : ℕ → ℂ) (hB : OneBounded B)
    (X H : ℕ) (α U K : ℝ) (hsmall : (X:ℝ)*U ≤ K)
    (hlong : ∀ h : ℕ, 1 ≤ h → h ≤ H → U ≤ (h:ℝ) →
      Qab B X h α ≤ K) :
    ∀ h : ℕ, 1 ≤ h → h ≤ H → Qab B X h α ≤ K := by
  intro h hh hhH
  by_cases hu : U ≤ (h:ℝ)
  · exact hlong h hh hhH hu
  · exact (QcA B hB X h α).trans
      ((mul_le_mul_of_nonneg_left (le_of_not_ge hu) (Nat.cast_nonneg X)).trans hsmall)
theorem Qcf (B : ℕ → ℂ) (hB : OneBounded B)
    (X H : ℕ) (hH : 0 < H) (α β U K : ℝ) (hK : 0 ≤ K)
    (hsmall : (X:ℝ)*U ≤ K) (hphase : |β| *(H:ℝ) ≤ 2)
    (hlong : ∀ h : ℕ, 1 ≤ h → h ≤ H → U ≤ (h:ℝ) →
      Qab B X h α ≤ K) :
    Qab B X H (α+β) ≤ (1+4*Real.pi)*K := by
  apply (Qcc B X H hH α β K hK
    (Qcg B hB X H α U K hsmall hlong)).trans
  apply mul_le_mul_of_nonneg_right _ hK
  nlinarith [Real.pi_pos]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qcp
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → V ≤ 2*X → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 1 ≤ W → W ≤ K → W^9 ≤ Qaj P Q (1/100) → W^2 ≤ P →
      W^5 ≤ (H:ℝ) → (2*(K:ℝ)+1)/(V:ℝ) ≤ (W^4)⁻¹ →
      ∀ q : ℕ, 0 < q → q ≤ V → (q:ℝ) ≤ W → (q:ℝ) ≤ QaA X H₀ →
      (∀ d ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d) →
      (∀ h : ℕ, 1 ≤ h → h ≤ H → (H:ℝ)/W^2 ≤ h →
        ∀ d ∈ q.divisors, 4 ≤ h/d+1 ∧ h/d+1 ≤ K ∧
          W ≤ (h/d+1:ℕ) ∧ Q/(h/d+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → (∀ a b, 0 < a → 0 < b → F (a*b)=F a*F b) → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → Qav F X H₀ M → ∀ r : ℤ, ∀ β : ℝ,
      |β| *(H:ℝ) ≤ 2 →
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q+β) ≤
      (1+4*Real.pi)*(V:ℝ)*H*
        (4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W) := by
  obtain ⟨C,hC,N₀,hrational⟩ := Qcq hep
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hH hboundary q hq hqV hqW hqmax havoid hwindow
    F hF1 hFc hFb M hM hd r β hβ
  let R := Real.exp (-2*M/5)+
    Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := 4*C*(Real.sqrt W*(1+Real.log W))*R+3/W
  have hW0 : 0 < W := by linarith
  have hH0 : (0:ℝ) < H := (pow_pos hW0 5).trans_le hH
  have hV0 : (0:ℝ) < V := by exact_mod_cast hq.trans_le hqV
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hlog : 0 ≤ 1+Real.log W := by linarith [Real.log_nonneg hW]
  have hmain : 0 ≤ 4*C*(Real.sqrt W*(1+Real.log W))*R := by positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsmall : (V:ℝ)*((H:ℝ)/W^2) ≤ (V:ℝ)*H*ε := by
    have hsq : W ≤ W^2 := le_self_pow₀ hW (by decide)
    have hi : (W^2)⁻¹ ≤ W⁻¹ := inv_le_inv₀ (pow_pos hW0 2) hW0 |>.mpr hsq
    have he : W⁻¹ ≤ ε := by dsimp [ε]; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hW0]
    have hh := mul_le_mul_of_nonneg_left (hi.trans he) (Nat.cast_nonneg H)
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hh hV0.le
  have hp := Qcf _
    (QaE (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F hFb)
    V H (by exact_mod_cast hH0) ((r:ℝ)/q) β ((H:ℝ)/W^2) ((V:ℝ)*H*ε)
    (by positivity) hsmall hβ ?_
  · convert! hp using 1
    dsimp [ε,R]
    ring
  intro h hh hhH hu
  have hp3 : W^3 ≤ (h:ℝ) := by
    apply le_trans _ hu
    apply (le_div_iff₀ (pow_pos hW0 2)).mpr
    simpa only [←pow_add] using hH
  have hqh : q ≤ h := by
    have ht : (q:ℝ) ≤ h := hqW.trans ((le_self_pow₀ hW (by decide : 3≠0)).trans hp3)
    exact_mod_cast ht
  have hr := hrational X V h K H₀ hX hLX hV hKN hK hKX P Q hP hPQ hLP hLQ
    hbudget hres hQK J hJ hbands W hW hWK hWR hWP q hq hqV hqh hqmax havoid
    (hwindow h hh hhH hu) F hF1 hFc hFb M hM hd r
  have hn := Qca hC.le hR hW hq1 hqW hV0 hboundary hp3 hr
  have hhreal : (h:ℝ) ≤ H := by exact_mod_cast hhH
  calc
    _ ≤ (V:ℝ)*h*ε := hn
    _ ≤ _ := by gcongr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qa2 {P Q : ℝ} {J j p : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P)
    (hj : j ∈ Icc 1 J)
    (hp : p ∈ mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) : P < (p:ℝ) := by
  have hlo := QcU P Q 1 j (by decide) (mem_Icc.mp hj).1 hP hPQ hLP
  rw [QcB P Q (by linarith)] at hlo
  have hb := QcK (Real.exp_pos _).le (Real.exp_pos _).le hp
  exact hlo.trans_lt hb.1
lemma QbN {P Q : ℝ} {J d : ℕ}
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hLP : 1 < Real.log P)
    (hd : 0 < d) (hdP : (d:ℝ) ≤ P) :
    mrtPrimeAvoids ((Icc 1 J).biUnion
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) d := by
  apply Qbf _ hd
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  exact_mod_cast hdP.trans_lt (Qa2 hP hPQ hLP hj hp)
lemma QbU {F : ℕ → ℂ} {X H : ℕ} {M : ℝ}
    (hd : Qav F X H M) :
    Qav (mrtCompletePart F) X H M := by
  intro q hq hqmax χ t ht
  rw [QbA]
  exact hd q hq hqmax χ t ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QbW
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X V H K H₀ : ℕ,
      2 ≤ X → 1 ≤ Real.log (X:ℝ) → H ≤ V → N₀ ≤ K → 1 ≤ K →
      Real.sqrt (X:ℝ) ≤ K →
      ∀ P Q : ℝ, 2 ≤ P → P ≤ Q → 2 ≤ Real.log P → 1 ≤ Real.log Q →
      8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P →
      2 ≤ Qaj P Q (1/100) → 2*Q ≤ K →
      ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, K ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
      ∀ W : ℝ, 2 ≤ W → W ≤ K → W^9 ≤ Qaj P Q (1/100) → W^5 ≤ P →
      W^250 ≤ (H:ℝ) →
      (∀ d : ℕ, 0 < d → d ≤ Qak W →
        V/d+1 ≤ 2*X ∧ (2*(K:ℝ)+1)/(V/d+1:ℕ) ≤ (W^4)⁻¹) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ W → (q:ℝ) ≤ QaA X H₀ →
      (∀ d : ℕ, 0 < d → d ≤ Qak W → q ≤ V/d+1 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ H/d+1 → ((H/d+1:ℕ):ℝ)/W^2 ≤ k →
          ∀ b ∈ q.divisors, 4 ≤ k/b+1 ∧ k/b+1 ≤ K ∧
            W ≤ (k/b+1:ℕ) ∧ Q/(k/b+1:ℕ) ≤ W^7) →
      ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      ∀ M : ℝ, 0 ≤ M → Qav F X H₀ M → ∀ r : ℤ, ∀ β : ℝ,
      |β| *(H:ℝ) ≤ 1 →
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) V H ((r:ℝ)/q+β) ≤
      Qah*(V:ℝ)*H*
        (4*(1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W)+
          5*W^(-5/4:ℝ)) := by
  obtain ⟨C,hC,N₀,hmajor⟩ := Qcp hep
  refine ⟨C,hC,N₀,?_⟩
  intro X V H K H₀ hX hLX hHV hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK
    J hJ hbands W hW hWK hWR hWP hH houter q hq hqW hqmax hwindow
    F hF1 hFm hFb M hM hd r β hβ
  have hCB : 0 < Qah := Real.exp_pos _
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨hD,hDH,hDover,hDtail⟩ := Qc0 hW hH
  have hWP2 : W^2 ≤ P := (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤5)).trans hWP
  let R := Real.exp (-2*M/5)+Real.sqrt
    (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹
  let ε := (1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*R+3/W)
  have hlog : 0 ≤ 1+Real.log W := by linarith [Real.log_nonneg hW1]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hp : ∀ j ∈ Icc 1 J, ∀ p ∈ mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j),
      Qak W < p := by
    intro j hj p hp
    have hlow := Qa2 hP hPQ (by linarith) hj hp
    exact_mod_cast (QaF hW).2.2.trans_lt (hWP.trans_lt hlow)
  have hav : ∀ b ∈ q.divisors, mrtPrimeAvoids ((Icc 1 J).biUnion
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))) b := by
    intro b hb
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 hq
    have hbq : b ≤ q := Nat.le_of_dvd hq (Nat.mem_divisors.mp hb).1
    apply QbN hP hPQ (by linarith) hb0
    exact (show (b:ℝ) ≤ q by exact_mod_cast hbq).trans (hqW.trans
      ((le_self_pow₀ hW1 (by decide : (5:ℕ)≠0)).trans hWP))
  have hm := Qdd (Icc 1 J)
    (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j))
    (fun _ _ _ hp => QaW hp) F hFm hFb hF1 V H (Qak W)
    hD hDH hHV hp ((r:ℝ)/q+β) ε hε ?_
  · have ht : (Qak W:ℝ)/H+
        2*(Qak W:ℝ)^(-(1/4:ℝ)) ≤ 5*W^(-5/4:ℝ) := by linarith
    calc
      _ ≤ Qah*(V:ℝ)*H*(4*ε+
          (Qak W:ℝ)/H+2*(Qak W:ℝ)^(-(1/4:ℝ))) := hm
      _ ≤ Qah*(V:ℝ)*H*(4*ε+5*W^(-5/4:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [ht]
      _ = _ := by dsimp [ε,R]; ring
  intro d hdD
  obtain ⟨hdI,hdD⟩ := mem_filter.mp hdD
  have hd0 : 0 < d := (mem_Icc.mp hdI).1
  have hdW : (d:ℝ) ≤ W^5 :=
    (show (d:ℝ) ≤ Qak W by exact_mod_cast hdD).trans
      (QaF hW).2.2
  have hdH : d ≤ H := hdD.trans hDH
  have hHp : W^5 ≤ ((H/d+1:ℕ):ℝ) := by
    have hb := Qbj hW1 hH hd0 hdW
      (show (H:ℝ)/W^2 ≤ H from div_le_self (Nat.cast_nonneg H) (one_le_pow₀ hW1))
    exact (pow_le_pow_right₀ hW1 (by norm_num : (5:ℕ)≤243)).trans hb
  have hβd : |(d:ℝ)*β| *((H/d+1:ℕ):ℝ) ≤ 2 := by
    have hlen := QaI hd0 hdH
    have hdr : (0:ℝ) < d := by exact_mod_cast hd0
    rw [abs_mul,abs_of_pos hdr]
    calc
      _ = |β| *((d:ℝ)*(H/d+1:ℕ)) := by ring
      _ ≤ |β| *(2*(H:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg β)
        calc
          (d:ℝ)*(H/d+1:ℕ) ≤ (d:ℝ)*(2*((H:ℝ)/d)) :=
            mul_le_mul_of_nonneg_left hlen hdr.le
          _ = _ := by field_simp
      _ ≤ _ := by nlinarith
  have hFcomp1 : mrtCompletePart F 1=1 := QaL _
  have hi := hmajor X (V/d+1) (H/d+1) K H₀ hX hLX (houter d hd0 hdD).1
    hKN hK hKX P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands W hW1 hWK hWR hWP2
    hHp (houter d hd0 hdD).2 q hq (hwindow d hd0 hdD).1 hqW hqmax hav
    (hwindow d hd0 hdD).2 (mrtCompletePart F) hFcomp1
    (fun a b ha hb => QcC F ha hb) (QaU F hFb)
    M hM (QbU hd) (d*(r:ℤ)) ((d:ℝ)*β) hβd
  have hphase : (d:ℝ)*((r:ℝ)/q+β) = ((d*(r:ℤ):ℤ):ℝ)/q+(d:ℝ)*β := by
    push_cast
    ring
  rw [hphase]
  simpa only [ε,R,mul_assoc,mul_left_comm,mul_comm] using hi
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qcd {W : ℝ} (hW : 1 ≤ W) :
    W⁻¹ ≤ Qal W ∧ W^(-5/4:ℝ) ≤ Qal W := by
  have hW0 : 0 < W := by linarith
  have hi : W⁻¹ ≤ Qal W := by
    calc
      _ = W^(-1:ℝ) := (Real.rpow_neg_one W).symm
      _ ≤ W^(-1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW])
  refine ⟨hi,?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hW (show (-5/4:ℝ) ≤ -1 by norm_num)).trans
    (by simpa only [Real.rpow_neg_one] using hi)
theorem QbV (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ H M : ℝ, 1 ≤ Real.log H →
      1 ≤ Real.log (Real.log H) → 0 ≤ M →
      let W := Qat L H M
      Qah*(4*(1+4*Real.pi)*(4*C*(Real.sqrt W*(1+Real.log W))*
        (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹)+3/W)+
        5*W^(-5/4:ℝ)) ≤
      (2500*Qah*(C+1)*(1+4*Real.pi))*
        (Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)) := by
  filter_upwards [Qcs,Qa5,
    eventually_ge_atTop (1:ℝ)] with L henergy hparameter hL
  intro H M hH hHH hM
  dsimp only
  let W := Qat L H M
  let E := Real.exp (-M/20)+Real.log (Real.log H)/Real.log H+L^(-1/700:ℝ)
  obtain ⟨hW,hWH,hWL,hWM⟩ := Qa4 hL hH hM
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hk : Qal W ≤ 21*E := by
    have hh := hparameter H M hH hHH hM
    have he := Real.exp_pos (-M/20)
    have hl : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hshort : 0 ≤ Real.log (Real.log H)/Real.log H := by positivity
    rw [mul_div_assoc] at hh
    dsimp only [E,W]
    linarith
  have he : Real.sqrt W*(1+Real.log W)*
      (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤ 122*E := by
    have hh := henergy W M hW hWL hM hWM
    have hexp := Real.exp_pos (-M/20)
    have hl : 0 ≤ L^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hshort : 0 ≤ Real.log (Real.log H)/Real.log H := by positivity
    dsimp only [E] at *
    linarith
  obtain ⟨hinv,hpow⟩ := Qcd hW
  have hi : 1/W ≤ 21*E := by simpa only [one_div] using hinv.trans hk
  have hp : W^(-5/4:ℝ) ≤ 21*E := hpow.trans hk
  have hb : 0 < Qah := Real.exp_pos _
  have ht : 0 < 1+4*Real.pi := by positivity
  calc
    _ ≤ Qah*(4*(1+4*Real.pi)*(4*C*(122*E)+3*(21*E))+5*(21*E)) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*C by positivity)
      have hm' : 4*C*(Real.sqrt W*(1+Real.log W))*
          (Real.exp (-2*M/5)+Real.sqrt (Real.log L/L^(1/80:ℝ))+W⁻¹) ≤ 4*C*(122*E) := by
        simpa only [mul_assoc] using hm
      have hmain := mul_le_mul_of_nonneg_left
        (add_le_add hm' (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤3)))
        (show 0 ≤ 4*(1+4*Real.pi) by positivity)
      have htail := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤5)
      have hs := add_le_add hmain htail
      convert! hs using 1
      ring
    _ ≤ _ := by
      have hc : (4*(1+4*Real.pi)*(4*C*122+3*21)+5*21) ≤
          2500*(C+1)*(1+4*Real.pi) := by nlinarith [Real.pi_pos]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hE) hb.le
      convert! hm using 1 <;> ring
lemma Qch {A C B x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : C*A ≤ B) : C*x*y*A ≤ B*x*y := by
  calc
    _ = (C*A)*x*y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbn (F : ℕ → ℂ) (a b v : ℕ) (α : ℝ) :
    Qaa F (a+b) α v =
      Qaa F a α v + Qaa F b α (v+a:ℕ) := by
  simp only [Qau, sum_Icc_shift]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [Nat.add_assoc]
lemma QdC (F : ℕ → ℂ) (h K v : ℕ) (α : ℝ) :
    Qaa F (K*h) α v =
      ∑ j ∈ range K, Qaa F h α (v+j*h:ℕ) := by
  induction K with
  | zero =>
    simp only [zero_mul, Qau, sum_Icc_shift, sum_range_zero]
  | succ K ih =>
    rw [show (K+1)*h = K*h+h by ring, Qbn, ih, sum_range_succ]
lemma QdB (F : ℕ → ℂ) (hF : OneBounded F)
    (H h v : ℕ) (hh : 0 < h) (α : ℝ) :
    ‖Qaa F H α v‖ ≤
      (∑ j ∈ range (H/h), ‖Qaa F h α (v+j*h:ℕ)‖)+(h:ℝ) := by
  have he : H = (H/h)*h+H%h := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod H h).symm
  have hs := Qbn F ((H/h)*h) (H%h) v α
  rw [← he] at hs
  have hsum : ‖∑ j ∈ range (H/h), Qaa F h α (v+j*h:ℕ)‖ ≤
      ∑ j ∈ range (H/h), ‖Qaa F h α (v+j*h:ℕ)‖ :=
    norm_sum_le _ _
  have hrest₀ : ‖Qaa F (H%h) α (v+(H/h)*h:ℕ)‖ ≤ (H%h:ℕ) :=
    QaN F hF (H%h) (v+(H/h)*h) α
  have hrest : ‖Qaa F (H%h) α (v+(H/h)*h:ℕ)‖ ≤ (h:ℝ) :=
    hrest₀.trans (by exact_mod_cast (Nat.mod_lt H hh).le)
  rw [hs, QdC]
  exact (norm_add_le _ _).trans (add_le_add hsum hrest)
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qap (H : ℕ) (W : ℝ) : ℕ := ⌊(H : ℝ) / W⌋₊
lemma QaH {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    0 < Qap H W ∧ Qap H W ≤ H ∧
      (H : ℝ) / W ^ (2 : ℕ) ≤ (Qap H W : ℝ) ∧
      (Qap H W : ℝ) ≤ (H : ℝ) / W := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hH0 : (0 : ℝ) < H := (pow_pos hW0 250).trans_le hH
  have hp : W ^ (2 : ℕ) ≤ (H : ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (2 : ℕ) ≤ 250)).trans hH
  have hWsq : 2 * W ≤ W ^ (2 : ℕ) := by nlinarith
  have htwo : (2 : ℝ) ≤ (H : ℝ) / W :=
    (le_div_iff₀ hW0).mpr (hWsq.trans hp)
  have hfloor := Nat.lt_floor_add_one ((H : ℝ) / W)
  have hlow : ((H : ℝ) / W) / 2 ≤ (Qap H W : ℝ) := by
    change (H : ℝ) / W / 2 ≤ (⌊(H : ℝ) / W⌋₊ : ℝ)
    linarith
  have hupper : (Qap H W : ℝ) ≤ (H : ℝ) / W :=
    Nat.floor_le (div_nonneg hH0.le hW0.le)
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_, ?_, hupper⟩
  · have hh := hupper.trans (div_le_self hH0.le hW1)
    exact_mod_cast hh
  · calc
      _ ≤ (H : ℝ) / (2 * W) :=
        div_le_div_of_nonneg_left hH0.le (by positivity) hWsq
      _ = ((H : ℝ) / W) / 2 := by ring
      _ ≤ _ := hlow
lemma QcR {H : ℕ} {W : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) :
    (Qap H W : ℝ) / H ≤ W ^ (-(1 / 4 : ℝ)) := by
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (pow_pos hW0 250).trans_le hH
  have hupper := (QaH hW hH).2.2.2
  calc
    _ ≤ ((H : ℝ) / W) / H := div_le_div_of_nonneg_right hupper hH0.le
    _ = W ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
lemma QcQ {H q : ℕ} {W β : ℝ}
    (hW : 2 ≤ W) (hH : W ^ (250 : ℕ) ≤ (H : ℝ)) (hq : 0 < q)
    (hβ : |β| ≤ W / ((H : ℝ) * q)) :
    |β| * (Qap H W : ℝ) ≤ 1 / (q : ℝ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : (0 : ℝ) < H := (pow_pos hW0 250).trans_le hH
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := (QaH hW hH).2.2.2
  calc
    _ ≤ (W / ((H : ℝ) * q)) * ((H : ℝ) / W) :=
      mul_le_mul hβ hh (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QcO {W : ℝ} {d b : ℕ}
    (hW : 0 ≤ W) (hd : (d : ℝ) ≤ W ^ (5 : ℕ)) (hb : (b : ℝ) ≤ W) :
    ((d * b : ℕ) : ℝ) ≤ W ^ (6 : ℕ) := by
  push_cast
  calc
    (d : ℝ) * b ≤ W ^ (5 : ℕ) * W :=
      mul_le_mul hd hb (Nat.cast_nonneg b) (pow_nonneg hW _)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qbl (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ (n/d+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_lt
  apply (div_lt_iff₀ hdr).mpr
  have hh : (n:ℝ) < (d:ℝ)*(n/d+1:ℕ) := by
    exact_mod_cast Nat.lt_mul_div_succ n hd
  simpa only [mul_comm] using hh
lemma Qds {W H : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hd : 0 < d) (hb : 0 < b)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    H/(W^4*(d:ℝ)*(b:ℝ)) ≤ (k/b+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hfirst : (H/W^2)/(d:ℝ) ≤ (h/d+1:ℕ) :=
    (div_le_div_of_nonneg_right hh hdr.le).trans (Qbl h d hd)
  have hsecond : ((H/W^2)/(d:ℝ))/W^2 ≤ (k:ℝ) :=
    (div_le_div_of_nonneg_right hfirst (pow_nonneg hW.le _)).trans hk
  have hthird := (div_le_div_of_nonneg_right hsecond hbr.le).trans
    (Qbl k b hb)
  calc
    H/(W^4*(d:ℝ)*(b:ℝ)) = (((H/W^2)/(d:ℝ))/W^2)/(b:ℝ) := by
      simp only [div_div]
      congr 1
      ring
    _ ≤ _ := hthird
lemma Qbm {W H : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hH : 0 ≤ H) (hd : 0 < d) (hb : 0 < b)
    (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    H/W^10 ≤ (k/b+1:ℕ) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hdb := QcO hW.le hdW hbW
  have hden : W^4*(d:ℝ)*(b:ℝ) ≤ W^10 := by
    calc
      _ = W^4*((d*b:ℕ):ℝ) := by push_cast; ring
      _ ≤ W^4*W^6 := mul_le_mul_of_nonneg_left hdb (pow_nonneg hW.le _)
      _ = _ := by ring
  exact (div_le_div_of_nonneg_left hH (by positivity) hden).trans
    (Qds hW hd hb hh hk)
lemma Qdr {W H : ℝ} {h k d b : ℕ}
    (hW : 1 ≤ W) (hH : W^250 ≤ H) (hd : 0 < d) (hb : 0 < b)
    (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    W^240 ≤ (k/b+1:ℕ) := by
  have hW0 : 0 < W := by linarith
  have hH0 : 0 ≤ H := (pow_nonneg hW0.le 250).trans hH
  calc
    W^240 = W^250/W^10 := by
      rw [show (250:ℕ)=240+10 by decide,pow_add]
      exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hW0.ne')).symm
    _ ≤ H/W^10 := div_le_div_of_nonneg_right hH (pow_nonneg hW0.le _)
    _ ≤ _ := Qbm hW0 hH0 hd hb hdW hbW hh hk
lemma Qdt {W H Q : ℝ} {h k d b : ℕ}
    (hW : 0 < W) (hH : 0 ≤ H) (hQ : Q ≤ H/W^3)
    (hd : 0 < d) (hb : 0 < b) (hdW : (d:ℝ) ≤ W^5) (hbW : (b:ℝ) ≤ W)
    (hh : H/W^2 ≤ (h:ℝ)) (hk : ((h/d+1:ℕ):ℝ)/W^2 ≤ (k:ℝ)) :
    Q/(k/b+1:ℕ) ≤ W^7 := by
  have hlen := Qbm hW hH hd hb hdW hbW hh hk
  have hlen0 : (0:ℝ) < (k/b+1:ℕ) := by positivity
  apply (div_le_iff₀ hlen0).mpr
  calc
    Q ≤ H/W^3 := hQ
    _ = W^7*(H/W^10) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (pow_nonneg hW.le _)
lemma Qdu {H h k d b : ℕ}
    (hh : h ≤ H) (hk : k ≤ h/d+1) : k/b+1 ≤ H+2 := by
  have hb := Nat.div_le_self k b
  have hd := Nat.div_le_self h d
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def mrtWorkingCap (W : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt W / 2)⌋₊
noncomputable def Qaw (H : ℕ) (W : ℝ) : ℕ :=
  if (H : ℝ) ≤ Real.exp (Real.sqrt W) then H else mrtWorkingCap W
lemma Qbp (W : ℝ) :
    (mrtWorkingCap W : ℝ) ≤ Real.exp (Real.sqrt W / 2) :=
  Nat.floor_le (Real.exp_pos _).le
theorem QdG (a : ℕ) :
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
lemma QdI {H : ℕ} {W : ℝ} :
    Qaw H W ≤ H := by
  unfold Qaw
  split_ifs with h
  · exact le_rfl
  · have hh : (mrtWorkingCap W : ℝ) ≤ H :=
      (Qbp W).trans
        ((Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W])).trans (le_of_not_ge h))
    exact_mod_cast hh
lemma mrt_working_length_exp_upper (H : ℕ) (W : ℝ) :
    (Qaw H W : ℝ) ≤ Real.exp (Real.sqrt W) := by
  unfold Qaw
  split_ifs with h
  · exact h
  · exact (Qbp W).trans
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg W]))
lemma QdH {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1 : ℝ) < Qaw H W) :
    Real.log (Real.log (Qaw H W : ℝ)) ≤ (1 / 2 : ℝ) * Real.log W := by
  have hpos : (0 : ℝ) < Qaw H W := by linarith
  have hlpos := Real.log_pos hH
  have hlog := Real.log_le_log hpos (mrt_working_length_exp_upper H W)
  rw [Real.log_exp] at hlog
  have hh := Real.log_le_log hlpos hlog
  rw [Real.log_sqrt hW.le] at hh
  linarith
theorem QdJ (a : ℕ) :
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
noncomputable def Qag (H : ℕ) (W : ℝ) : ℕ :=
  Qaw H (W^(2/5:ℝ))
lemma Qcy {W : ℝ} (hW : 0 ≤ W) :
    Real.sqrt (W^(2/5:ℝ))=W^(1/5:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hW]
  norm_num
lemma Qcw (H : ℕ) (W : ℝ) :
    Qag H W ≤ H := QdI
lemma Qa9 {H : ℕ} {W : ℝ}
    (hW : 0 < W) (hH : (1:ℝ) < Qag H W) :
    Real.log (Real.log (Qag H W:ℝ)) ≤ (1/5:ℝ)*Real.log W := by
  have hh := QdH (Real.rpow_pos_of_pos hW (2/5)) hH
  rw [Real.log_rpow hW] at hh
  dsimp only [Qag]
  linarith
lemma Qa8 (H : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (Qag H W:ℝ) ≤ Real.exp (W^(1/5:ℝ)) := by
  simpa only [Qag,Qcy hW] using
    mrt_working_length_exp_upper H (W^(2/5:ℝ))
theorem Qba (a : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) →
      W ≤ Real.log (H:ℝ)^5 → W^a ≤ (Qag H W:ℝ) := by
  have ht : Tendsto (fun W:ℝ => W^(2/5:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually (QdG (5*a)),
    QdJ a,eventually_ge_atTop (1:ℝ)] with W hcap horiginal hW
  intro H hH hlog hWH
  have hW0 : 0 < W := by linarith
  have hc : W^a ≤ (mrtWorkingCap (W^(2/5:ℝ)):ℝ) := by
    apply le_trans _ hcap
    rw [← Real.rpow_mul_natCast hW0.le (2/5:ℝ) (5*a)]
    rw [show (2/5:ℝ)*(5*a:ℕ)=(2:ℝ)*a by push_cast; ring]
    rw [Real.rpow_mul_natCast hW0.le,Real.rpow_two]
    exact pow_le_pow_left₀ hW0.le (by nlinarith) a
  unfold Qag Qaw
  split_ifs
  · exact horiginal H (by exact_mod_cast hH) hlog hWH
  · exact hc
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qbq :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ H : ℕ, Qag H W+2 ≤ ⌈Real.sqrt (X:ℝ)⌉₊ := by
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
  have hsize : (Qag H W:ℝ) ≤ Real.exp (Real.log (X:ℝ)/4) :=
    (Qa8 H (by linarith)).trans (Real.exp_le_exp.mpr hroot)
  have he : (Real.exp (Real.log (X:ℝ)/4))^2=Real.sqrt (X:ℝ) := by
    rw [pow_two,← Real.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hX0]
    congr 1
    ring
  have htwo : 2 ≤ Real.exp (Real.log (X:ℝ)/4) := by
    linarith [Real.add_one_le_exp (Real.log (X:ℝ)/4)]
  have hsum : (Qag H W:ℝ)+2 ≤ Real.sqrt (X:ℝ) := by
    nlinarith
  have hh := hsum.trans (Nat.le_ceil (Real.sqrt (X:ℝ)))
  exact_mod_cast hh
theorem QdN :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ W^5 →
      ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)/(X/d+1:ℕ) ≤ (W^4)⁻¹ := by
  have hb := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/5 by norm_num)
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (2:ℕ)]
    with X hb hL hX
  intro W hW hWX d hd hdW
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0< X by omega)
  have hL0 : 0 < Real.log (X:ℝ) := by linarith
  have hW0 : 0 < W := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤ X by omega))),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hX0.le _)] at hb
  have hfive : 5*Real.log (X:ℝ) ≤ Real.sqrt (X:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    linarith
  have hs1 : 1 ≤ Real.sqrt (X:ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤ X by omega))
  have hceil : (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) ≤ 2*Real.sqrt (X:ℝ) := by
    have hh := Nat.ceil_lt_add_one (Real.sqrt_nonneg (X:ℝ))
    linarith
  have hnum : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ) ≤ 5*Real.sqrt (X:ℝ) := by
    push_cast
    linarith
  have hW9 : W^9 ≤ Real.log (X:ℝ) := by
    calc
      _ ≤ ((Real.log (X:ℝ))^(1/125:ℝ))^9 :=
        pow_le_pow_left₀ hW0.le hWX 9
      _ = (Real.log (X:ℝ))^(9/125:ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          hL (show (9/125:ℝ)≤1 by norm_num)
  have hd4 : (d:ℝ)*W^4 ≤ Real.log (X:ℝ) := by
    calc
      _ ≤ W^5*W^4 := mul_le_mul_of_nonneg_right hdW (pow_nonneg hW0.le _)
      _ = W^9 := by ring
      _ ≤ _ := hW9
  have hprod : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)*W^4*(d:ℝ) ≤ X := by
    calc
      _ ≤ (5*Real.sqrt (X:ℝ))*W^4*(d:ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum (pow_nonneg hW0.le _)) hd0.le
      _ = (5*Real.sqrt (X:ℝ))*((d:ℝ)*W^4) := by ring
      _ ≤ (5*Real.sqrt (X:ℝ))*Real.log (X:ℝ) :=
        mul_le_mul_of_nonneg_left hd4 (by positivity)
      _ ≤ (Real.sqrt (X:ℝ))^2 := by nlinarith [Real.sqrt_nonneg (X:ℝ)]
      _ = _ := Real.sq_sqrt hX0.le
  have hquot : (X:ℝ)/d < (X/d+1:ℕ) := by
    apply (div_lt_iff₀ hd0).mpr
    have hh : (X:ℝ) < (d:ℝ)*(X/d+1:ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ X hd
    simpa only [mul_comm] using hh
  have hmul : ((2*⌈Real.sqrt (X:ℝ)⌉₊+1:ℕ):ℝ)*W^4 ≤ (X/d+1:ℕ) :=
    ((le_div_iff₀ hd0).mpr hprod).trans hquot.le
  have hden : (0:ℝ) < (X/d+1:ℕ) := by positivity
  calc
    _ ≤ (((X/d+1:ℕ):ℝ)/W^4)/(X/d+1:ℕ) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos hW0 4)).mpr hmul) hden.le
    _ = _ := by field_simp [hden.ne',hW0.ne']
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbX {X V K : ℕ} {W : ℝ}
    (hXV : X ≤ V) (hVX : V+1 ≤ 2*X)
    (hboundary : ∀ d : ℕ, 0 < d → d ≤ Qak W →
      (2*(K:ℝ)+1)/(X/d+1:ℕ) ≤ (W^4)⁻¹) :
    ∀ d : ℕ, 0 < d → d ≤ Qak W →
      V/d+1 ≤ 2*X ∧ (2*(K:ℝ)+1)/(V/d+1:ℕ) ≤ (W^4)⁻¹ := by
  intro d hd hdD
  refine ⟨(Nat.add_le_add_right (Nat.div_le_self V d) 1).trans hVX,?_⟩
  apply le_trans _ (hboundary d hd hdD)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right hXV) 1
lemma QbY {H h K V q : ℕ} {W Q : ℝ}
    (hW : 2 ≤ W) (hH : W^252 ≤ (H:ℝ))
    (hh : (H:ℝ)/W^2 ≤ h) (hhH : h ≤ H) (hhV : h ≤ V)
    (hHK : H+2 ≤ K) (hQ : Q ≤ (H:ℝ)/W^3) (hq : 0 < q) (hqW : (q:ℝ) ≤ W) :
    W^250 ≤ (h:ℝ) ∧
    ∀ d : ℕ, 0 < d → d ≤ Qak W →
      q ≤ V/d+1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ h/d+1 →
        ((h/d+1:ℕ):ℝ)/W^2 ≤ k → ∀ b ∈ q.divisors,
          4 ≤ k/b+1 ∧ k/b+1 ≤ K ∧ W ≤ (k/b+1:ℕ) ∧ Q/(k/b+1:ℕ) ≤ W^7 := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hH0 : 0 ≤ (H:ℝ) := Nat.cast_nonneg H
  have hbase : W^250 ≤ (H:ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (250:ℕ)≤252)).trans hH
  have hlarge : W^250 ≤ (h:ℝ) := by
    apply le_trans _ hh
    apply (le_div_iff₀ (pow_pos hW0 2)).mpr
    simpa only [←pow_add] using hH
  refine ⟨hlarge,?_⟩
  intro d hd hdD
  have hdW : (d:ℝ) ≤ W^5 :=
    (show (d:ℝ) ≤ Qak W by exact_mod_cast hdD).trans
      (QaF hW).2.2
  have hqV : q ≤ V/d+1 := by
    have hlen := Qbj hW1 hbase hd hdW hh
    have hsmall : (q:ℝ) ≤ W^243 := hqW.trans (le_self_pow₀ hW1 (by decide))
    have hqhd : q ≤ h/d+1 := by exact_mod_cast hsmall.trans hlen
    exact hqhd.trans (Nat.add_le_add_right (Nat.div_le_div_right hhV) 1)
  refine ⟨hqV,?_⟩
  intro k _ hkh hkl b hb
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 hq
  have hbW : (b:ℝ) ≤ W :=
    (show (b:ℝ) ≤ q by exact_mod_cast Nat.le_of_dvd hq (Nat.mem_divisors.mp hb).1).trans hqW
  have hlen := Qdr hW1 hbase hd hb0 hdW hbW hh hkl
  have hWlen : W ≤ (k/b+1:ℕ) := (le_self_pow₀ hW1 (by decide : (240:ℕ)≠0)).trans hlen
  have hfour : 4 ≤ (k/b+1:ℕ) := by
    have hfourpow : (4:ℝ) ≤ W^240 := by
      have hs : (4:ℝ) ≤ W^2 := by nlinarith
      exact hs.trans (pow_le_pow_right₀ hW1 (by norm_num : (2:ℕ)≤240))
    exact_mod_cast hfourpow.trans hlen
  exact ⟨hfour,(Qdu hhH hkh).trans hHK,hWlen,
    Qdt hW0 hH0 hQ hd hb0 hdW hbW hh hkl⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qct (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 10 ≤ Real.log W) (hW0 : 0 < W)
    (hQ : 1 < Q) (hQH : Q ≤ Qag H W) :
    8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 100 : ℝ) * Real.log (W ^ A) := by
  have hh : (1 : ℝ) < Qag H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (Qa9 hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (show 0 ≤ Real.log W by linarith)
  rw [Real.log_pow]
  nlinarith
lemma Qcu (A : ℕ) (hA : 500000 ≤ A)
    {H : ℕ} {W Q : ℝ} (hW : 1 ≤ W) (hQ : 1 < Q)
    (hQH : Q ≤ Qag H W) :
    W ^ (100 : ℕ) ≤ Qaj (W ^ A) Q (1 / 100) := by
  have hW0 : 0 < W := by linarith
  have hh : (1 : ℝ) < Qag H W := hQ.trans_le hQH
  have hlog := Real.log_le_log (Real.log_pos hQ)
    (Real.log_le_log (by linarith : 0 < Q) hQH)
  have hb := hlog.trans (Qa9 hW0 hh)
  have hAr : (500000 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAr (Real.log_nonneg hW)
  rw [show W ^ (100 : ℕ) = Real.exp ((100 : ℝ) * Real.log W) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hW0]
    congr 1
    ring, Qaj, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_nonneg hW]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma Qdx :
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
lemma Qdw :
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
lemma Qdz {X n : ℕ} (hX : 2 ≤ X)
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
theorem Qdy :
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
  filter_upwards [hlog.eventually Qdx,
    hlog.eventually Qdw,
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
  obtain ⟨J,hJ,hlo,hnext,hup⟩ := Qdo hP hQ hQU htarget
    (halt P Q hQ hbudget)
  have hlow : 200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) := by
    linarith
  refine ⟨J,hJ,hlow,hnext,hup,?_⟩
  intro n hn hnX
  obtain ⟨hln,hroot⟩ := Qdz (by omega : 2≤ X) hn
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
theorem QdM :
    ∀ᶠ W : ℝ in atTop, 2 ≤ W ∧ ∀ H : ℕ, 0 < H →
      1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
      let P := W^(500000:ℕ)
      let Q := (Qag H W:ℝ)/W^3
      2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ Qaj P Q (1/100) ∧
        2 ≤ Qaj P Q (1/100) := by
  filter_upwards [Qba 500003,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (10:ℝ))]
    with W hpower hW hlog
  refine ⟨hW,?_⟩
  intro H hH hLH hWH
  let P := W^(500000:ℕ)
  let Q := (Qag H W:ℝ)/W^3
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hlarge := hpower H hH hLH hWH
  have hP : 2 ≤ P := hW.trans (le_self_pow₀ hW1 (by decide))
  have hPQ : P ≤ Q := by
    apply (le_div_iff₀ (pow_pos hW0 3)).mpr
    change W^500000*W^3 ≤ (Qag H W:ℝ)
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
  have hQH : Q ≤ (Qag H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  have hbudget := Qct 500000 le_rfl hlog hW0 hQ hQH
  have hres := Qcu 500000 le_rfl hW1 hQ hQH
  exact ⟨hP,hPQ,hLP,hLQ,hbudget,hres,
    (hW.trans (le_self_pow₀ hW1 (by decide))).trans hres⟩
theorem QdK :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℝ, 2 ≤ W →
      W ≤ (Real.log (X:ℝ))^(1/125:ℝ) → ∀ H : ℕ,
      let Q := (Qag H W:ℝ)/W^3
      0 < Q → Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧
        2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ)<623/1250 by norm_num)).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [hlog.eventually hp,hlog.eventually (eventually_ge_atTop (1:ℝ)),
    Qbq] with X hp hL hlength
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
  have hQH : (Qag H W:ℝ)/W^3 ≤ (Qag H W:ℝ) :=
    div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hW1)
  constructor
  · have hh := Real.log_le_log hQ
      (hQH.trans (Qa8 H hW0.le))
    rw [Real.log_exp] at hh
    exact hh.trans hroot
  · have hW3 : (2:ℝ) ≤ W^3 := hW.trans (le_self_pow₀ hW1 (by decide))
    have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg (Qag H W))
      (by norm_num : (0:ℝ)<2) hW3
    have hc : (Qag H W:ℝ)+2 ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ) := by
      exact_mod_cast hlength W hW1 hWX H
    linarith
theorem QdL :
    ∃ W₀ : ℝ, ∃ X₀ : ℕ, ∀ W : ℝ, W₀ ≤ W →
    ∀ H : ℕ, 0 < H → 1 ≤ Real.log (H:ℝ) → W ≤ Real.log (H:ℝ)^5 →
    ∀ X : ℕ, X₀ ≤ X → W ≤ (Real.log (X:ℝ))^(1/125:ℝ) →
      let P := W^(500000:ℕ)
      let Q := (Qag H W:ℝ)/W^3
      (2 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
        8192*(Real.log (Real.log Q)+1) ≤ (1/100:ℝ)*Real.log P ∧
        W^100 ≤ Qaj P Q (1/100) ∧ 2 ≤ Qaj P Q (1/100)) ∧
      (Real.log Q ≤ Real.sqrt (Real.log X)/2 ∧ 2*Q ≤ (⌈Real.sqrt (X:ℝ)⌉₊:ℝ)) ∧
      ∃ J : ℕ, 1 ≤ J ∧
        200*Real.log (Real.log (4*(X:ℝ)))+1 ≤ Real.log (mrtBandLower P Q J) ∧
        Real.sqrt (Real.log X)/2 < Real.log (mrtBandUpper Q (J+1)) ∧
        (∀ i ∈ Icc 1 J, Real.log (mrtBandUpper Q i) ≤ Real.sqrt (Real.log X)/2) ∧
        ∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 4*X →
          200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
          ∀ i ∈ Icc 1 J, mrtBandUpper Q i ≤ Real.exp (Real.sqrt (Real.log n)) := by
  obtain ⟨W₀,hW₀⟩ := Filter.eventually_atTop.mp QdM
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp
    (QdK.and Qdy)
  refine ⟨W₀,X₀,?_⟩
  intro W hW H hH hLH hWH X hX hWX
  have hw := hW₀ W hW
  have hb := hw.2 H hH hLH hWH
  let P := W^(500000:ℕ)
  let Q := (Qag H W:ℝ)/W^3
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
lemma QdE {H h j : ℕ} (hj : j ∈ range (H/h)) :
    j*h ≤ H-h := by
  have hs : (j+1)*h ≤ H :=
    (Nat.mul_le_mul_right h (Nat.succ_le_of_lt (mem_range.mp hj))).trans
      (Nat.div_mul_le_self H h)
  rw [Nat.add_mul,one_mul] at hs
  omega
theorem QdA (F : ℕ → ℂ) (hF : OneBounded F)
    (X H h : ℕ) (hh : 0 < h) (hhH : h ≤ H) (α : ℝ) :
    Qab F X H α ≤
      (H/h:ℕ)*Qab F (X+H-h) h α+(X:ℝ)*h := by
  have hshift (j : ℕ) (hj : j ∈ range (H/h)) :
      (∑ v ∈ range X, ‖Qaa F h α (v+j*h:ℕ)‖) ≤
        ∑ v ∈ range (X+H-h), ‖Qaa F h α v‖ := by
    have hle := QdE hj
    have hinj : Set.InjOn (fun v : ℕ => v+j*h) (range X) := by
      intro v _ w _ hvw
      exact Nat.add_right_cancel hvw
    calc
      _ = ∑ v ∈ (range X).image (fun v => v+j*h), ‖Qaa F h α v‖ := by
        rw [sum_image hinj]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
          exact mem_range.mpr (by have hw' := mem_range.mp hw; omega)
        · intro v _ _
          exact norm_nonneg _
  simp only [Qas]
  calc
    _ ≤ ∑ v ∈ range X,
        ((∑ j ∈ range (H/h), ‖Qaa F h α (v+j*h:ℕ)‖)+(h:ℝ)) :=
      sum_le_sum (fun v _ => QdB F hF H h v hh α)
    _ = (∑ j ∈ range (H/h), ∑ v ∈ range X,
        ‖Qaa F h α (v+j*h:ℕ)‖)+(X:ℝ)*h := by
      rw [sum_add_distrib,sum_comm]
      simp
    _ ≤ (∑ _j ∈ range (H/h), ∑ v ∈ range (X+H-h),
        ‖Qaa F h α v‖)+(X:ℝ)*h :=
      add_le_add (sum_le_sum hshift) le_rfl
    _ = _ := by simp
theorem QcP (F : ℕ → ℂ) (hF : OneBounded F)
    (X H : ℕ) (hHX : H ≤ X) {W ε : ℝ}
    (hW : 2 ≤ W) (hH : W^(250:ℕ) ≤ (H:ℝ)) (hε : 0 ≤ ε) (α : ℝ)
    (hshort : Qab F (X+H-Qap H W)
      (Qap H W) α ≤
      ε*(X+H-Qap H W:ℕ)*(Qap H W:ℝ)) :
    Qab F X H α ≤
      (X:ℝ)*H*(2*ε+W^(-(1/4:ℝ))) := by
  let h := Qap H W
  have hh : 0 < h := (QaH hW hH).1
  have hhH : h ≤ H := (QaH hW hH).2.1
  have hH0 : (0:ℝ)< H := (pow_pos (by linarith : 0< W) 250).trans_le hH
  have hcount : (H/h:ℕ)*(h:ℝ) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H h
  have hX : (X+H-h:ℕ) ≤ (2:ℝ)*X := by
    exact_mod_cast (by omega : X+H-h ≤ 2*X)
  have hmain : (H/h:ℕ)*Qab F (X+H-h) h α ≤
      2*ε*X*H := by
    calc
      _ ≤ (H/h:ℕ)*(ε*(X+H-h:ℕ)*(h:ℝ)) :=
        mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _)
      _ = (ε*(X+H-h:ℕ))*((H/h:ℕ)*(h:ℝ)) := by ring
      _ ≤ (ε*((2:ℝ)*X))*(H:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX hε) hcount
          (by positivity) (by positivity)
      _ = _ := by ring
  have hrem : (X:ℝ)*h ≤ (X:ℝ)*H*W^(-(1/4:ℝ)) := by
    have hb := (div_le_iff₀ hH0).mp (QcR hW hH)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)
  calc
    _ ≤ (H/h:ℕ)*Qab F (X+H-h) h α+(X:ℝ)*h :=
      QdA F hF X H h hh hhH α
    _ ≤ 2*ε*X*H+(X:ℝ)*H*W^(-(1/4:ℝ)) := add_le_add hmain hrem
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QbO
    (hep : EnergyEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∃ W₀ : ℝ, ∃ X₀ : ℕ,
    ∀ X H : ℕ, X₀ ≤ X → 10 ≤ H → H ≤ X →
      1 ≤ Real.log (H:ℝ) → 1 ≤ Real.log (Real.log (H:ℝ)) →
    ∀ M : ℝ, 0 ≤ M →
      let W := Qat (Real.log X) H M
      let h := Qag H W
      let P := W^(500000:ℕ)
      let Q := (h:ℝ)/W^3
      W₀ ≤ W → ∀ Y : ℕ, X ≤ Y → Y+h ≤ 2*X → ∀ J : ℕ, 1 ≤ J →
      (∀ n : ℕ, ⌈Real.sqrt (X:ℝ)⌉₊ ≤ n → n ≤ 2*X →
        200*Real.log (Real.log n)+1 ≤ Real.log (mrtBandLower P Q J) ∧
        ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log n))) →
    ∀ F : ℕ → ℂ, F 1=1 → Multiplicative F → OneBounded F →
      Qav F X H M → ∀ r : ℤ, ∀ q : ℕ,
      0 < q → (q:ℝ) ≤ W → ∀ β : ℝ, |β| ≤ W/((h:ℝ)*q) →
      Qab (Qad (Icc 1 J)
        (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F) Y h ((r:ℝ)/q+β) ≤
      C*(Y:ℝ)*h*(Real.exp (-M/20)+mrtShortError X H) := by
  obtain ⟨C,hC,N₀,hcorrect⟩ := QbW hep
  obtain ⟨W₁,X₁,hparams⟩ := QdL
  obtain ⟨W₂,hpower⟩ := eventually_atTop.mp (Qba 252)
  let D := 2500*Qah*(C+1)*(1+4*Real.pi)
  have hCB : 0 < Qah := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hlog : Tendsto (fun X:ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := (hlog.eventually (QbV C hC.le)).and
    (hlog.eventually Qa5)
  obtain ⟨X₂,hX₂⟩ := eventually_atTop.mp
    (hlarge.and (Qbq.and
      (QdN.and
        ((hlog.eventually (eventually_ge_atTop (1:ℝ))).and
          (eventually_ge_atTop (max X₁ (max 2 (N₀^2))))))))
  refine ⟨2*D+21,by positivity,max 2 (max W₁ W₂),X₂,?_⟩
  intro X H hXX₂ hH hHX hLH hLL M hM
  dsimp only
  intro hW₀ Y hXY hY J hJ hbands F hF1 hFm hFb hd r q hq hqW β hβ
  let W := Qat (Real.log X) H M
  let h := Qag H W
  let K := ⌈Real.sqrt (X:ℝ)⌉₊
  let P := W^(500000:ℕ)
  let Q := (h:ℝ)/W^3
  change Y+h ≤ 2*X at hY
  obtain ⟨hfinal,houter⟩ := hX₂ X hXX₂
  obtain ⟨hcap,hboundary,hLX,hxmin⟩ := houter
  have hX : 2 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hxmin)
  have hXX : X₁ ≤ X := (le_max_left _ _).trans hxmin
  have hN : N₀^2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hxmin)
  have hW : 2 ≤ W := (le_max_left _ _).trans hW₀
  have hWW₁ : W₁ ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW₀)
  have hWW₂ : W₂ ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans hW₀)
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨_,hWH,hWX,_⟩ := Qa4 hLX hLH hM
  have hpow : W^252 ≤ (h:ℝ) := hpower W hWW₂ H (by omega) hLH hWH
  have hpow250 : W^250 ≤ (h:ℝ) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (250:ℕ)≤252)).trans hpow
  have hh : 0 < h := by
    have hp : (0:ℝ) < h := (pow_pos hW0 252).trans_le hpow
    exact_mod_cast hp
  have hhX : h ≤ X := (Qcw H W).trans hHX
  have hcapK : h+2 ≤ K := hcap W hW1 hWX H
  have hKX : K ≤ X := by
    apply Nat.ceil_le.mpr
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1≤ X by omega)))
  have hK : 1 ≤ K := by omega
  have hNK : N₀ ≤ K := by
    have hn : (N₀:ℝ)^2 ≤ X := by exact_mod_cast hN
    have hs : (N₀:ℝ) ≤ Real.sqrt (X:ℝ) := by
      nlinarith only [hn,Real.sq_sqrt (Nat.cast_nonneg X),Real.sqrt_nonneg (X:ℝ),(show (0:ℝ)≤ N₀ from Nat.cast_nonneg N₀)]
    exact_mod_cast hs.trans (Nat.le_ceil (Real.sqrt (X:ℝ)))
  obtain ⟨hprimepars,_,_⟩ := hparams W hWW₁ H (by omega) hLH hWH X hXX hWX
  obtain ⟨hP,hPQ,hLP,hLQ,hbudget,hres100,hres⟩ := hprimepars
  have hQK : 2*Q ≤ K := by
    have hp := (hparams W hWW₁ H (by omega) hLH hWH X hXX hWX).2.1.2
    exact hp
  have hWK : W ≤ K :=
    ((le_self_pow₀ hW1 (by decide : (252:ℕ)≠0)).trans hpow).trans
      (by exact_mod_cast (show h≤ K by omega))
  have hWR : W^9 ≤ Qaj P Q (1/100) :=
    (pow_le_pow_right₀ hW1 (by norm_num : (9:ℕ)≤100)).trans hres100
  have hWP : W^5 ≤ P := pow_le_pow_right₀ hW1 (by norm_num : (5:ℕ)≤500000)
  let s := Qap h W
  obtain ⟨hs, hsh, hslo, _⟩ := QaH hW hpow250
  let V := Y+h-s
  have hVH : s ≤ V := by dsimp [V]; omega
  have hwin := QbY hW hpow hslo hsh hVH hcapK
    (le_refl Q) hq hqW
  have houter' := QbX (show X≤ V by dsimp [V]; omega)
    (show V+1≤2*X by dsimp [V]; omega)
    (fun d hdp hdD => by
      have hdpow : (d:ℝ) ≤ W^5 :=
        (show (d:ℝ) ≤ Qak W by exact_mod_cast hdD).trans
          (QaF hW).2.2
      simpa only [K,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        hboundary W hW1 hWX d hdp hdpow)
  have hqmax : (q:ℝ) ≤ QaA X H :=
    hqW.trans (le_min hWX hWH)
  have hqinv : 1/(q:ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (show (1:ℝ)≤ q by exact_mod_cast hq)
  have hphase : |β| *(s:ℝ) ≤ 1 :=
    (QcQ hW hpow250 hq hβ).trans hqinv
  have hm := hcorrect X V s K H hX hLX hVH hNK hK (Nat.le_ceil _)
    P Q hP hPQ hLP hLQ hbudget hres hQK J hJ hbands W hW hWK hWR hWP
    hwin.1 houter' q hq hqW hqmax hwin.2 F hF1 hFm hFb M hM hd r β hphase
  let E := Real.exp (-M/20)+mrtShortError X H
  have hE : 0 ≤ E := by
    unfold E mrtShortError
    positivity
  have hrate := hfinal.1 H M hLH hLL hM
  have hm' : Qab (Qad (Icc 1 J)
      (fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) F)
      V s ((r:ℝ)/q+β) ≤ (D*E)*(V:ℝ)*s := by
    apply hm.trans
    have hrate' : Qah*(4*(1+4*Real.pi)*
        (4*C*(Real.sqrt W*(1+Real.log W))*(Real.exp (-2*M/5)+
          Real.sqrt (Real.log (Real.log X)/(Real.log X)^(1/80:ℝ))+W⁻¹)+3/W)+
          5*W^(-5/4:ℝ)) ≤ D*E := by
      simpa only [W,D,E,mrtShortError,add_assoc] using hrate
    exact Qch (Nat.cast_nonneg V) (Nat.cast_nonneg s) hrate'
  have hsfull := QcP _
    (QaE _ _ F hFb) Y h (hhX.trans hXY) hW hpow250
    (mul_nonneg hD.le hE) ((r:ℝ)/q+β) hm'
  have htail : W^(-1/4:ℝ) ≤ 21*E := by
    have hk := hfinal.2 H M hLH hLL hM
    have hsmall : W^(-1/4:ℝ) ≤ Qal W := by
      apply (Real.rpow_le_rpow_of_exponent_le hW1 (show (-1/4:ℝ)≤-1/5 by norm_num)).trans
      exact le_mul_of_one_le_left (Real.rpow_nonneg hW0.le _)
        (by linarith [Real.log_nonneg hW1])
    have hshort : 0 ≤ Real.log (Real.log (H:ℝ))/Real.log H := by positivity
    have hlogerr : 0 ≤ (Real.log X)^(-1/700:ℝ) := Real.rpow_nonneg (by linarith) _
    have hexp := Real.exp_pos (-M/20)
    rw [mul_div_assoc] at hk
    dsimp [E,mrtShortError]
    linarith only [hk,hsmall,hshort,hlogerr,hexp]
  calc
    _ ≤ (Y:ℝ)*h*(2*(D*E)+W^(-1/4:ℝ)) := by simpa only [neg_div] using hsfull
    _ ≤ (Y:ℝ)*h*(2*(D*E)+21*E) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (by positivity)
    _ = _ := by dsimp only [E]; ring
end TPC
end OAI
theorem OMA.solution : OMA.R_oeis_a349229_R1_H2_R1.H2 := OAI.TPC.QbO
