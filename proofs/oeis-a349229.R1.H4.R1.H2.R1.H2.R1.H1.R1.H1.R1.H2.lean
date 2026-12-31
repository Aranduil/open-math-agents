import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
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
lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
lemma Qc9 (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]
noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma Qeu [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qfw (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma Qcq (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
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
variable {α : Type*} [DecidableEq α] {N : ℕ}
def QaY (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)
lemma QdE (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (QaY label perfect i).Nonempty := by
  dsimp only [QaY]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
def Qba (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (QaY label perfect i).min'
    (QdE label perfect i)
lemma QdG (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    Qba label perfect i ∈ QaY label perfect i :=
  min'_mem _ _
theorem Qbs (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (Qba label perfect i) = label i := by
  have hm := QdG label perfect i
  dsimp only [QaY] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2
theorem QdF (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : Qba label perfect i = Qba label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (Qbs label perfect i).symm.trans
      ((congrArg label h).trans (Qbs label perfect j))
  · intro h
    have hc : QaY label perfect i =
        QaY label perfect j := by
      simp only [QaY, h]
    unfold Qba
    simp only [hc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
theorem Qdc (R N D : ℕ) :
    Fintype.card (CrudeWordCode R N D) = 2 ^ R * (N ^ N * (D ^ N * 2 ^ N)) := by
  simp only [CrudeWordCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
theorem FiniteLaw.QbK {A I : Type*} [Fintype A] [Fintype I]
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
lemma Qdd (R N D : ℕ) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (R * Real.log 2 + N * Real.log (N + 1) +
        N * Real.log (D + 1) + N * Real.log 2) := by
  have hp (n k : ℕ) : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (n + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have htwo (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [Qdc]
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ R * (Real.exp ((N : ℝ) * Real.log (N + 1)) *
        (Real.exp ((N : ℝ) * Real.log (D + 1)) * 2 ^ N)) := by
      gcongr
      · exact hp N N
      · exact hp D N
    _ = _ := by rw [htwo, htwo, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
omit [Fintype ι] in
@[simp] lemma Qa0 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]
omit [Fintype ι] in
@[simp] lemma QbG (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma Qev (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := Qeu μ (fun i x => if E i x then 1 else 0)
lemma Qew (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [Qa0, QbG, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma Qbt (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i : {i // i ∉ S} => μ i)).average (fun y =>
        (independent (fun i : S => μ i)).average (fun x => f (joinCoordinates S x y))) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  calc
    _ = ∑ z : (S → A) × ({i // i ∉ S} → A),
        (independent μ).weight (joinCoordinates S z.1 z.2) *
          f (joinCoordinates S z.1 z.2) := by
      exact (e.symm.sum_comp (fun z => (independent μ).weight z * f z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Qew, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
instance QgZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
theorem Qeh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ∀ i, ZMod (p i)) :
    ∃ n : ℤ, ∀ i, (n : ZMod (p i)) = r i := by
  let y : ZMod (∏ i, p i) := (ZMod.prodEquivPi p hcop).symm r
  refine ⟨(y.val : ℤ), ?_⟩
  intro i
  calc
    ((y.val : ℤ) : ZMod (p i)) =
        ZMod.prodEquivPi p hcop ((y.val : ℕ) : ZMod (∏ i, p i)) i := by
      simp only [Int.cast_natCast, ZMod.prodEquivPi_apply, map_natCast]
    _ = ZMod.prodEquivPi p hcop y i := by rw [ZMod.natCast_zmod_val]
    _ = r i := congrFun ((ZMod.prodEquivPi p hcop).apply_symm_apply r) i
lemma QbN {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qfz (S : Finset ℕ) (H N p : ℕ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : 0 < p)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruent : ∀ x ∈ S, ∀ y ∈ S, Nat.ModEq p x y) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := min'_mem S hS
    let R := S.erase a
    let k : ℕ → ℕ := fun x => (x - a) / p
    have hkprod (x : ℕ) (hx : x ∈ R) : p * k x = x - a := by
      exact Nat.mul_div_cancel' ((hcongruent a ha x (mem_erase.mp hx).2).dvd')
    have hkpositive (x : ℕ) (hx : x ∈ R) : 0 < k x := by
      have hax := min'_le S x (mem_erase.mp hx).2
      have hne := (mem_erase.mp hx).1
      have hprod := hkprod x hx
      by_contra hn
      have hz : k x = 0 := by omega
      rw [hz, mul_zero] at hprod
      omega
    have hkupper (x : ℕ) (hx : x ∈ R) : k x ≤ N :=
      (Nat.div_le_self (x - a) p).trans ((Nat.sub_le x a).trans (hupper x (mem_erase.mp hx).2))
    have hkinj : Set.InjOn k R := by
      intro x hx y hy heq
      have hxprod := hkprod x hx
      have hyprod := hkprod y hy
      have hax := min'_le S x (mem_erase.mp hx).2
      have hay := min'_le S y (mem_erase.mp hy).2
      rw [heq] at hxprod
      omega
    have hweight (x : ℕ) (hx : x ∈ R) :
        (x : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := by
      have hprod : (p : ℝ) * (k x : ℝ) ≤ x := by
        exact_mod_cast (show p * k x ≤ x by rw [hkprod x hx]; exact Nat.sub_le _ _)
      have hpos : 0 < (p : ℝ) * (k x : ℝ) := by
        exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast hkpositive x hx)
      simpa only [mul_inv] using ((inv_le_inv₀ (lt_of_lt_of_le hpos hprod) hpos).mpr hprod)
    have hsubset : R.image k ⊆ Icc 1 N := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hkpositive x hx, hkupper x hx⟩
    have hrest : ∑ x ∈ R, (x : ℝ)⁻¹ ≤ (1 + Real.log N) / p := by
      calc
        _ ≤ ∑ x ∈ R, (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := sum_le_sum hweight
        _ = ∑ j ∈ R.image k, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          rw [sum_image hkinj]
        _ ≤ ∑ j ∈ Icc 1 N, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hsubset
          intro j _ _
          positivity
        _ = (p : ℝ)⁻¹ * (harmonic N : ℝ) := by
          simp only [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ (p : ℝ)⁻¹ * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
        _ = (1 + Real.log N) / p := by rw [div_eq_mul_inv]; ring
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
    have hHale : (H : ℝ) ≤ a := by exact_mod_cast hlower a ha
    have hfirst : (a : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hHreal hHale) hHreal).mpr hHale
    calc
      _ = (a : ℝ)⁻¹ + ∑ x ∈ R, (x : ℝ)⁻¹ := by
        rw [← sum_erase_add S (fun x : ℕ => (x : ℝ)⁻¹) ha]
        simp only [R]
        ring
      _ ≤ _ := add_le_add hfirst hrest
  · have hzero : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp only [hzero, sum_empty]
    positivity
lemma QdM {p x y : ℕ} (hp : p.Prime) {A B : ℤ}
    (hA : ¬(p : ℤ) ∣ A)
    (hx : (p : ℤ) ∣ A * x + B) (hy : (p : ℤ) ∣ A * y + B) :
    Nat.ModEq p x y := by
  have hprime : Prime (p : ℤ) := Int.prime_ofNat_iff.mpr hp
  have hdiff : (p : ℤ) ∣ A * ((y : ℤ) - x) := by
    convert! hy.sub hx using 1
    ring
  exact Nat.modEq_iff_dvd.mpr ((hprime.dvd_mul.mp hdiff).resolve_left hA)
theorem QfA (S : Finset ℕ) (H N p : ℕ) (A B : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hA : ¬(p : ℤ) ∣ A)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruence : ∀ x ∈ S, (p : ℤ) ∣ A * x + B) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  apply Qfz S H N p hH hN hp.pos hlower hupper
  intro x hx y hy
  exact QdM hp hA (hcongruence x hx) (hcongruence y hy)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
def Qah (S : Finset ι) (a x : ι → A) : ι → A := S.piecewise a x
omit [Fintype ι] [Fintype A] [DecidableEq A] in
@[simp] lemma QaZ (S : Finset ι) (a x : ι → A) (i : ι) :
    Qah S a x i = if i ∈ S then a i else x i := rfl
noncomputable def mixedDifference (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (Qah S a x)
namespace FiniteLaw
omit [DecidableEq A] in
lemma Qa9 (μ : FiniteLaw A) (c : ℝ) (f : A → ℝ) :
    μ.average (fun x => c * f x) = c * μ.average f := by
  simp only [average, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring
omit [DecidableEq A] in
lemma abs_average_le (μ : FiniteLaw A) (f : A → ℝ) :
    |μ.average f| ≤ μ.average (fun x => |f x|) := by
  unfold average
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (μ.nonneg x)]
lemma Qda (μ : FiniteLaw A) (a : A) (F : A → ℝ) :
    μ.average (fun x => (if x = a then (1 : ℝ) else 0) * F x) = μ.weight a * F a := by
  simp [average]
lemma Qet (μ : ι → FiniteLaw A) (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x => (∏ i, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i, (μ i).weight (a i)) * F a := by
  have hpin (x : ι → A) : (∏ i, if x i = a i then (1 : ℝ) else 0) =
      if x = a then (1 : ℝ) else 0 := by
    by_cases hx : x = a
    · simp [hx]
    · have hn : ¬∀ i, x i = a i := fun h => hx (funext h)
      simp [Fintype.prod_boole, hx, hn]
  simp only [hpin]
  exact Qda (independent μ) a F
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma force_join (S : Finset ι) (a : ι → A)
    (x : S → A) (y : {i // i ∉ S} → A) :
    Qah S a (joinCoordinates S x y) =
      joinCoordinates S (fun i : S => a i) y := by
  funext i
  by_cases hi : i ∈ S <;> simp [Qah, piecewise, joinCoordinates, hi]
theorem Qcb (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x => F (Qah S a x)) := by
  rw [Qbt μ S]
  have hin (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x =>
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) *
          F (joinCoordinates S x y)) =
        (∏ i ∈ S, (μ i).weight (a i)) * F (joinCoordinates S (fun i : S => a i) y) := by
    have hpin := Qet (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) =
          ∏ i : S, if x i = a i then (1 : ℝ) else 0 := by
      rw [← Finset.prod_coe_sort S]
      simp only [Qa0]
    simp_rw [hp]
    rw [← Finset.prod_coe_sort S]
    exact hpin
  simp_rw [hin]
  rw [Qa9, Qbt μ S (fun x => F (Qah S a x))]
  congr 1
  apply congrArg (independent (fun i : {i // i ∉ S} => μ i)).average
  funext y
  simp only [force_join, average_const]
theorem Qee (μ : ι → FiniteLaw A) (a : ι → A)
    (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i, (μ i).weight (a i)) * (independent μ).average (mixedDifference a F) := by
  have hexp (x : ι → A) :
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
        ∏ i ∈ S, if x i = a i then (1 : ℝ) else 0 := by
    simp only [sub_eq_add_neg, Fintype.prod_add, prod_neg]
    apply sum_congr rfl
    intro S _
    ring
  have hm : (independent μ).average (mixedDifference a F) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card *
        (independent μ).average (fun x => F (Qah S a x)) := by
    unfold mixedDifference
    rw [average_sum]
    simp_rw [Qa9]
  simp_rw [hexp, sum_mul]
  rw [average_sum, hm, mul_sum]
  apply sum_congr rfl
  intro S _
  have hc : (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
      (∏ i ∈ S, (μ i).weight (a i)) = ∏ i, (μ i).weight (a i) := by
    rw [mul_comm, prod_mul_prod_compl]
  calc
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        (independent μ).average (fun x =>
          (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) := by
      rw [← Qa9]
      congr 1
      funext x
      ring
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        ((∏ i ∈ S, (μ i).weight (a i)) *
          (independent μ).average (fun x => F (Qah S a x))) := by
      rw [Qcb]
    _ = (-1 : ℝ) ^ Sᶜ.card *
        ((∏ i ∈ Sᶜ, (μ i).weight (a i)) * (∏ i ∈ S, (μ i).weight (a i))) *
          (independent μ).average (fun x => F (Qah S a x)) := by ring
    _ = _ := by rw [hc]; ring
end FiniteLaw
omit [Fintype A] [DecidableEq A] in
theorem QcN (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |mixedDifference a F x| ≤ 2 ^ Fintype.card ι := by
  unfold mixedDifference
  calc
    _ ≤ ∑ S : Finset ι, |(-1 : ℝ) ^ Sᶜ.card * F (Qah S a x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset ι, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hF (Qah S a x)
    _ = _ := by simp
omit [Fintype A] [DecidableEq A] in
theorem Qei (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (h : mixedDifference a F x ≠ 0) :
    ∃ S : Finset ι, F (Qah S a x) ≠ 0 := by
  by_contra! hc
  apply h
  unfold mixedDifference
  apply sum_eq_zero
  intro S _
  rw [hc S, mul_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def Qau (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) (j : ι) : A :=
  if h : j = i then a else y ⟨j, h⟩
omit [Fintype ι] [Fintype A] in
@[simp] lemma QfQ (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) :
    Qau i a y i = a := by simp [Qau]
omit [Fintype ι] [Fintype A] in
@[simp] lemma QfP (i : ι) (a : A) (y : {j : ι // j ≠ i} → A)
    (j : {j : ι // j ≠ i}) : Qau i a y j = y j := by
  simp [Qau, j.property]
omit [Fintype ι] [Fintype A] in
lemma Qcw (i : ι) (a b : A) (y : {j : ι // j ≠ i} → A) :
    Function.update (Qau i a y) i b = Qau i b y := by
  funext j
  by_cases hj : j = i <;> simp [Qau, hj]
namespace FiniteLaw
lemma Qex (μ : ι → FiniteLaw A) (i : ι)
    (a : A) (y : {j : ι // j ≠ i} → A) :
    (independent μ).weight (Qau i a y) =
      (μ i).weight a * (independent (fun j : {j : ι // j ≠ i} => μ j)).weight y := by
  change (∏ j, (μ j).weight (Qau i a y j)) = _
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  rw [QfQ]
  congr 1
  rw [Finset.prod_subtype (p := fun j : ι => j ≠ i) (univ \ {i}) (by intro j; simp)]
  apply prod_congr rfl
  intro j _
  rw [QfP]
lemma Qca (μ : ι → FiniteLaw A) (i : ι)
    (F : (ι → A) → ℝ) :
    (independent μ).average F =
      (independent (fun j : {j : ι // j ≠ i} => μ j)).average (fun y =>
        (μ i).average (fun a => F (Qau i a y))) := by
  let e := Equiv.funSplitAt i A
  have he (a : A) (y : {j : ι // j ≠ i} → A) : e.symm (a, y) = Qau i a y := by
    funext j
    by_cases hj : j = i <;> simp [e, Equiv.funSplitAt, Equiv.piSplitAt, Qau, hj]
  calc
    _ = ∑ z : A × ({j : ι // j ≠ i} → A),
        (independent μ).weight (Qau i z.1 z.2) * F (Qau i z.1 z.2) := by
      simpa only [he, average] using (e.symm.sum_comp (fun x => (independent μ).weight x * F x)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Qex, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      ring
theorem Qd0 [Nonempty A] (μ : ι → FiniteLaw A) (i : ι)
    (E F : (ι → A) → Prop) (δ : ℝ)
    (hE : ∀ x a, E (Function.update x i a) ↔ E x)
    (hF : ∀ x, (μ i).probability (fun a => F (Function.update x i a)) ≤ δ) :
    (independent μ).probability (fun x => E x ∧ F x) ≤
      δ * (independent μ).probability E := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let ν := independent (fun j : {j : ι // j ≠ i} => μ j)
  have hE' (y : {j : ι // j ≠ i} → A) (a : A) :
      E (Qau i a y) ↔ E (Qau i a₀ y) := by
    simpa only [Qcw] using hE (Qau i a₀ y) a
  have hF' (y : {j : ι // j ≠ i} → A) :
      (μ i).probability (fun a => F (Qau i a y)) ≤ δ := by
    simpa only [Qcw] using hF (Qau i a₀ y)
  have hrest : (independent μ).probability E =
      ν.average (fun y => if E (Qau i a₀ y) then 1 else 0) := by
    rw [probability, Qca μ i]
    apply congrArg ν.average
    funext y
    simp only [hE']
    exact (μ i).average_const _
  rw [hrest, ← Qa9]
  unfold probability
  rw [Qca μ i]
  apply ν.average_mono
  intro y
  by_cases hy : E (Qau i a₀ y)
  · simpa only [probability, hE', hy, true_and, ite_true, mul_one] using hF' y
  · simp only [hE', hy, false_and, ite_false, average_const, mul_zero]
    exact le_rfl
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure PrimeMonomial (ι : Type*) where
  coefficient : ℤ
  labels : Finset ι
namespace PrimeMonomial
variable {ι : Type*} [DecidableEq ι]
def eval (m : PrimeMonomial ι) (x : ι → ℤ) : ℤ :=
  m.coefficient * ∏ j ∈ m.labels, x j
def coefficientAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then m.coefficient * ∏ j ∈ m.labels.erase i, x j else 0
def constantAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then 0 else m.eval x
lemma eval_affine (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    m.eval x = x i * m.coefficientAt i x + m.constantAt i x := by
  by_cases hi : i ∈ m.labels
  · simp only [eval, coefficientAt, constantAt, hi, ite_true, add_zero]
    rw [← Finset.mul_prod_erase m.labels x hi]
    ring
  · simp only [coefficientAt, constantAt, hi, ite_false, mul_zero, zero_add]
lemma Qb6 (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ)
    (hi : i ∉ m.labels) : m.eval (Function.update x i a) = m.eval x := by
  unfold eval
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]
lemma QdC (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.coefficientAt i (Function.update x i a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · rfl
lemma QdN (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.constantAt i (Function.update x i a) = m.constantAt i x := by
  unfold constantAt
  split
  · rfl
  · exact m.Qb6 i x a ‹i ∉ m.labels›
lemma QdB (m : PrimeMonomial ι) (i j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ m.labels) :
    m.coefficientAt i (Function.update x j a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ (mem_erase.mp hk).2)
    simp [hkj]
  · rfl
end PrimeMonomial
variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]
def Qax (m : τ → PrimeMonomial ι) (x : ι → ℤ) : ℤ := ∑ t, (m t).eval x
def Qat (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).coefficientAt i x
def QaW (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).constantAt i x
def QaJ (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, if i ∈ (m t).labels then (m t).eval x else 0
def Qap (m : τ → PrimeMonomial ι) : Finset ι := univ.biUnion (fun t => (m t).labels)
lemma Qfm (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    Qax m x = x i * Qat m i x + QaW m i x := by
  unfold Qax Qat QaW
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact (m t).eval_affine i x
lemma Qfp (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    QaJ m i x = x i * Qat m i x := by
  unfold QaJ Qat
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hi : i ∈ (m t).labels
  · rw [if_pos hi, (m t).eval_affine i x]
    simp only [PrimeMonomial.constantAt, hi, ite_true, add_zero]
  · simp only [hi, ite_false, PrimeMonomial.coefficientAt, mul_zero]
lemma Qcp (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    Qat m i (Function.update x i a) = Qat m i x := by
  unfold Qat
  exact sum_congr rfl (fun t _ => (m t).QdC i x a)
lemma Qfo (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    QaW m i (Function.update x i a) = QaW m i x := by
  unfold QaW
  exact sum_congr rfl (fun t _ => (m t).QdN i x a)
lemma Qfq (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    Qax m (Function.update x i a) =
      a * Qat m i x + QaW m i x := by
  rw [Qfm m i, Function.update_self,
    Qcp, Qfo]
lemma Qfr (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) (hi : i ∉ Qap m) :
    Qax m (Function.update x i a) = Qax m x := by
  unfold Qax
  apply sum_congr rfl
  intro t _
  apply (m t).Qb6
  exact fun hit => hi (mem_biUnion.mpr ⟨t, mem_univ _, hit⟩)
lemma Qfn (m : τ → PrimeMonomial ι)
    (i j : ι) (x : ι → ℤ) (a : ℤ) (hj : j ∉ Qap m) :
    Qat m i (Function.update x j a) = Qat m i x := by
  unfold Qat
  apply sum_congr rfl
  intro t _
  apply (m t).QdB
  exact fun hjt => hj (mem_biUnion.mpr ⟨t, mem_univ _, hjt⟩)
lemma Qco (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (p : ℤ)
    (hnonzero : ¬p ∣ QaJ m i x) :
    ¬p ∣ Qat m i x := by
  intro hd
  apply hnonzero
  rw [Qfp]
  exact hd.mul_left (x i)
def Qay (m : τ → PrimeMonomial ι) (selected control : ι) (x : ι → ℤ) : Prop :=
  x control ∣ Qax m x ∧ ¬x control ∣ Qat m selected x
lemma Qfi (m : τ → PrimeMonomial ι) (selected control j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ Qap m) (hjc : control ≠ j) :
    Qay m selected control (Function.update x j a) ↔
      Qay m selected control x := by
  unfold Qay
  rw [Function.update_of_ne hjc, Qfr m j x a hj,
    Qfn m selected j x a hj]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace FiniteLaw
variable {A : Type*} [Fintype A]
theorem QfB (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hC : ¬(p : ℤ) ∣ C)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹)
    (E : A → Prop) (hE : ∀ a, E a → (p : ℤ) ∣ C * value a + D) :
    μ.probability E ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  let S : Finset A := univ.filter E
  let T : Finset ℕ := S.image value
  have hprob : μ.probability E = ∑ a ∈ S, μ.weight a := by
    simp only [probability, average, S, sum_filter, mul_ite, mul_one, mul_zero]
  have himage : (∑ a ∈ S, (value a : ℝ)⁻¹) = ∑ x ∈ T, (x : ℝ)⁻¹ := by
    dsimp [T]
    rw [sum_image (fun a _ b _ hab => hinj hab)]
  rw [hprob]
  apply (sum_le_sum (fun a _ => hweight a)).trans
  rw [himage]
  apply QfA T H N p C D hH hN hp hC
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hlo a
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hhi a
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hE a (mem_filter.mp ha).2
theorem QeO (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹) :
    μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) ≤
      (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  by_cases hC : (p : ℤ) ∣ C
  · have hzero : μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) = 0 := by
      simp [probability, average, hC]
    rw [hzero]
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · exact QfB μ value hinj H N p C D hH hN hp hC hlo hhi hweight
      _ (fun _ ha => ha.1)
end FiniteLaw
variable {ι A : Type*} [DecidableEq ι]
def Qaq (value : A → ℕ) (x : ι → A) : ι → ℤ := fun i => value (x i)
lemma Qcc (value : A → ℕ) (x : ι → A) (i : ι) (a : A) :
    Qaq value (Function.update x i a) =
      Function.update (Qaq value x) i (value a) := by
  funext j
  by_cases hji : j = i <;> simp [Qaq, hji]
lemma Qfk {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control : ι) (hne : control ≠ selected)
    (value : A → ℕ) (x : ι → A) (a : A) :
    Qay m selected control
        (Qaq value (Function.update x selected a)) ↔
      (value (x control) : ℤ) ∣
          Qat m selected (Qaq value x) * value a +
          QaW m selected (Qaq value x) ∧
        ¬(value (x control) : ℤ) ∣
          Qat m selected (Qaq value x) := by
  rw [Qcc]
  unfold Qay
  rw [Function.update_of_ne hne, Qfq,
    Qcp]
  simp only [Qaq]
  rw [mul_comm (value a : ℤ)]
lemma Qfj {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control j : ι)
    (value : A → ℕ) (x : ι → A) (a : A)
    (hj : j ∉ Qap m) (hjc : control ≠ j) :
    Qay m selected control (Qaq value (Function.update x j a)) ↔
      Qay m selected control (Qaq value x) := by
  rw [Qcc]
  exact Qfi m selected control j _ _ hj hjc
namespace FiniteLaw
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
abbrev SignedStep := Bool × ℕ × ℕ
abbrev SignedStep.mk (b : Bool) (d q : ℕ) : SignedStep := ⟨b,d,q⟩
abbrev SignedStep.forward (a : SignedStep) := a.1
abbrev SignedStep.tuple (a : SignedStep) := a.2.1
abbrev SignedStep.padding (a : SignedStep) := a.2.2
namespace SignedStep
def flip (a : SignedStep) : SignedStep := ⟨!a.forward, a.tuple, a.padding⟩
@[simp] lemma flip_flip (a : SignedStep) : a.flip.flip = a := by
  rcases a with ⟨b,d,q⟩
  cases b <;> rfl
def displacement (h : ℕ) (a : SignedStep) : ℤ :=
  (if a.forward then 1 else -1) * (h : ℤ) * a.padding * a.tuple
def divisor (a : SignedStep) : ℤ := (a.padding : ℤ) * a.tuple
@[simp] lemma QgY (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma Qb5 (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma QdV (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.Qb5 h)
lemma Qfu (h p : ℕ) (hp : p.Prime) (a : SignedStep)
    (hh : ¬p ∣ h) (hq : ¬p ∣ a.padding) (hd : ¬p ∣ a.tuple) :
    ¬(p : ℤ) ∣ a.displacement h := by
  have hn : ¬p ∣ h * a.padding * a.tuple := hp.not_dvd_mul (hp.not_dvd_mul hh hq) hd
  have hi : ¬(p : ℤ) ∣ ((h * a.padding * a.tuple : ℕ) : ℤ) := by exact_mod_cast hn
  rcases a with ⟨b, d, q⟩
  cases b <;> simpa [displacement, Int.natCast_mul, mul_assoc] using hi
end SignedStep
def Qad (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma QgQ (h : ℕ) : Qad h [] = 0 := rfl
@[simp] lemma Qa5 (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qad h (a :: w) = a.displacement h + Qad h w := rfl
@[simp] lemma QcG (h : ℕ) (u v : List SignedStep) :
    Qad h (u ++ v) = Qad h u + Qad h v := by
  simp [Qad]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma QfU (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma QfS (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma Qbe (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma QfW (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma QcH (h : ℕ) (w : List SignedStep) :
    Qad h (reverseWord w) = -Qad h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma Qg0 (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma Qcn (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma Qe8 (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qad h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, Qcn, ih, Qa5]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qad h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [QfU, Qe8]
      constructor
      · simpa only [Qa5, add_assoc] using ih hw
      · have hav := a.QdV h x ha
        simpa [PositiveWord, Qa5, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qad h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qad h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [QfW, QfS] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qad h) huv
  simp only [QcH, QcG] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma QbP {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (QbP hv))
  · exact Or.inl (hu.trans (by simpa using QbP hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def QaN (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def QaC (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ QaN w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qad h (w.drop a)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QaD (D : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ i ∈ Ico a b, D i
lemma Qce (D : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    QaD D a b = (∑ i ∈ range b, D i) - ∑ i ∈ range a, D i :=
  sum_Ico_eq_sub D hab
@[simp] lemma Qcf (D : ℕ → ℤ) (a : ℕ) :
    QaD D a (a + 1) = D a := by simp [QaD]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qan (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0
@[simp] lemma QgW (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qan h (a :: w) 0 = a.displacement h := rfl
@[simp] lemma QgV (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qan h (a :: w) (i + 1) = Qan h w i := rfl
lemma QbA (h : ℕ) (w : List SignedStep) (n : ℕ) :
    Qad h (w.take n) = ∑ i ∈ range n, Qan h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp [Qan]
      | cons a w =>
          rw [List.take_succ_cons, Qa5, Finset.sum_range_succ']
          simp only [QgW, QgV, ih]
          ring
def wordSlice (w : List SignedStep) (a b : ℕ) : List SignedStep := (w.drop a).take (b - a)
lemma QbB (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    (wordSlice w a b).length = b - a := by
  simp only [wordSlice, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)
lemma wordSlice_split (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ wordSlice w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  simpa only [List.take_take, Nat.min_eq_left hab, List.drop_take, wordSlice] using h
lemma wordSlice_infix (w : List SignedStep) (a b : ℕ) : wordSlice w a b <:+: w := by
  refine ⟨w.take a, (w.drop a).drop (b - a), ?_⟩
  change (w.take a ++ (w.drop a).take (b - a)) ++ (w.drop a).drop (b - a) = w
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
lemma QcL (h : ℕ) (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    Qad h (wordSlice w a b) = QaD (Qan h w) a b := by
  have hs := congrArg (Qad h) (wordSlice_split w hab)
  rw [QcG, QbA, QbA] at hs
  rw [Qce _ hab]
  omega
lemma Qbo (w : List SignedStep) (a b p i : ℕ) (hi : i < b - a) :
    TuplePrimeAt (wordSlice w a b) p i ↔ TuplePrimeAt w p (a + i) := by
  unfold TuplePrimeAt wordSlice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
lemma QaN.slice {w : List SignedStep} (hw : QaN w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) : QaN (wordSlice w a b) := by
  have hlen := QbB w hab hb
  intro p i j k hij hjk hk hpi hpk
  have hi : i < b - a := by omega
  have hj : j < b - a := by omega
  have hk' : k < b - a := by omega
  apply (Qbo w a b p j hj).mpr
  exact hw p (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    ((Qbo w a b p i hi).mp hpi)
    ((Qbo w a b p k hk').mp hpk)
lemma TuplePrimeAt.index_lt {w : List SignedStep} {p i : ℕ} (hp : TuplePrimeAt w p i) :
    i < w.length := by
  obtain ⟨_, a, ha, _⟩ := hp
  exact (List.getElem?_eq_some_iff.mp ha).1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QaT (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]
lemma QbS (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    Qan h w i = w[i].displacement h := by
  simp [Qan, List.getElem?_eq_getElem hi]
lemma Qgp {h p i : ℕ} {w : List SignedStep} (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ Qan h w i := by
  have hi := hp.index_lt
  have hpd := ((QaT w p i hi).mp hp).2
  have hcast : (p : ℤ) ∣ (w[i].tuple : ℤ) := by exact_mod_cast hpd
  rw [QbS h w i hi]
  exact (hcast.mul_left (w[i].padding : ℤ)).trans (w[i].Qb5 h)
lemma PositiveWord.tuplePrime_departure {h p i : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ x + Qad h (w.take i) := by
  induction w generalizing x i with
  | nil => simp [TuplePrimeAt] at hp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      cases i with
      | zero =>
          have hp' := (QaT (a :: w) p 0 (by simp)).mp hp
          have hcast : (p : ℤ) ∣ (a.tuple : ℤ) := by exact_mod_cast hp'.2
          simpa only [List.take_zero, QgQ, add_zero] using
            (hcast.mul_left (a.padding : ℤ)).trans ha
      | succ i =>
          have hp' : TuplePrimeAt w p i := by simpa [TuplePrimeAt] using hp
          simpa only [List.take_succ_cons, Qa5, add_assoc] using ih hw hp'
lemma QgX {h : ℕ} {w : List SignedStep}
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∀ p i, (∃ j, j < w.length ∧ TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qan h w i := by
  intro p i hseen hi hnot
  obtain ⟨j, _, hpj⟩ := hseen
  have hp := hpj.1
  have hdata := hsupport p j hpj
  have ha := List.getElem_mem hi
  have htuple : ¬p ∣ w[i].tuple := by
    intro hdiv
    exact hnot ((QaT w p i hi).mpr ⟨hp, hdiv⟩)
  rw [QbS h w i hi]
  exact w[i].Qfu h p hp hdata.1 (hdata.2 _ ha) htuple
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qbn (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt (reverseWord w) p i ↔ TuplePrimeAt w p (w.length - 1 - i) := by
  rw [QaT _ _ _ (by simpa using hi),
    QaT _ _ _ (by omega)]
  simp [reverseWord, SignedStep.flip]
lemma QaN.reverse {w : List SignedStep} (hw : QaN w) :
    QaN (reverseWord w) := by
  intro p i j k hij hjk hk hpi hpk
  have hk' : k < w.length := by simpa using hk
  rw [Qbn w p j (by omega)]
  exact hw p (w.length - 1 - k) (w.length - 1 - j) (w.length - 1 - i)
    (by omega) (by omega) (by omega)
    ((Qbn w p k hk').mp hpk)
    ((Qbn w p i (by omega)).mp hpi)
lemma QfV (w : List SignedStep) (i : ℕ) :
    (reverseWord w).drop i = reverseWord (w.take (w.length - i)) := by
  simp [reverseWord, List.drop_reverse]
lemma QfX (w : List SignedStep) {a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ w.length) :
    (reverseWord (wordSlice w a b)).drop (b - c) = reverseWord (wordSlice w a c) := by
  rw [QfV, QbB w (by omega) hb]
  rw [show b - a - (b - c) = c - a by omega]
  congr 1
  simp only [wordSlice, List.take_take, Nat.min_eq_left (by omega : c - a ≤ b - a)]
lemma QfT {w : List SignedStep}
    (hw : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    (reverseWord w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  rw [List.isChain_iff_getElem] at hw ⊢
  intro i hi
  have hi' : i + 1 < w.length := by simpa using hi
  have h := hw (w.length - 2 - i) (by omega)
  have heq : w.length - 2 - i + 1 = w.length - 1 - i := by omega
  simp only [reverseWord, List.getElem_map, List.getElem_reverse,
    SignedStep.flip] at *
  simpa only [heq, show w.length - 1 - (i + 1) = w.length - 2 - i by omega] using h.symm
lemma QfY (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hinterval : QaN w) {a b c p : ℕ}
    (hac : a + 1 < c) (hcb : c < b) (hb : b ≤ w.length)
    (hp : TuplePrimeAt w p (b - 1)) (hnot : ¬TuplePrimeAt w p a)
    (hdiv : (p : ℤ) ∣ QaD (Qan h w) a c) :
    QaC h s supply (reverseWord (wordSlice w a b)) := by
  have hab : a ≤ b := by omega
  have hlength := QbB w hab hb
  refine ⟨by simp only [Qbe, hlength]; omega,
    by simp only [Qbe, hlength]; omega, ?_,
    QfT ((hchain.drop a).take (b - a)),
    (hinterval.slice hab hb).reverse, p, ?_, ?_, b - c, by omega, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hum : u ∈ wordSlice w a b := by simpa using hu
    exact hsupply u ((wordSlice_infix w a b).subset hum)
  · rw [Qbn _ _ _ (by omega)]
    apply (Qbo w a b p _ (by omega)).mpr
    simpa only [show a + ((wordSlice w a b).length - 1 - 0) = b - 1 by omega] using hp
  · intro hp'
    rw [Qbn _ _ _ (by simp only [Qbe] at *; omega)] at hp'
    have hp'' := (Qbo w a b p _ (by omega)).mp hp'
    exact hnot (by simpa only [Qbe,
      show a + ((wordSlice w a b).length - 1 - ((wordSlice w a b).length - 1)) = a by omega] using hp'')
  · simp only [Qbe, hlength]
    omega
  · rw [QfX w (by omega) (by omega) hb,
      QcH, QcL h w (by omega)]
    exact hdiv.neg_right
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qak (h : ℕ) (w : List SignedStep) (p a b : ℕ) : ℤ := by
  classical
  exact ∑ i ∈ Ico a b, if TuplePrimeAt w p i then Qan h w i else 0
def ActivePrime (h : ℕ) (w : List SignedStep) (p : ℕ) : Prop :=
  ∃ c a b, a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
    (c : ℤ) ∣ QaD (Qan h w) a b ∧
    ¬(c : ℤ) ∣ Qak h w p a b
lemma QcI (h : ℕ) (w : List SignedStep) (p a b j : ℕ)
    (hj : j ∈ Ico a b) (hp : TuplePrimeAt w p j)
    (hunique : ∀ i ∈ Ico a b, TuplePrimeAt w p i → i = j) :
    Qak h w p a b = Qan h w j := by
  classical
  unfold Qak
  rw [sum_eq_single j]
  · simp only [hp, ite_true]
  · intro i hi hne
    have hnot : ¬TuplePrimeAt w p i := fun hpi => hne (hunique i hi hpi)
    simp only [hnot, ite_false]
  · exact fun h => False.elim (h hj)
lemma QaC.last_new_active {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : QaC h s supply w) {z : ℕ}
    (hz : TuplePrimeAt w z (w.length - 1))
    (hearlier : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qan h w i) :
    ActivePrime h w z := by
  rcases hw with ⟨hlen, _, _, _, _, c, hc, hclast, a, ha, halast, hdiv⟩
  refine ⟨c, a, w.length, by omega, le_rfl, ⟨0, hc⟩, ?_, ?_⟩
  · simpa only [wordSlice, Nat.sub_self, List.take_length, List.length_drop] using
      (show (c : ℤ) ∣ QaD (Qan h w) a w.length from by
        rw [← QcL h w (by omega)]
        simpa only [wordSlice, ← List.length_drop, List.take_length] using hdiv)
  · rw [QcI h w z a w.length (w.length - 1)
      (by simp only [mem_Ico]; omega) hz]
    · exact hoff c (w.length - 1) ⟨0, hc⟩ (by omega) hclast
    · intro i hi hzi
      have hi' := (mem_Ico.mp hi).2
      by_contra hne
      exact hearlier i (by omega) hzi
lemma Qft (h : ℕ) (w : List SignedStep) (p a b : ℕ) :
    (p : ℤ) ∣ Qak h w p a b := by
  classical
  unfold Qak
  apply Finset.dvd_sum
  intro i _
  by_cases hpi : TuplePrimeAt w p i
  · simpa only [hpi, ite_true] using (Qgp (h := h) hpi)
  · simp only [hpi, ite_false, dvd_zero]
lemma ActivePrime.distinct_controller {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) :
    ∃ c a b, c ≠ p ∧ a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
      (c : ℤ) ∣ QaD (Qan h w) a b ∧
      ¬(c : ℤ) ∣ Qak h w p a b := by
  obtain ⟨c, a, b, hab, hb, hc, hd, hn⟩ := hp
  refine ⟨c, a, b, ?_, hab, hb, hc, hd, hn⟩
  intro heq
  subst c
  exact hn (Qft h w p a b)
lemma QaN.prefix_occurrences {w : List SignedStep}
    (hw : QaN w) (p n : ℕ) (hn : n ≤ w.length)
    (hp : ∃ j, j < n ∧ TuplePrimeAt w p j) :
    ∃ a b, a < b ∧ b ≤ n ∧ ∀ i, i < n →
      (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b) := by
  classical
  let S := (range n).filter (TuplePrimeAt w p)
  have hS : S.Nonempty := by
    obtain ⟨j, hj, hpj⟩ := hp
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hpj⟩⟩
  let a := S.min' hS
  let b := S.max' hS + 1
  have haS : a ∈ S := min'_mem S hS
  have hbS : b - 1 ∈ S := by
    simpa only [b, Nat.add_sub_cancel] using max'_mem S hS
  have han := (mem_range.mp (mem_filter.mp haS).1)
  have hbn := (mem_range.mp (mem_filter.mp hbS).1)
  have hab : a < b := by
    have h := min'_le S (S.max' hS) (max'_mem S hS)
    dsimp [a, b]
    omega
  refine ⟨a, b, hab, by dsimp [b] at *; omega, ?_⟩
  intro i hi
  constructor
  · intro hpi
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi, hpi⟩
    exact ⟨min'_le S i hiS, Nat.lt_succ_of_le (le_max' S i hiS)⟩
  · rintro ⟨hai, hib⟩
    exact hw p a i (b - 1) hai (by omega) (by omega)
      (mem_filter.mp haS).2 (mem_filter.mp hbS).2
lemma QcJ (h : ℕ) (w : List SignedStep) (p n a b : ℕ)
    (hbn : b ≤ n)
    (hp : ∀ i, i < n → (TuplePrimeAt w p i ↔ a ≤ i ∧ i < b)) :
    Qak h w p 0 n = QaD (Qan h w) a b := by
  classical
  unfold Qak QaD
  calc
    _ = ∑ i ∈ Ico a b, if TuplePrimeAt w p i then Qan h w i else 0 := by
      symm
      apply Finset.sum_subset (Ico_subset_Ico (Nat.zero_le a) hbn)
      intro i hi hin
      have hnot : ¬TuplePrimeAt w p i := by
        intro hpi
        exact hin (mem_Ico.mpr ((hp i (mem_Ico.mp hi).2).mp hpi))
      simp only [hnot, ite_false]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp only [(hp i (lt_of_lt_of_le (mem_Ico.mp hi).2 hbn)).mpr
        ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩, ite_true]
lemma MinimalWord.no_reversed_divisible_interval {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (QaC h s supply) w)
    {a c p : ℕ} (ha : 0 < a) (hac : a + 1 < c) (hc : c < w.length)
    (hp : TuplePrimeAt w p (w.length - 1)) (hnot : ¬TuplePrimeAt w p a) :
    ¬(p : ℤ) ∣ QaD (Qan h w) a c := by
  intro hdiv
  have hpro := QfY h s supply w hw.1.2.1 hw.1.2.2.1
    hw.1.2.2.2.1 hw.1.2.2.2.2.1 hac hc le_rfl hp hnot hdiv
  apply hw.2 (reverseWord (wordSlice w a w.length))
    (Or.inr (QbP (wordSlice_infix w a w.length))) ?_ hpro
  rw [Qbe, QbB w (by omega) le_rfl]
  omega
theorem MinimalWord.active_dichotomy {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : MinimalWord (QaC h s supply) w)
    (hnew : ∀ i, i + 1 < w.length →
      ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qan h w i)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ Qak h w y 0 i := by
  classical
  have hlen : 3 ≤ w.length := hw.1.1
  have hinter : QaN w := hw.1.2.2.2.2.1
  obtain ⟨z, hzlast', hzprev⟩ := hnew (w.length - 2) (by omega)
  have heqlast : w.length - 2 + 1 = w.length - 1 := by omega
  have hzlast : TuplePrimeAt w z (w.length - 1) := heqlast ▸ hzlast'
  have hzearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i := by
    intro i hi hzi
    exact hzprev (hinter z i (w.length - 2) (w.length - 1)
      (by omega) (by omega) (by omega) hzi hzlast)
  have hzactive := hw.1.last_new_active hzlast hzearly hoff
  by_cases hypre : ∃ j, j < w.length - 1 ∧ TuplePrimeAt w y j
  · obtain ⟨a, b, hab, hbn, hyinterval⟩ :=
      hinter.prefix_occurrences y (w.length - 1) (by omega) hypre
    have hyeq := QcJ h w y (w.length - 1) a b hbn hyinterval
    by_cases hzd : (z : ℤ) ∣ Qak h w y 0 (w.length - 1)
    · have hdiv : (z : ℤ) ∣ QaD (Qan h w) a b := by
        rwa [hyeq] at hzd
      have hab2 : a + 1 < b := by
        by_contra hn
        have hb : b = a + 1 := by omega
        have hd := hoff z a ⟨w.length - 1, hzlast⟩ (by omega) (hzearly a (by omega))
        exact hd (by simpa only [hb, Qcf] using hdiv)
      have ha : a = 0 := by
        by_contra hn
        exact hw.no_reversed_divisible_interval (by omega) hab2 (by omega)
          hzlast (hzearly a (by omega)) hdiv
      obtain ⟨z', hz'one, hz'zero⟩ := hnew 0 (by omega)
      obtain ⟨a', b', hab', hb'b, hz'interval⟩ :=
        hinter.prefix_occurrences z' b (by omega) ⟨1, by omega, hz'one⟩
      have ha' : a' = 1 := by
        have hle := ((hz'interval 1 (by omega)).mp hz'one).1
        have hne : a' ≠ 0 := by
          intro heq
          have hp := (hz'interval a' (by omega)).mpr ⟨le_rfl, hab'⟩
          exact hz'zero (by simpa only [heq] using hp)
        omega
      have hzeq := QcJ h w z' b a' b' hb'b hz'interval
      have hnonzero : ¬(z : ℤ) ∣ Qak h w z' 0 b := by
        intro hzero
        have hdiv' : (z : ℤ) ∣ QaD (Qan h w) 1 b' := by
          simpa only [hzeq, ha'] using hzero
        have hb' : 2 < b' := by
          by_contra hn
          have hb'eq : b' = 1 + 1 := by omega
          exact (hoff z 1 ⟨w.length - 1, hzlast⟩ (by omega) (hzearly 1 (by omega)))
            (by simpa only [hb'eq, Qcf] using hdiv')
        exact hw.no_reversed_divisible_interval (by omega) hb' (by omega)
          hzlast (hzearly 1 (by omega)) hdiv'
      have hz'active : ActivePrime h w z' := by
        refine ⟨z, 0, b, by omega, by omega, ⟨w.length - 1, hzlast⟩, ?_, hnonzero⟩
        simpa only [ha] using hdiv
      right
      refine ⟨z', 1, hz'active, hz'one, ?_⟩
      have hyzero : TuplePrimeAt w y 0 := (hyinterval 0 (by omega)).mpr ⟨by omega, by omega⟩
      rw [QcI h w y 0 1 0 (by simp) hyzero]
      · exact hoff z' 0 ⟨1, hz'one⟩ (by omega) hz'zero
      · intro i hi _
        have := mem_Ico.mp hi
        omega
    · exact Or.inr ⟨z, w.length - 1, hzactive, hzlast, hzd⟩
  · left
    have hyearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w y i := by
      intro i hi hpi
      exact hypre ⟨i, hi, hpi⟩
    obtain ⟨j, hyj⟩ := hy
    have hj := hyj.index_lt
    have hjeq : j = w.length - 1 := by
      by_contra hn
      exact hyearly j (by omega) hyj
    exact hw.1.last_new_active (hjeq ▸ hyj) hyearly hoff
lemma Qc4 (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i + 1].tuple.primeFactors ≠ w[i].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i + 1].tuple.primeFactors ⊆ w[i].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpb, hpa⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpb
  refine ⟨p, (QaT w p (i + 1) hi).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpai := (QaT w p i hi0).mp hpi
  exact hpa (Nat.mem_primeFactors.mpr ⟨hpai.1, hpai.2, (hsq _ ha).ne_zero⟩)
theorem MinimalWord.active_dichotomy_of_squarefree {h s J : ℕ}
    {supply : ℕ → ℕ → Prop} {w : List SignedStep}
    (hw : MinimalWord (QaC h s supply) w)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (y : ℕ) (hy : ∃ j, TuplePrimeAt w y j) :
    ActivePrime h w y ∨ ∃ z i, ActivePrime h w z ∧ TuplePrimeAt w z i ∧
      ¬(z : ℤ) ∣ Qak h w y 0 i := by
  apply hw.active_dichotomy (Qc4 w J hsq hcard hw.1.2.2.2.1) ?_ y hy
  intro p i hseen hi hnot
  apply QgX hsupport p i ?_ hi hnot
  obtain ⟨j, hj⟩ := hseen
  exact ⟨j, hj.index_lt, hj⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
def DependsOn (support : Finset ι) (F : (ι → A) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ support, x i = y i) → F x = F y
noncomputable def QaO (I : W → (ι → A) → Bool) (S : Finset W)
    (x : ι → A) : ℝ := ∏ w ∈ S, if I w x then 1 else 0
noncomputable def QaA (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)
def witnessSupport (support : W → Finset ι) (S : Finset W) : Finset ι :=
  S.biUnion support
omit [DecidableEq W] in
lemma QeN (a : ι → A) (F : W → (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => ∑ w : W, F w y) x = ∑ w : W, mixedDifference a (F w) x := by
  unfold mixedDifference
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
lemma Qck (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => c * F y) x = c * mixedDifference a F x := by
  unfold mixedDifference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring
lemma QeL (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (i : ι) (hF : ∀ u v, (∀ j, j ≠ i → u j = v j) → F u = F v) :
    mixedDifference a F x = 0 := by
  have hterm (S : Finset ι) (hiS : i ∉ S) :
      (-1 : ℝ) ^ Sᶜ.card * F (Qah S a x) +
        (-1 : ℝ) ^ (insert i S)ᶜ.card * F (Qah (insert i S) a x) = 0 := by
    have hvalues : F (Qah S a x) = F (Qah (insert i S) a x) := by
      apply hF
      intro j hji
      simp [QaZ, hji]
    have hcard : Sᶜ.card = (insert i S)ᶜ.card + 1 := by
      rw [← insert_compl_insert hiS, card_insert_of_notMem (by simp)]
    rw [hcard, pow_succ, hvalues]
    ring
  unfold mixedDifference
  have hpowerset : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by ext; simp
  rw [← hpowerset, ← insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  exact hterm S (fun hi => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hi)).1 rfl)
omit [Fintype ι] [DecidableEq ι] in
lemma QgG (I : W → (ι → A) → Bool) (x : ι → A) :
    QaA I x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * QaO I S x := by
  unfold QaA QaO
  have h := Finset.prod_sub (fun _ : W => (1 : ℝ)) (fun w => if I w x then 1 else 0) Finset.univ
  simpa using h
omit [Fintype ι] [Fintype W] [DecidableEq W] in
lemma QgI (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (S : Finset W) (i : ι)
    (hi : i ∉ witnessSupport support S) (x y : ι → A)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    QaO I S x = QaO I S y := by
  unfold QaO
  apply Finset.prod_congr rfl
  intro w hw
  have hIw : I w x = I w y := hdepends w x y (by
    intro j hj
    apply hxy j
    intro hji
    exact hi (Finset.mem_biUnion.mpr ⟨w, hw, hji ▸ hj⟩))
  rw [hIw]
theorem QeK (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (QaA I) x ≠ 0) :
    ∃ S : Finset W, witnessSupport support S = Finset.univ ∧
      ∃ H : Finset ι, ∀ w ∈ S, I w (Qah H a x) = true := by
  have hexp : mixedDifference a (QaA I) x =
      ∑ S : Finset W, (-1 : ℝ) ^ S.card * mixedDifference a (QaO I S) x := by
    have hf : QaA I =
        (fun y => ∑ S : Finset W, (-1 : ℝ) ^ S.card * QaO I S y) :=
      funext (QgG I)
    rw [hf, QeN]
    simp_rw [Qck]
  have hterm : ∃ S : Finset W, mixedDifference a (QaO I S) x ≠ 0 := by
    by_contra! hall
    apply hnonzero
    rw [hexp]
    simp only [hall, mul_zero, Finset.sum_const_zero]
  obtain ⟨S, hS⟩ := hterm
  have hcover : witnessSupport support S = Finset.univ := by
    by_contra hc
    have hex : ∃ i, i ∉ witnessSupport support S := by
      by_contra! hn
      exact hc (Finset.eq_univ_of_forall hn)
    obtain ⟨i, hi⟩ := hex
    exact hS (QeL a (QaO I S) x i
      (QgI support I hdepends S i hi))
  obtain ⟨H, hH⟩ := Qei a (QaO I S) x hS
  refine ⟨S, hcover, H, ?_⟩
  intro w hw
  by_contra hIw
  have hz : QaO I S (Qah H a x) = 0 := by
    unfold QaO
    apply Finset.prod_eq_zero hw
    simp [Bool.eq_false_iff.mpr hIw]
  exact hH hz
theorem Qek (support : W → Finset ι) (S : Finset W)
    (hS : witnessSupport support S = Finset.univ) (B : ℕ)
    (hB : ∀ w ∈ S, (support w).card ≤ B) :
    ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧
      Fintype.card ι ≤ R.card * B ∧
      ∀ w ∈ R, ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
  classical
  have hex : ∃ n : ℕ, ∃ R ⊆ S, witnessSupport support R = Finset.univ ∧ R.card = n :=
    ⟨S.card, S, Finset.Subset.refl S, hS, rfl⟩
  obtain ⟨R, hRS, hcover, hcard⟩ := Nat.find_spec hex
  have hminimal (R' : Finset W) (hR' : R' ⊆ S) (hc : witnessSupport support R' = Finset.univ) :
      R.card ≤ R'.card := by
    have h := Nat.find_min' hex ⟨R', hR', hc, rfl⟩
    omega
  refine ⟨R, hRS, hcover, ?_, ?_⟩
  · calc
      Fintype.card ι = (witnessSupport support R).card := by rw [hcover, Finset.card_univ]
      _ ≤ ∑ w ∈ R, (support w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ R, B := Finset.sum_le_sum (fun w hw => hB w (hRS hw))
      _ = R.card * B := by simp
  · intro w hw
    by_contra hn
    push Not at hn
    have hdeleted : witnessSupport support (R.erase w) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hi : i ∈ witnessSupport support R := by rw [hcover]; exact Finset.mem_univ _
      obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
      by_cases hvw : v = w
      · subst v
        obtain ⟨v, hvR, hvw, hiv⟩ := hn i hiv
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hvR⟩, hiv⟩
      · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hv⟩, hiv⟩
    have hmin := hminimal (R.erase w) (Finset.erase_subset _ _ |>.trans hRS) hdeleted
    have hlt := Finset.card_erase_lt_of_mem hw
    omega
theorem QeM (support : W → Finset ι) (I : W → (ι → A) → Bool)
    (hdepends : ∀ w, DependsOn (support w) (I w)) (a x : ι → A)
    (hnonzero : mixedDifference a (QaA I) x ≠ 0)
    (B T : ℕ) (hB : ∀ w, (support w).card ≤ B) (hT : T * B < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (Qah H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, mark w ∈ support w ∧ ∀ v ∈ R, v ≠ w → mark w ∉ support v := by
  classical
  obtain ⟨S, hS, H, hH⟩ := QeK support I hdepends a x hnonzero
  obtain ⟨Q, hQS, hcover, hcount, hprivate⟩ := Qek support S hS B
    (fun w _ => hB w)
  have hTQ : T ≤ Q.card := by nlinarith
  obtain ⟨R, hRQ, hRcard⟩ := Finset.exists_subset_card_eq hTQ
  have hp (w : R) : ∃ i ∈ support w, ∀ v ∈ R, v ≠ w → i ∉ support v := by
    obtain ⟨i, hi, hnot⟩ := hprivate w (hRQ w.property)
    exact ⟨i, hi, fun v hv hne => hnot v (hRQ hv) hne⟩
  choose mark hmark using hp
  refine ⟨R, hRcard, H, (fun w hw => hH w (hQS (hRQ hw))), mark, ?_, hmark⟩
  intro u v huv
  by_contra hne
  have hmem : mark u ∈ support v := by rw [huv]; exact (hmark v).1
  exact (hmark u).2 v v.property (fun heq => hne (Subtype.ext heq.symm)) hmem
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qag : List SignedStep → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ Qag w
lemma QaI (p : ℕ) (w : List SignedStep) :
    p ∈ Qag w ↔ ∃ a ∈ w, p ∈ a.tuple.primeFactors := by
  induction w with
  | nil => simp [Qag]
  | cons a w ih => simp only [Qag, mem_union, ih, List.mem_cons]; aesop
lemma QaB (p : ℕ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree a.tuple) :
    p ∈ Qag w ↔ ∃ i, TuplePrimeAt w p i := by
  rw [QaI]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hprime := Nat.mem_primeFactors.mp hp
    exact ⟨i, hprime.1, a, hi, hprime.2.1⟩
  · rintro ⟨i, hp, a, hi, hpa⟩
    have ha : a ∈ w := List.mem_iff_getElem?.mpr ⟨i, hi⟩
    exact ⟨a, ha, Nat.mem_primeFactors.mpr ⟨hp, hpa, (hsq a ha).ne_zero⟩⟩
lemma QgT (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (Qag w).card ≤ w.length * J := by
  induction w with
  | nil => simp [Qag]
  | cons a w ih =>
      have hw := ih (fun b hb => hcard b (List.mem_cons_of_mem a hb))
      have ha := hcard a (List.mem_cons_self)
      calc
        (Qag (a :: w)).card ≤ a.tuple.primeFactors.card + (Qag w).card :=
          Finset.card_union_le _ _
        _ ≤ J + w.length * J := Nat.add_le_add ha hw
        _ = (a :: w).length * J := by simp [Nat.add_mul, Nat.add_comm]
def Qa4 {ι : Type*} [Fintype ι] (prime : ι → ℕ) (w : List SignedStep) : Finset ι :=
  Finset.univ.filter (fun i => prime i ∈ Qag w)
lemma QgP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hinj : Function.Injective prime) (w : List SignedStep) (J : ℕ)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (Qa4 prime w).card ≤ w.length * J := by
  apply (Finset.card_le_card_of_injOn prime ?_ (fun _ _ _ _ heq => hinj heq)).trans
    (QgT w J hcard)
  intro i hi
  exact (Finset.mem_filter.mp hi).2
lemma Qdb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hinj : Function.Injective prime) (w : List SignedStep) (s J : ℕ)
    (hlen : w.length ≤ s) (hcard : ∀ a ∈ w, a.tuple.primeFactors.card ≤ J) :
    (Qa4 prime w).card ≤ s * J :=
  (QgP prime hinj w J hcard).trans (Nat.mul_le_mul_right J hlen)
theorem QeX {ι W A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype W] [DecidableEq W] (prime : ι → ℕ) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (Qa4 prime (word w)) (I w))
    (hnonzero : mixedDifference a (QaA I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ R : Finset W, R.card = T ∧ ∃ H : Finset ι,
      (∀ w ∈ R, I w (Qah H a x) = true) ∧
      ∃ mark : R → ι, Function.Injective mark ∧
        ∀ w : R, (∃ i, TuplePrimeAt (word w) (prime (mark w)) i) ∧
          ∀ v ∈ R, v ≠ w → ¬∃ i, TuplePrimeAt (word v) (prime (mark w)) i := by
  obtain ⟨R, hR, H, hI, mark, hinjmark, hmark⟩ :=
    QeM (fun w => Qa4 prime (word w))
      I hdepends a x hnonzero (s * J) T
      (fun w => Qdb prime hinj (word w) s J (hlen w) (hcard w)) hT
  refine ⟨R, hR, H, hI, mark, hinjmark, ?_⟩
  intro w
  constructor
  · apply (QaB _ _ (hsq w)).mp
    exact (Finset.mem_filter.mp (hmark w).1).2
  · intro v hv hne hocc
    apply (hmark w).2 v hv hne
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (QaB _ _ (hsq v)).mpr hocc⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QbF {n : ℕ} (h : ℕ) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, j < i → z ∉ Qag (word j)
noncomputable def QbE {n : ℕ} (h : ℕ) (word : Fin n → List SignedStep)
    (i : Fin n) : Prop :=
  ∃ z, ActivePrime h (word i) z ∧ ∀ j : Fin n, i < j → z ∉ Qag (word j)
theorem Qf3 {n K h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (QaC h s supply) (word i))
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ word i → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i) p j →
      ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding)
    (hmark : ∀ i, mark i ∈ Qag (word i))
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j)) :
    ∃ R : Finset (Fin n), K ≤ R.card ∧
      ((∀ i ∈ R, QbF h word i) ∨
       (∀ i ∈ R, QbE h word i) ∨
       (∀ i ∈ R, attachment i ≤ position i ∧
         ∃ z r j, j < i ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : ℤ) ∣ Qak h (word i) (mark i) 0 r ∧
           z ∈ Qag (word j)) ∨
       (∀ i ∈ R, position i < attachment i ∧
         ∃ z r j, i < j ∧ ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
           ¬(z : ℤ) ∣ Qak h (word i) (mark i) 0 r ∧
           z ∈ Qag (word j))) := by
  classical
  let B : Finset (Fin n) := univ.filter (QbF h word)
  let A : Finset (Fin n) := univ.filter (QbE h word)
  let C : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ attachment i ≤ position i)
  let D : Finset (Fin n) := univ.filter (fun i =>
    i ∉ B ∧ i ∉ A ∧ position i < attachment i)
  have hcover : B ∪ A ∪ C ∪ D = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hiB : i ∈ B
    · simp only [mem_union]; tauto
    by_cases hiA : i ∈ A
    · simp only [mem_union]; tauto
    by_cases hi : attachment i ≤ position i
    · have hiC : i ∈ C := mem_filter.mpr ⟨mem_univ _, hiB, hiA, hi⟩
      simp only [mem_union]; tauto
    · have hiD : i ∈ D := mem_filter.mpr ⟨mem_univ _, hiB, hiA, by omega⟩
      simp only [mem_union]; tauto
  have hcount : n ≤ B.card + A.card + C.card + D.card := by
    have hBA := card_union_le B A
    have hBAC := card_union_le (B ∪ A) C
    have hBACD := card_union_le (B ∪ A ∪ C) D
    rw [hcover, card_univ, Fintype.card_fin] at hBACD
    omega
  have hcompare (i : Fin n) (hiB : i ∉ B) (hiA : i ∉ A) :
      ∃ z r, ActivePrime h (word i) z ∧ TuplePrimeAt (word i) z r ∧
        ¬(z : ℤ) ∣ Qak h (word i) (mark i) 0 r ∧
        (∃ j : Fin n, j < i ∧ z ∈ Qag (word j)) ∧
        (∃ j : Fin n, i < j ∧ z ∈ Qag (word j)) := by
    have hnotactive : ¬ActivePrime h (word i) (mark i) := by
      intro ha
      apply hiB
      exact mem_filter.mpr ⟨mem_univ _, mark i, ha,
        fun j hji => hprivate i j (ne_of_lt hji)⟩
    have hocc := (QaB (mark i) (word i) (hsq i)).mp (hmark i)
    rcases (hminimal i).active_dichotomy_of_squarefree (hsq i) (hcard i) (hsupport i)
      (mark i) hocc with ha | ⟨z, r, hz, hzr, hn⟩
    · exact False.elim (hnotactive ha)
    · refine ⟨z, r, hz, hzr, hn, ?_, ?_⟩
      · by_contra! hj
        exact hiB (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
      · by_contra! hj
        exact hiA (mem_filter.mpr ⟨mem_univ _, z, hz, hj⟩)
  by_cases hB : K ≤ B.card
  · exact ⟨B, hB, Or.inl (fun i hi => (mem_filter.mp hi).2)⟩
  by_cases hA : K ≤ A.card
  · exact ⟨A, hA, Or.inr (Or.inl (fun i hi => (mem_filter.mp hi).2))⟩
  by_cases hC : K ≤ C.card
  · refine ⟨C, hC, Or.inr (Or.inr (Or.inl ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, ⟨j, hji, hzj⟩, _⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hji, hz, hzr, hn, hzj⟩
  · have hD : K ≤ D.card := by omega
    refine ⟨D, hD, Or.inr (Or.inr (Or.inr ?_))⟩
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨hiB, hiA, htime⟩
    obtain ⟨z, r, hz, hzr, hn, _, ⟨j, hij, hzj⟩⟩ := hcompare i hiB hiA
    exact ⟨htime, z, r, j, hij, hz, hzr, hn, hzj⟩
lemma QbR (h : ℕ) (w : List SignedStep) (p a b : ℕ)
    (hsq : ∀ t ∈ w, Squarefree t.tuple) (hp : p ∉ Qag w) :
    Qak h w p a b = 0 := by
  classical
  unfold Qak
  apply sum_eq_zero
  intro i _
  have hnot : ¬TuplePrimeAt w p i := fun hpi =>
    hp ((QaB p w hsq).mpr ⟨i, hpi⟩)
  simp only [hnot, ite_false]
lemma ActivePrime.QaI {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) (hsq : ∀ t ∈ w, Squarefree t.tuple) :
    p ∈ Qag w := by
  by_contra hnot
  obtain ⟨c, a, b, _, _, _, _, hnonzero⟩ := hp
  apply hnonzero
  rw [QbR h w p a b hsq hnot]
  exact dvd_zero _
theorem Qf1 {n h : ℕ} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hfresh : ∀ i ∈ R, QbF h word i) :
    ∃ z : R → ℕ, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, i.val < j.val → z j ∉ Qag (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, j < i.val → z ∉ Qag (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hij => (hz j).2 i hij⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz j).2 i hij (heq ▸ (hz i).1.QaI (hsq i))
  · exact (hz i).2 j hji (heq.symm ▸ (hz j).1.QaI (hsq j))
theorem Qf0 {n h : ℕ} (word : Fin n → List SignedStep)
    (R : Finset (Fin n)) (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hfresh : ∀ i ∈ R, QbE h word i) :
    ∃ z : R → ℕ, Function.Injective z ∧
      (∀ i : R, ActivePrime h (word i) (z i)) ∧
      ∀ i j : R, j.val < i.val → z j ∉ Qag (word i) := by
  classical
  have hex (i : R) : ∃ z, ActivePrime h (word i) z ∧
      ∀ j : Fin n, i.val < j → z ∉ Qag (word j) := hfresh i i.property
  choose z hz using hex
  refine ⟨z, ?_, (fun i => (hz i).1), fun i j hji => (hz j).2 i hji⟩
  intro i j heq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (hz i).2 j hij (heq.symm ▸ (hz j).1.QaI (hsq j))
  · exact (hz j).2 i hji (heq ▸ (hz i).1.QaI (hsq i))
lemma Qcy {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j))
    {i j : Fin n} (hij : i ≠ j) {z : ℕ}
    (hi : z ∈ Qag (word i)) (hj : z ∈ Qag (word j)) :
    ∀ k, z ≠ mark k := by
  intro k heq
  by_cases hki : k = i
  · subst k
    exact hprivate i j hij.symm (heq ▸ hj)
  · exact hprivate k i (fun heq => hki heq.symm) (heq ▸ hi)
lemma QdY {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j))
    {i j k : Fin n} (hji : j < i) (hik : i < k) (hpos : attachment k ≤ position k) :
    mark k ∉ Qag (word i) ∧ mark k ∉ Qag (word j) ∧
      ∀ v ∈ Ico (attachment j) (attachment i), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_lt hik), hprivate k j (ne_of_lt (hji.trans hik)), ?_⟩
  intro v hv heq
  have hle := horder hik.le
  have hv' := (mem_Ico.mp hv).2
  omega
lemma Qez {n : ℕ} (word : Fin n → List SignedStep)
    (mark : Fin n → ℕ) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j))
    {i j k : Fin n} (hij : i < j) (hki : k < i) (hpos : position k < attachment k) :
    mark k ∉ Qag (word i) ∧ mark k ∉ Qag (word j) ∧
      ∀ v ∈ Ico (attachment i) (attachment j), v ≠ position k := by
  refine ⟨hprivate k i (ne_of_gt hki), hprivate k j (ne_of_gt (hki.trans hij)), ?_⟩
  intro v hv heq
  have hle := horder hki.le
  have hv' := (mem_Ico.mp hv).1
  omega
lemma PositiveWord.comparison_relation {h p ri rj : ℕ} {xi xj : ℤ}
    {wi wj : List SignedStep} (hi : PositiveWord h xi wi) (hj : PositiveWord h xj wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : ℤ) ∣ (xi + Qad h (wi.take ri)) -
      (xj + Qad h (wj.take rj)) :=
  (hi.tuplePrime_departure hpi).sub (hj.tuplePrime_departure hpj)
lemma QgS (h : ℕ) (w : List SignedStep) (p a b : ℕ)
    (hp : ∀ i ∈ Ico a b, ¬TuplePrimeAt w p i) :
    Qak h w p a b = 0 := by
  classical
  unfold Qak
  apply sum_eq_zero
  intro i hi
  simp only [hp i hi, ite_false]
lemma QcK (h : ℕ) (w : List SignedStep)
    (p a b position : ℕ) (hunique : ∀ i, TuplePrimeAt w p i → i = position)
    (hposition : ∀ i ∈ Ico a b, i ≠ position) :
    Qak h w p a b = 0 := by
  apply QgS
  intro i hi hpi
  exact hposition i hi (hunique i hpi)
lemma PositiveWord.main_comparison_relation {h p ai aj ri rj : ℕ} {x : ℤ}
    {main wi wj : List SignedStep} (haji : aj ≤ ai)
    (hi : PositiveWord h (x + Qad h (main.take ai)) wi)
    (hj : PositiveWord h (x + Qad h (main.take aj)) wj)
    (hpi : TuplePrimeAt wi p ri) (hpj : TuplePrimeAt wj p rj) :
    (p : ℤ) ∣ QaD (Qan h main) aj ai +
      Qad h (wi.take ri) - Qad h (wj.take rj) := by
  have hr := hi.comparison_relation hj hpi hpj
  rw [Qce _ haji]
  simp only [QbA] at hr ⊢
  convert! hr using 1
  ring
lemma QdZ {n h : ℕ}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hji : j < i) (hpos : attachment i ≤ position i)
    (ri rj : ℕ) :
    Qak h main (mark i) (attachment j) (attachment i) +
      Qak h (word i) (mark i) 0 ri -
      Qak h (word j) (mark i) 0 rj =
      Qak h (word i) (mark i) 0 ri := by
  have hm : Qak h main (mark i) (attachment j) (attachment i) = 0 := by
    apply QcK h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).2
    omega
  have hjzero := QbR h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_lt hji))
  rw [hm, hjzero]
  ring
lemma QeA {n h : ℕ}
    (main : List SignedStep) (word : Fin n → List SignedStep) (mark : Fin n → ℕ)
    (attachment position : Fin n → ℕ)
    (hsq : ∀ i t, t ∈ word i → Squarefree t.tuple)
    (hprivate : ∀ i j, j ≠ i → mark i ∉ Qag (word j))
    (hmain : ∀ i v, TuplePrimeAt main (mark i) v → v = position i)
    {i j : Fin n} (hij : i < j) (hpos : position i < attachment i)
    (ri rj : ℕ) :
    Qak h main (mark i) (attachment i) (attachment j) +
      Qak h (word j) (mark i) 0 rj -
      Qak h (word i) (mark i) 0 ri =
      -Qak h (word i) (mark i) 0 ri := by
  have hm : Qak h main (mark i) (attachment i) (attachment j) = 0 := by
    apply QcK h main (mark i) _ _ (position i) (hmain i)
    intro v hv heq
    have hv' := (mem_Ico.mp hv).1
    omega
  have hjzero := QbR h (word j) (mark i) 0 rj
    (hsq j) (hprivate i j (ne_of_gt hij))
  rw [hm, hjzero]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure Qaa (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
def Realizes (w : Qaa ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple
def monomial (w : Qaa ι) (h : ℕ) (i : Fin w.word.length) : PrimeMonomial ι where
  coefficient := (if (w.word[i.val]'i.isLt).forward then 1 else -1) * (h : ℤ) * (w.word[i.val]'i.isLt).padding
  labels := w.labels i
omit [DecidableEq ι] in
lemma monomial_eval (w : Qaa ι) (h : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (i : Fin w.word.length) :
    (w.monomial h i).eval (fun j => (value j : ℤ)) = Qan h w.word i := by
  rw [QbS h w.word i i.isLt]
  unfold monomial PrimeMonomial.eval SignedStep.displacement
  rw [← Nat.cast_prod, hw i]
omit [DecidableEq ι] in
lemma QbH (w : Qaa ι) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (i : Fin w.word.length) :
    y ∈ w.labels i ↔ TuplePrimeAt w.word (value y) i := by
  rw [QaT w.word (value y) i i.isLt, ← hw i]
  constructor
  · intro hy
    exact ⟨hprime y, Finset.dvd_prod_of_mem value hy⟩
  · rintro ⟨_, hy⟩
    obtain ⟨j, hj, hyj⟩ := ((hprime y).prime.dvd_finsetProd_iff value).mp hy
    have heq := hinj ((Nat.prime_dvd_prime_iff_eq (hprime y) (hprime j)).mp hyj)
    exact heq.symm ▸ hj
def Qao (w : Qaa ι) (h a b : ℕ) (i : Fin w.word.length) : PrimeMonomial ι :=
  if a ≤ i.val ∧ i.val < b then w.monomial h i else ⟨0, ∅⟩
lemma Qey (w : Qaa ι) (h a b : ℕ) (y : ι) :
    y ∈ Qap (w.Qao h a b) ↔
      ∃ i : Fin w.word.length, a ≤ i.val ∧ i.val < b ∧ y ∈ w.labels i := by
  simp only [Qap, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hab : a ≤ i.val ∧ i.val < b
    · exact ⟨i, hab.1, hab.2, by simpa only [Qao, if_pos hab, monomial] using hi⟩
    · simp only [Qao, if_neg hab, notMem_empty] at hi
  · rintro ⟨i, hai, hib, hi⟩
    exact ⟨i, by simpa only [Qao, if_pos (And.intro hai hib), monomial] using hi⟩
end Qaa
lemma QcA (n a b : ℕ) (D : ℕ → ℤ) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then D i.val else 0) = ∑ i ∈ Ico a b, D i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if a ≤ i ∧ i < b then D i else 0) n]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq ι] in
lemma Qbv (w : Qaa ι) (h a b : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) :
    Qax (w.Qao h a b) (fun j => (value j : ℤ)) =
      QaD (Qan h w.word) a b := by
  unfold Qax
  have ht (i : Fin w.word.length) :
      (w.Qao h a b i).eval (fun j => (value j : ℤ)) =
        if a ≤ i.val ∧ i.val < b then Qan h w.word i.val else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [Qao, if_pos hi]
      exact w.monomial_eval h value hw i
    · simp only [Qao, if_neg hi, PrimeMonomial.eval, zero_mul]
  simp_rw [ht]
  exact QcA _ _ _ _ hb
lemma Qbu (w : Qaa ι) (h a b : ℕ)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) (y : ι) :
    QaJ (w.Qao h a b) y (fun j => (value j : ℤ)) =
      Qak h w.word (value y) a b := by
  classical
  unfold QaJ
  have ht (i : Fin w.word.length) :
      (if y ∈ (w.Qao h a b i).labels
        then (w.Qao h a b i).eval (fun j => (value j : ℤ)) else 0) =
      if a ≤ i.val ∧ i.val < b then
        (if TuplePrimeAt w.word (value y) i.val then Qan h w.word i.val else 0)
      else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [Qao, if_pos hi, monomial]
      by_cases hy : y ∈ w.labels i
      · have hp := (w.QbH value hinj hprime hw y i).mp hy
        simp only [hy, hp, ite_true]
        exact w.monomial_eval h value hw i
      · have hp : ¬TuplePrimeAt w.word (value y) i.val := fun hp =>
          hy ((w.QbH value hinj hprime hw y i).mpr hp)
        simp only [hy, hp, ite_false]
    · simp only [Qao, if_neg hi, notMem_empty, ite_false]
  simp_rw [ht]
  unfold Qak
  exact QcA w.word.length a b
    (fun i => if TuplePrimeAt w.word (value y) i then Qan h w.word i else 0) hb
end Qaa
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]
def relationAdd (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) : τ ⊕ σ → PrimeMonomial ι :=
  Sum.elim m n
def relationNeg (m : τ → PrimeMonomial ι) (t : τ) : PrimeMonomial ι :=
  ⟨-(m t).coefficient, (m t).labels⟩
omit [DecidableEq ι] in
lemma Qcu (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) (x : ι → ℤ) :
    Qax (relationAdd m n) x = Qax m x + Qax n x := by
  simp [Qax, relationAdd, Fintype.sum_sum_type]
omit [DecidableEq ι] in
lemma QfL (m : τ → PrimeMonomial ι) (x : ι → ℤ) :
    Qax (relationNeg m) x = -Qax m x := by
  simp [Qax, relationNeg, PrimeMonomial.eval]
lemma Qct (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι)
    (y : ι) (x : ι → ℤ) :
    QaJ (relationAdd m n) y x =
      QaJ m y x + QaJ n y x := by
  simp only [QaJ, relationAdd, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
lemma QfK (m : τ → PrimeMonomial ι) (y : ι) (x : ι → ℤ) :
    QaJ (relationNeg m) y x = -QaJ m y x := by
  unfold QaJ
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ht : y ∈ (m t).labels <;> simp [relationNeg, PrimeMonomial.eval, ht]
lemma Qcv (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) :
    Qap (relationAdd m n) = Qap m ∪ Qap n := by
  ext y
  simp [Qap, relationAdd, Sum.exists]
lemma QfM (m : τ → PrimeMonomial ι) :
    Qap (relationNeg m) = Qap m := rfl
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq ι] in
lemma Qbx (w : Qaa ι) (value : ι → ℕ)
    (hprime : ∀ j, (value j).Prime) (hw : w.Realizes value)
    (p : ℕ) (i : Fin w.word.length) (hp : TuplePrimeAt w.word p i) :
    ∃ c ∈ w.labels i, value c = p := by
  rw [QaT w.word p i i.isLt, ← hw i] at hp
  obtain ⟨c, hc, hpc⟩ := (hp.1.prime.dvd_finsetProd_iff value).mp hp.2
  exact ⟨c, hc, ((Nat.prime_dvd_prime_iff_eq hp.1 (hprime c)).mp hpc).symm⟩
lemma Qbw (w : Qaa ι) (h a b : ℕ)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι)
    (hno : ∀ r, a ≤ r → r < b → ¬TuplePrimeAt w.word (value y) r) :
    y ∉ Qap (w.Qao h a b) := by
  intro hy
  obtain ⟨r, har, hrb, hyr⟩ := (w.Qey h a b y).mp hy
  exact hno r har hrb ((w.QbH value hinj hprime hw y r).mp hyr)
end Qaa
def QaG {ι : Type*} [DecidableEq ι]
    (main wi wj : Qaa ι) (h aj ai ri rj : ℕ) :=
  relationAdd (main.Qao h aj ai)
    (relationAdd (wi.Qao h 0 ri) (relationNeg (wj.Qao h 0 rj)))
lemma QdL {ι : Type*} [DecidableEq ι]
    (main wi wj : Qaa ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) :
    Qax (QaG main wi wj h aj ai ri rj) (fun j => (value j : ℤ)) =
      QaD (Qan h main.word) aj ai +
        Qad h (wi.word.take ri) - Qad h (wj.word.take rj) := by
  rw [QaG, Qcu, Qcu, QfL,
    main.Qbv h aj ai value hm hai,
    wi.Qbv h 0 ri value hi hri, wj.Qbv h 0 rj value hj hrj]
  simp only [QaD, Nat.Ico_zero_eq_range, QbA]
  ring
lemma QdK {ι : Type*} [DecidableEq ι]
    (main wi wj : Qaa ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (hri : ri ≤ wi.word.length) (hrj : rj ≤ wj.word.length) (y : ι) :
    QaJ (QaG main wi wj h aj ai ri rj) y
        (fun j => (value j : ℤ)) =
      Qak h main.word (value y) aj ai +
        Qak h wi.word (value y) 0 ri -
        Qak h wj.word (value y) 0 rj := by
  rw [QaG, Qct, Qct, QfK,
    main.Qbu h aj ai value hinj hprime hm hai y,
    wi.Qbu h 0 ri value hinj hprime hi hri y,
    wj.Qbu h 0 rj value hinj hprime hj hrj y]
  ring
lemma Qb3 {ι : Type*} [DecidableEq ι]
    (main wi wj : Qaa ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value) (y : ι)
    (hmain : ∀ r, aj ≤ r → r < ai → ¬TuplePrimeAt main.word (value y) r)
    (hwi : ∀ r, ¬TuplePrimeAt wi.word (value y) r)
    (hwj : ∀ r, ¬TuplePrimeAt wj.word (value y) r) :
    y ∉ Qap (QaG main wi wj h aj ai ri rj) := by
  rw [QaG, Qcv, Qcv, QfM]
  simp only [mem_union, not_or]
  exact ⟨main.Qbw h aj ai value hinj hprime hm y hmain,
    wi.Qbw h 0 ri value hinj hprime hi y (fun r _ _ => hwi r),
    wj.Qbw h 0 rj value hinj hprime hj y (fun r _ _ => hwj r)⟩
lemma Qb2 {ι : Type*} [DecidableEq ι]
    (main wi wj : Qaa ι) (h aj ai ri rj : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hi : wi.Realizes value) (hj : wj.Realizes value)
    (hai : ai ≤ main.word.length) (haji : aj ≤ ai) (x : ℤ) (selected control : ι)
    (hwi : PositiveWord h (x + Qad h (main.word.take ai)) wi.word)
    (hwj : PositiveWord h (x + Qad h (main.word.take aj)) wj.word)
    (hci : TuplePrimeAt wi.word (value control) ri)
    (hcj : TuplePrimeAt wj.word (value control) rj)
    (hnonzero : ¬(value control : ℤ) ∣
      Qak h main.word (value selected) aj ai +
        Qak h wi.word (value selected) 0 ri -
        Qak h wj.word (value selected) 0 rj) :
    Qay (QaG main wi wj h aj ai ri rj) selected control
      (fun j => (value j : ℤ)) := by
  constructor
  · rw [QdL main wi wj h aj ai ri rj value hm hi hj hai
      hci.index_lt.le hcj.index_lt.le]
    exact hwi.main_comparison_relation haji hwj hci hcj
  · apply Qco
    rw [QdK main wi wj h aj ai ri rj value hinj hprime hm hi hj
      hai hci.index_lt.le hcj.index_lt.le selected]
    exact hnonzero
end TPC
end OAI
namespace OAI
namespace TPC
structure Qa6 (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace Qa6
variable {α : Type*}
def step (w : Qa6 α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : Qa6 α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
end Qa6
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
variable {V : Type*}
def forestNodes : BinaryTree V → List V
  | .nil => []
  | .node v children siblings => v :: (forestNodes children ++ forestNodes siblings)
def forestRoots : BinaryTree V → List V
  | .nil => []
  | .node v _ siblings => v :: forestRoots siblings
def forestAdjacent : BinaryTree V → V → V → Prop
  | .nil, _, _ => False
  | .node v children siblings, x, y =>
      (x = v ∧ y ∈ forestRoots children) ∨ (y = v ∧ x ∈ forestRoots children) ∨
        forestAdjacent children x y ∨ forestAdjacent siblings x y
@[simp] lemma Qb8 (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma Qb9 {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← Qb8]
  apply le_antisymm ht.length_le_card
  have hsurj : Function.Surjective (fun i : Fin (forestNodes t).length => (forestNodes t).get i) := by
    intro v
    exact List.mem_iff_get.mp (hcover v)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
variable {V W : Type*}
@[simp] lemma Qeo (f : V → W) (t : BinaryTree V) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [BinaryTree.map, *]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
structure ForestPathData (N segments : ℕ) where
  vertices : ℕ
  vertex_bound : vertices ≤ N
  graph : SimpleGraph (Fin vertices)
  acyclic : graph.IsAcyclic
  tree : BinaryTree (Fin vertices)
  nodup : (forestNodes tree).Nodup
  cover : ∀ v, v ∈ forestNodes tree
  adjacent : ∀ a b, forestAdjacent tree a b ↔ graph.Adj a b
  color : Fin vertices → Bool
  start : Fin segments → Fin vertices
  finish : Fin segments → Fin vertices
  walk : ∀ i, graph.Walk (start i) (finish i)
  reduced : ∀ i, List.IsChain (· ≠ ·) (walk i).edges
namespace ForestPathData
variable {N segments : ℕ}
def shape (d : ForestPathData N segments) : {t : BinaryTree Bool // t.numNodes ≤ N} :=
  ⟨d.tree.map d.color, by
    rw [Qeo, Qb9 d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [Qb8, Qb9 d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩
abbrev Code (N segments : ℕ) :=
  {t : BinaryTree Bool // t.numNodes ≤ N} × (Fin segments → Fin N × Fin N)
def code (d : ForestPathData N segments) : Code N segments :=
  (d.shape, fun i => (d.index (d.start i), d.index (d.finish i)))
end ForestPathData
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qe9 (h : ℕ) (x : ℤ) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + Qad h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [Qcn, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              Qa5, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            Qa5, add_assoc] using hw ⟨i.val + 1, by simp⟩
namespace Qa6
variable {α : Type*} [Fintype α] [DecidableEq α]
end Qa6
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
end AC0Circuit
abbrev StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
def decodeStep {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩
abbrev QbT (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : QbT pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
abbrev QaQ (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : QbT pairs s //
    MinimalWord (QaC h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
lemma Qgl (d : ℕ) (hd : Squarefree d) (n : ℤ) :
    (d : ℤ) ∣ n ↔ ∀ p ∈ d.primeFactors, (p : ℤ) ∣ n := by
  constructor
  · intro hn p hp
    have hp' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    exact hp'.trans hn
  · intro hn
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr hpq).cast (R := ℤ)
    · exact hn
lemma Qfa (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + Qad h (w.take i.val) := by
  rw [Qe9]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    Qgl _ (hsq _ (List.get_mem _ _)) (n + Qad h (w.take i.val))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
noncomputable def Qam (S : Finset ι) (a : ι → A)
    (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  mixedDifference (fun i : S => a i)
    (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i)
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qf7 (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (x : S → A) (y : {i // i ∉ S} → A) :
    Qam S a F (joinCoordinates S x y) =
      mixedDifference (fun i : S => a i) (fun z => F (joinCoordinates S z y)) x := by
  simp only [Qam, Qa0, QbG]
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qf4 (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |Qam S a F x| ≤ 2 ^ S.card := by
  simpa only [Qam, Fintype.card_coe] using
    QcN (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun z => hF _) (fun i : S => x i)
namespace FiniteLaw
theorem Qef (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (Qam S a F) := by
  rw [Qbt μ S]
  have hinner (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x : S → A =>
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) * F (joinCoordinates S x y)) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent (fun i : S => μ i)).average
          (mixedDifference (fun i : S => a i) (fun x => F (joinCoordinates S x y))) := by
    have hh := Qee (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) =
        ∏ i : S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
      rw [← prod_coe_sort S]
      simp only [Qa0]
    simp_rw [hp]
    rw [← prod_coe_sort S]
    exact hh
  simp_rw [hinner]
  rw [Qa9, Qbt μ S (Qam S a F)]
  simp only [Qf7]
theorem Qeg (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)) =
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average
          (Qam S a (fun x => F (Qah T b x))) := by
  rw [Qcb μ T b]
  have hp (x : ι → A) :
      (∏ i ∈ S, ((if Qah T b x i = a i then (1 : ℝ) else 0) -
        (μ i).weight (a i))) =
      ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
    apply prod_congr rfl
    intro i hi
    have hiT : i ∉ T := fun hiT => (disjoint_left.mp hST hi hiT)
    simp only [QaZ, hiT, ite_false]
  simp_rw [hp]
  rw [Qef μ S a]
  ring
theorem Qf9 (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    |(independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))| ≤
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x =>
          |Qam S a (fun x => F (Qah T b x)) x|) := by
  rw [Qeg μ S T hST a b F, abs_mul,
    abs_of_nonneg (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))]
  exact mul_le_mul_of_nonneg_left (abs_average_le _ _)
    (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qab (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
noncomputable def Qby (P : Finset ℕ) (hV : 0 < Qab P) : FiniteLaw P where
  weight p := (p.val : ℝ)⁻¹ / Qab P
  nonneg p := div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hV.le
  total := by
    rw [← sum_div]
    exact div_self hV.ne'
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma Qfc (P : Finset ℕ) (hV : 0 < Qab P)
    (x : α → P) :
    Qab P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => Qby P hV)).weight x =
      ∏ z, ((x z).val : ℝ)⁻¹ := by
  change Qab P ^ Fintype.card α *
    (∏ z, ((x z).val : ℝ)⁻¹ / Qab P) = _
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hV.ne')
lemma Qfd (P : Finset ℕ) (hV : 0 < Qab P)
    (E : (α → P) → Prop) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) =
      Qab P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => Qby P hV)).probability E := by
  classical
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx, ite_true, mul_one]
    exact (Qfc P hV x).symm
  · simp only [hx, ite_false, mul_zero]
lemma Qfe (P : Finset ℕ) (hV : 0 < Qab P)
    (E : (α → P) → Prop) (B : ℝ)
    (hB : (FiniteLaw.independent (fun _ : α => Qby P hV)).probability E ≤ B) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qab P ^ Fintype.card α * B := by
  rw [Qfd P hV E]
  exact mul_le_mul_of_nonneg_left hB (pow_nonneg hV.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qbk (lit unlit : ℕ) : ℕ :=
  unlit + if lit = 0 then 0 else 1
def Qbi (lit unlit : ℕ) : ℕ :=
  Qbk lit unlit - 1
lemma QeB (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    1 ≤ Qbk lit unlit := by
  unfold Qbk
  split_ifs <;> omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def Qaz (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)
def litOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qaz label i).filter (fun t => lit t = true)
def QaU (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qaz label i).filter (fun t => lit t = false)
omit [Fintype ι] in
lemma lit_unlit_count (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (litOccurrences label lit i).card + (QaU label lit i).card =
      (Qaz label i).card := by
  have he : QaU label lit i =
      (Qaz label i).filter (fun t => ¬lit t = true) := by
    ext t
    simp [QaU]
  rw [litOccurrences, he]
  exact card_filter_add_card_filter_not (s := Qaz label i) (fun t => lit t = true)
def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (Qaz label i).card = 1)
def QaF (label : τ → ι) : Finset ι :=
  univ.filter (fun i => 2 ≤ (Qaz label i).card)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ A : Type*} [DecidableEq ι] [DecidableEq A]
def LitConsistent (L : Finset τ) (label : τ → ι) (target : τ → A) : Prop :=
  ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u
noncomputable def litForcedTarget (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (i : ι) : A := by
  classical
  exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i
omit [DecidableEq A] in
lemma QbJ (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (t : τ) (ht : t ∈ L) :
    litForcedTarget L label target base (label t) = target t := by
  classical
  have hex : ∃ u ∈ L, label u = label t := ⟨t, ht, rfl⟩
  simp only [litForcedTarget, dif_pos hex]
  exact hL _ (Classical.choose_spec hex).1 t ht (Classical.choose_spec hex).2
lemma QeC (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) =
      ∏ i ∈ L.image label, if x i = litForcedTarget L label target base i then (1 : ℝ) else 0 := by
  classical
  have hall : (∀ t ∈ L, x (label t) = target t) ↔
      ∀ i ∈ L.image label, x i = litForcedTarget L label target base i := by
    constructor
    · intro hx i hi
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      rw [QbJ L label target base hL t ht]
      exact hx t ht
    · intro hx t ht
      have hi := hx (label t) (mem_image.mpr ⟨t, ht, rfl⟩)
      rwa [QbJ L label target base hL t ht] at hi
  simp only [Finset.prod_boole, hall]
omit [DecidableEq ι] in
lemma QeD (L : Finset τ) (label : τ → ι) (target : τ → A)
    (hL : ¬LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) = 0 := by
  classical
  have hno : ¬∀ t ∈ L, x (label t) = target t := by
    intro hx
    apply hL
    intro t ht u hu htu
    exact (hx t ht).symm.trans (htu ▸ hx u hu)
  rw [Finset.prod_boole, if_neg hno]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
omit [Fintype ι] [DecidableEq ι] [Fintype A] in
lemma Qdq [DecidableEq τ] (S : Finset τ)
    (label : τ → ι) (target : τ → A) (θ : ι → ℝ) (x : ι → A) :
    (∏ t ∈ S, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∑ U ∈ S.powerset, ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)) *
        ∏ t ∈ S \ U, if x (label t) = target t then (1 : ℝ) else 0 := by
  rw [Finset.prod_sub]
  apply sum_congr rfl
  intro U _
  ring
lemma QdR (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : ¬LitConsistent L label target) :
    (FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))) = 0 := by
  simp only [QeD L label target hL, zero_mul, mul_zero]
  exact FiniteLaw.average_const _ 0
theorem QdQ (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a base : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : LitConsistent L label target) (hSL : Disjoint S (L.image label)) :
    |(FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)))| ≤
      |c| * (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |Qam S a
              (fun x => F (Qah (L.image label) (litForcedTarget L label target base) x)) x|) := by
  simp_rw [QeC L label target base hL]
  rw [FiniteLaw.Qa9, abs_mul]
  calc
    _ ≤ |c| * ((∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |Qam S a
              (fun x => F (Qah (L.image label) (litForcedTarget L label target base) x)) x|)) :=
      mul_le_mul_of_nonneg_left (FiniteLaw.Qf9 μ S (L.image label) hSL a
        (litForcedTarget L label target base) F) (abs_nonneg c)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaj (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma Qbf (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (Qaj B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [Qaj, hx]
lemma Qgu (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) :
    (Qaj B p hp hpB).weight x ≠ 0 ↔ x.val < p := by
  simp [Qaj, ne_of_gt hp]
lemma Qgs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (x : ι → Fin B) :
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).weight x ≠ 0 ↔
      ∀ i, (x i).val < p i := by
  simp only [FiniteLaw.independent, prod_ne_zero_iff, mem_univ, true_implies,
    Qgu]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QbL {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [if_pos he, if_pos (h x he), le_refl]
  · simp only [if_neg he]
    split_ifs <;> norm_num
theorem Qgt (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (Qaj B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (Qaj B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [Qbf B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [Qbf B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [Qaj, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def Qae (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma Qcj (w : List SignedStep) (p : ℕ) :
    p ∈ Qae w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [Qae, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
def QcM {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((Qad h (w.take k.val) : ℤ) : ZMod (p i))
theorem QfO {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ Qae w, ∃ i, p i = q) :
    QcM p h w r ↔ PositiveWord h n w := by
  rw [Qfa h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ Qae w :=
      (Qcj w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (QbN (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (QbN (r i) n _ (hn i)).mp (hn' k (p i) hi)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]
omit [DecidableEq ι] in
lemma Qfg (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (x : ι → ℤ) :
    Qax n x = Qax m x := by
  unfold Qax
  rw [← e.sum_comp (fun i => (n i).eval x)]
  exact sum_congr rfl (fun i _ => by rw [hm])
lemma Qff (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (y : ι) (x : ι → ℤ) :
    Qat n y x = Qat m y x := by
  unfold Qat
  rw [← e.sum_comp (fun i => (n i).coefficientAt y x)]
  exact sum_congr rfl (fun i _ => by rw [hm])
lemma Qfl (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) :
    Qap n = Qap m := by
  ext y
  simp only [Qap, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, by simpa only [hm] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa only [hm] using hi⟩
lemma Qfh (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i)
    (selected control : ι) (x : ι → ℤ) :
    Qay n selected control x ↔ Qay m selected control x := by
  unfold Qay
  rw [Qfg e m n hm, Qff e m n hm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev Qbh (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)
structure Qai (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → Qbh n N ι
noncomputable def Qbp {n N : ℕ} {ι : Type*} (d : Qai n N ι) :
    Fin 4 × (Fin n → Option (Qbh n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)
lemma QcF (n N : ℕ) (ι : Type*) :
    Function.Injective (@Qbp n N ι) := by
  classical
  rintro ⟨mode, chosen, slot⟩ ⟨mode', chosen', slot'⟩ heq
  have hmode : mode = mode' := congrArg Prod.fst heq
  have hfun := congrArg Prod.snd heq
  have hchosen : chosen = chosen' := by
    ext i
    have hi := congrFun hfun i
    by_cases h : i ∈ chosen
    · by_cases h' : i ∈ chosen'
      · exact iff_of_true h h'
      · exfalso
        simp [Qbp, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [Qbp, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [Qbp, i.property] using hi
instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (Qai n N ι) :=
  Finite.of_injective _ (QcF n N ι)
noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (Qai n N ι) := Fintype.ofFinite _
lemma Qde (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (Qbh n N ι) = Fintype.card ι ^ 2 * n * (N + 1) ^ 4 := by
  simp only [Qbh, Fintype.card_prod, Fintype.card_fin]
  ring
theorem Qdh (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (Qai n N ι) ≤
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
  have hc := Fintype.card_le_of_injective (@Qbp n N ι)
    (QcF n N ι)
  have heq : Fintype.card (Fin 4 × (Fin n → Option (Qbh n N ι))) =
      4 * (1 + Fintype.card ι ^ 2 * n * (N + 1) ^ 4) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, Qde, Nat.add_comm]
  rw [heq] at hc
  exact hc
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace FiniteLaw
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem Qe1 {κ : Type*} [LinearOrder κ]
    [Nonempty A] (coordinate : κ → ι)
    (μ : ι → FiniteLaw A) (E : κ → (ι → A) → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (R : Finset κ)
    (hdepends : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ x a,
      E i (Function.update x (coordinate j) a) ↔ E i x)
    (hconditional : ∀ i ∈ R, ∀ x,
      (μ (coordinate i)).probability (fun a => E i (Function.update x (coordinate i) a)) ≤ δ) :
    (independent μ).probability (fun x => ∀ i ∈ R, E i x) ≤ δ ^ R.card := by
  classical
  revert hdepends hconditional
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hdepends hconditional
    by_cases hR : R.Nonempty
    · let i := R.max' hR
      have hi : i ∈ R := max'_mem R hR
      have hjlt (j : κ) (hj : j ∈ R.erase i) : j < i := by
        have hjR := (mem_erase.mp hj).2
        have hji := (mem_erase.mp hj).1
        exact lt_of_le_of_ne (le_max' R j hjR) hji
      have hretained : ∀ x a,
          (∀ j ∈ R.erase i, E j (Function.update x (coordinate i) a)) ↔ ∀ j ∈ R.erase i, E j x := by
        intro x a
        constructor <;> intro hx j hj
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mp (hx j hj)
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mpr (hx j hj)
      have hstep := Qd0 μ (coordinate i) (fun x => ∀ j ∈ R.erase i, E j x)
        (E i) δ hretained (hconditional i hi)
      have hevent : (fun x => ∀ j ∈ R, E j x) =
          (fun x => (∀ j ∈ R.erase i, E j x) ∧ E i x) := by
        funext x
        apply propext
        constructor
        · intro hx
          exact ⟨fun j hj => hx j (mem_erase.mp hj).2, hx i hi⟩
        · rintro ⟨hx, hxi⟩ j hj
          by_cases hji : j = i
          · simpa only [hji] using hxi
          · exact hx j (mem_erase.mpr ⟨hji, hj⟩)
      rw [hevent]
      apply hstep.trans
      have hrest := ih (R.erase i) (Finset.erase_ssubset hi)
        (fun j hj k hk hjk x a => hdepends j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hjk x a)
        (fun j hj => hconditional j (mem_erase.mp hj).2)
      have hmul := mul_le_mul_of_nonneg_left hrest hδ
      have hcard : R.card = (R.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have hpos := card_pos.mpr hR
        omega
      simpa only [hcard, pow_succ, mul_comm] using hmul
    · have hzero : R = ∅ := not_nonempty_iff_eq_empty.mp hR
      rw [hzero, card_empty, pow_zero]
      exact Qcq _ _
theorem Qe3 {κ : Type*} [LinearOrder κ]
    (τ : κ → Type*) [∀ i, Fintype (τ i)]
    [Nonempty A] (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹)
    (m : (i : κ) → τ i → PrimeMonomial ι) (selected control : κ → ι) (R : Finset κ)
    (hcontrol : ∀ i ∈ R, control i ≠ selected i)
    (htriangular : ∀ i ∈ R, ∀ j ∈ R, i < j →
      selected j ∉ Qap (m i) ∧ control i ≠ selected j) :
    (independent μ).probability (fun x => ∀ i ∈ R,
      Qay (m i) (selected i) (control i) (Qaq value x)) ≤
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ R.card := by
  classical
  let E : κ → (ι → A) → Prop := fun i x =>
    Qay (m i) (selected i) (control i) (Qaq value x)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  apply Qe1 selected μ E _ (by positivity) R ?_ ?_
  · intro i hi j hj hij x a
    exact Qfj (m i) (selected i) (control i) (selected j)
      value x a (htriangular i hi j hj hij).1 (htriangular i hi j hj hij).2
  · intro i hi x
    have hlinear := QeO (μ (selected i)) value hinj
      H N (value (x (control i)))
      (Qat (m i) (selected i) (Qaq value x))
      (QaW (m i) (selected i) (Qaq value x))
      hH hN (hprime _) hlo hhi (hweight (selected i))
    have hevent : (fun a => E i (Function.update x (selected i) a)) =
        (fun a => (value (x (control i)) : ℤ) ∣
          Qat (m i) (selected i) (Qaq value x) * value a +
          QaW (m i) (selected i) (Qaq value x) ∧
          ¬(value (x (control i)) : ℤ) ∣
            Qat (m i) (selected i) (Qaq value x)) := by
      funext a
      exact propext (Qfk (m i) (selected i) (control i)
        (hcontrol i hi) value x a)
    rw [hevent]
    apply hlinear.trans
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hH)
      (by exact_mod_cast hlo (x (control i)))
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure QaL (ι : Type*) [DecidableEq ι] where
  Index : Type
  [indexFintype : Fintype Index]
  [indexOrder : LinearOrder Index]
  Term : Index → Type
  [termFintype : ∀ i, Fintype (Term i)]
  relation : (i : Index) → Term i → PrimeMonomial ι
  selected : Index → ι
  control : Index → ι
  control_ne : ∀ i, control i ≠ selected i
  triangular : ∀ i j, i < j →
    selected j ∉ Qap (relation i) ∧ control i ≠ selected j
namespace QaL
variable {ι : Type*} [DecidableEq ι]
instance (S : QaL ι) : Fintype S.Index := S.indexFintype
instance (S : QaL ι) : LinearOrder S.Index := S.indexOrder
instance (S : QaL ι) (i : S.Index) : Fintype (S.Term i) := S.termFintype i
def size (S : QaL ι) : ℕ := Fintype.card S.Index
def Holds (S : QaL ι) (x : ι → ℤ) : Prop :=
  ∀ i, Qay (S.relation i) (S.selected i) (S.control i) x
theorem Qfv [Fintype ι] {A : Type*} [Fintype A] [Nonempty A]
    (S : QaL ι) (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹) :
    (FiniteLaw.independent μ).probability (fun x => S.Holds (Qaq value x)) ≤
      ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  simpa only [Holds, Finset.mem_univ, forall_true_left, card_univ, size] using
    FiniteLaw.Qe3 S.Term μ value hinj H N hH hN hprime
      hlo hhi hweight S.relation S.selected S.control univ
      (fun i _ => S.control_ne i) (fun i _ j _ hij => S.triangular i j hij)
theorem QfD [Fintype ι] (S : QaL ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N) :
    (∑ x : ι → P, if S.Holds (Qaq Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qab P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  classical
  have hVp : 0 < Qab P := lt_of_lt_of_le zero_lt_one hV
  have hPnonempty : Nonempty P := by
    have hPn : P.Nonempty := by
      by_contra hn
      have hpempty : P = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hz : Qab P = 0 := by
        subst P
        simp [Qab]
      linarith
    obtain ⟨p, hp⟩ := hPn
    exact ⟨⟨p, hp⟩⟩
  have : Nonempty P := hPnonempty
  apply Qfe P hVp _ _
  apply S.Qfv (fun _ => Qby P hVp) Subtype.val
    Subtype.val_injective H N hH hN (fun p => hP p.val p.property)
    (fun p => hlo p.val p.property) (fun p => hhi p.val p.property)
  intro i p
  change (p.val : ℝ)⁻¹ / Qab P ≤ (p.val : ℝ)⁻¹
  exact div_le_self (by positivity) hV
end QaL
end TPC
end OAI
namespace OAI
namespace TPC
structure QbU (ι : Type*) where
  Term : Type
  [termFintype : Fintype Term]
  monomial : Term → PrimeMonomial ι
instance {ι : Type*} (p : QbU ι) : Fintype p.Term := p.termFintype
namespace Qai
variable {n N : ℕ} {ι : Type*} [DecidableEq ι]
abbrev selected (d : Qai n N ι) (i : d.chosen) : ι := (d.slot i).1
abbrev control (d : Qai n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev partner (d : Qai n N ι) (i : d.chosen) : Fin n := (d.slot i).2.2.1
abbrev left (d : Qai n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : Qai n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
abbrev departure (d : Qai n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.1
abbrev Qcm (d : Qai n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.2
def relation (d : Qai n N ι) (main : Qaa ι)
    (word : Fin n → Qaa ι) (h : ℕ) (i : d.chosen) : QbU ι :=
  if d.mode.val < 2 then {
    Term := Fin (word i).word.length
    termFintype := inferInstance
    monomial := (word i).Qao h (d.left i) (d.right i) }
  else if d.mode.val = 2 then {
    Term := Fin main.word.length ⊕ (Fin (word i).word.length ⊕ Fin (word (d.partner i)).word.length)
    termFintype := inferInstance
    monomial := QaG main (word i) (word (d.partner i)) h
      (d.left i) (d.right i) (d.departure i) (d.Qcm i) }
  else {
    Term := Fin main.word.length ⊕ (Fin (word (d.partner i)).word.length ⊕ Fin (word i).word.length)
    termFintype := inferInstance
    monomial := QaG main (word (d.partner i)) (word i) h
      (d.left i) (d.right i) (d.Qcm i) (d.departure i) }
noncomputable abbrev chosenOrder (d : Qai n N ι) : LinearOrder d.chosen :=
  if d.mode.val % 2 = 0 then inferInstance
  else (inferInstance : LinearOrder (OrderDual d.chosen))
def Triangular (d : Qai n N ι) (main : Qaa ι)
    (word : Fin n → Qaa ι) (h : ℕ) : Prop :=
  (∀ i, d.control i ≠ d.selected i) ∧
    ∀ i j, @LT.lt d.chosen d.chosenOrder.toLT i j →
      d.selected j ∉ Qap (d.relation main word h i).monomial ∧
        d.control i ≠ d.selected j
def Holds (d : Qai n N ι) (main : Qaa ι)
    (word : Fin n → Qaa ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i, Qay (d.relation main word h i).monomial (d.selected i) (d.control i) x
noncomputable def toSystem (d : Qai n N ι) (main : Qaa ι)
    (word : Fin n → Qaa ι) (h : ℕ) (ht : d.Triangular main word h) :
    QaL ι where
  Index := d.chosen
  indexFintype := inferInstance
  indexOrder := d.chosenOrder
  Term i := (d.relation main word h i).Term
  termFintype i := (d.relation main word h i).termFintype
  relation i := (d.relation main word h i).monomial
  selected := d.selected
  control := d.control
  control_ne := ht.1
  triangular := ht.2
@[simp] lemma toSystem_size (d : Qai n N ι) (main : Qaa ι)
    (word : Fin n → Qaa ι) (h : ℕ) (ht : d.Triangular main word h) :
    (d.toSystem main word h ht).size = d.chosen.card := by
  exact Fintype.card_coe d.chosen
end Qai
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
structure PatternEquiv (w v : Qaa ι) where
  index : Fin w.word.length ≃ Fin v.word.length
  index_val : ∀ i, (index i).val = i.val
  monomial : ∀ h i, v.monomial h (index i) = w.monomial h i
omit [DecidableEq ι] in
lemma PatternEquiv.interval {w v : Qaa ι} (e : PatternEquiv w v)
    (h a b : ℕ) (i : Fin w.word.length) :
    v.Qao h a b (e.index i) = w.Qao h a b i := by
  simp only [Qao, e.index_val, e.monomial]
def resample (w : Qaa ι) (value : ι → ℕ) : Qaa ι where
  word := List.ofFn (fun i : Fin w.word.length =>
    ⟨(w.word[i.val]'i.isLt).forward, ∏ z ∈ w.labels i, value z,
      (w.word[i.val]'i.isLt).padding⟩)
  labels i := w.labels ⟨i.val, by simpa using i.isLt⟩
omit [DecidableEq ι] in
@[simp] lemma resample_length (w : Qaa ι) (value : ι → ℕ) :
    (w.resample value).word.length = w.word.length := by
  simp [resample]
omit [DecidableEq ι] in
lemma QbM (w : Qaa ι) (value : ι → ℕ) :
    (w.resample value).Realizes value := by
  intro i
  simp [resample, List.getElem_ofFn]
def resamplePattern (w : Qaa ι) (value : ι → ℕ) :
    PatternEquiv w (w.resample value) where
  index := finCongr (w.resample_length value).symm
  index_val _ := rfl
  monomial h i := by
    simp only [monomial, resample, List.getElem_ofFn]
    rfl
end Qaa
variable {ι : Type*} [DecidableEq ι]
def QbD {main wi wj main' wi' wj' : Qaa ι}
    (hm : Qaa.PatternEquiv main main')
    (hi : Qaa.PatternEquiv wi wi')
    (hj : Qaa.PatternEquiv wj wj') :
    (Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) ≃
      (Fin main'.word.length ⊕ (Fin wi'.word.length ⊕ Fin wj'.word.length)) :=
  Equiv.sumCongr hm.index (Equiv.sumCongr hi.index hj.index)
lemma Qb4 {main wi wj main' wi' wj' : Qaa ι}
    (hm : Qaa.PatternEquiv main main')
    (hi : Qaa.PatternEquiv wi wi')
    (hj : Qaa.PatternEquiv wj wj') (h a b r s : ℕ)
    (i : Fin main.word.length ⊕ (Fin wi.word.length ⊕ Fin wj.word.length)) :
    QaG main' wi' wj' h a b r s (QbD hm hi hj i) =
      QaG main wi wj h a b r s i := by
  rcases i with i | i | i
  · exact hm.interval h a b i
  · exact hi.interval h 0 r i
  · change PrimeMonomial.mk (-(wj'.Qao h 0 s (hj.index i)).coefficient)
        (wj'.Qao h 0 s (hj.index i)).labels = _
    rw [hj.interval h 0 s i]
    rfl
namespace Qai
variable {n N : ℕ}
theorem relationPattern (d : Qai n N ι)
    {main main' : Qaa ι} {word word' : Fin n → Qaa ι}
    (hm : Qaa.PatternEquiv main main')
    (hw : ∀ i, Qaa.PatternEquiv (word i) (word' i)) (h : ℕ) (i : d.chosen) :
    (∃ e : (d.relation main word h i).Term ≃ (d.relation main' word' h i).Term,
      ∀ t, (d.relation main' word' h i).monomial (e t) = (d.relation main word h i).monomial t) := by
  rcases d with ⟨mode, chosen, slot⟩
  fin_cases mode
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨(hw i).index, fun t => (hw i).interval _ _ _ t⟩
  · exact ⟨QbD hm (hw i) (hw (slot i).2.2.1),
      Qb4 hm (hw i) (hw (slot i).2.2.1) _ _ _ _ _⟩
  · exact ⟨QbD hm (hw (slot i).2.2.1) (hw i),
      Qb4 hm (hw (slot i).2.2.1) (hw i) _ _ _ _ _⟩
lemma holds_pattern (d : Qai n N ι)
    {main main' : Qaa ι} {word word' : Fin n → Qaa ι}
    (hm : Qaa.PatternEquiv main main')
    (hw : ∀ i, Qaa.PatternEquiv (word i) (word' i)) (h : ℕ) (x : ι → ℤ) :
    d.Holds main' word' h x ↔ d.Holds main word h x := by
  unfold Holds
  apply forall_congr'
  intro i
  obtain ⟨e, he⟩ := d.relationPattern hm hw h i
  exact Qfh e _ _ he _ _ _
lemma Qgo (d : Qai n N ι)
    {main main' : Qaa ι} {word word' : Fin n → Qaa ι}
    (hm : Qaa.PatternEquiv main main')
    (hw : ∀ i, Qaa.PatternEquiv (word i) (word' i)) (h : ℕ) :
    d.Triangular main' word' h ↔ d.Triangular main word h := by
  have hs (i : d.chosen) : Qap (d.relation main' word' h i).monomial =
      Qap (d.relation main word h i).monomial := by
    obtain ⟨e, he⟩ := d.relationPattern hm hw h i
    exact Qfl e _ _ he
  simp only [Triangular, hs]
end Qai
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure PrimeSlotData (R N : ℕ) where
  forward : Fin R → Bool
  row : Fin N → Fin R
  isPadding : Fin N → Bool
  prime : Fin N → ℕ
namespace PrimeSlotData
variable {R N : ℕ}
def slots (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => a.row j = i ∧ a.isPadding j = b)
def factor (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : ℕ :=
  ∏ j ∈ a.slots i b, a.prime j
def word (a : PrimeSlotData R N) : List SignedStep :=
  List.ofFn (fun i => ⟨a.forward i, a.factor i false, a.factor i true⟩)
noncomputable def code (a : PrimeSlotData R N) : CrudeWordCode R N R :=
  (a.forward, Qba a.prime ∅, a.row, a.isPadding)
lemma QbZ (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  QdF a.prime ∅ i j
lemma Qbr (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  Qbs a.prime ∅ i
end PrimeSlotData
namespace CrudeWordCode
variable {R N : ℕ}
def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1
def classAt (c : CrudeWordCode R N R) (i : Fin N) : c.usedClasses :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
def primeData (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : PrimeSlotData R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)
def numericalWord (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : List SignedStep :=
  (c.primeData value).word
lemma Qfb (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact Qbs prime ∅ i
lemma QeS (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (Qfb a)
lemma Qbc (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) :
    (c.numericalWord value).length = R := by
  simp [numericalWord, PrimeSlotData.word]
lemma Qcl (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) (i : Fin R) :
    (c.numericalWord value)[i.val]'(by rw [Qbc]; exact i.isLt) =
      ⟨c.1 i,
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = false), value (c.classAt j),
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = true), value (c.classAt j)⟩ := by
  simp [numericalWord, PrimeSlotData.word, PrimeSlotData.factor, PrimeSlotData.slots, primeData]
  constructor <;> congr 1
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
def recordedSlots (c : CrudeWordCode R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)
def KindConsistent (c : CrudeWordCode R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j
def RowInjective (c : CrudeWordCode R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.recordedSlots i b)
def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)
def tupleLabels (c : CrudeWordCode R N R) (i : Fin R) : Finset c.tupleClasses :=
  ((c.recordedSlots i false).image c.classAt).subtype (fun z => z ∈ c.tupleClasses)
lemma Qdw (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = false) : c.classAt j ∈ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  exact (hc j).trans hj
lemma Qdx (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = true) : c.classAt j ∉ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  rw [hc j, hj]
  decide
lemma tuple_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (i : Fin R) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i false,
      joinCoordinates c.tupleClasses a b (c.classAt j)) =
        ∏ z ∈ c.tupleLabels i, a z := by
  let f (j : Fin N) (hj : j ∈ c.recordedSlots i false) : c.tupleClasses :=
    ⟨c.classAt j, c.Qdw hc j (mem_filter.mp hj).2.2⟩
  apply prod_bij f
  · intro j hj
    exact mem_subtype.mpr (mem_image.mpr ⟨j, hj, rfl⟩)
  · intro j hj k hk he
    exact hi i false hj hk (congrArg (fun z : c.tupleClasses => z.val.val) he)
  · intro z hz
    obtain ⟨j, hj, he⟩ := mem_image.mp (mem_subtype.mp hz)
    exact ⟨j, hj, Subtype.ext he⟩
  · intro j hj
    exact Qa0 c.tupleClasses a b (f j hj)
lemma padding_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (i : Fin R) (a a' : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a b (c.classAt j)) =
      ∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a' b (c.classAt j) := by
  apply prod_congr rfl
  intro j hj
  have hn := c.Qdx hc j (mem_filter.mp hj).2.2
  simp only [joinCoordinates, hn, dite_false]
def labeledWord (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) : Qaa c.tupleClasses where
  word := c.numericalWord (joinCoordinates c.tupleClasses (fun _ => 1) b)
  labels i := c.tupleLabels ⟨i.val, by
    exact lt_of_lt_of_eq i.isLt (Qbc c _)⟩
lemma QbI (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (c.labeledWord b).word.length = R := c.Qbc _
theorem Qch (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    ((c.labeledWord b).resample a).word =
      c.numericalWord (joinCoordinates c.tupleClasses a b) := by
  apply List.ext_getElem
  · rw [Qaa.resample_length, QbI, Qbc]
  · intro i hi₁ hi₂
    have hiR : i < R := by simpa only [Qbc] using hi₂
    let j : Fin R := ⟨i, hiR⟩
    have hp := c.padding_product hc j (fun _ => 1) a b
    have ht := c.tuple_product hc hi j a b
    have hf := c.Qcl (joinCoordinates c.tupleClasses (fun _ => 1) b) j
    simp only [Qaa.resample, List.getElem_ofFn, labeledWord]
    rw [c.Qcl _ j]
    congr 1
    · exact congrArg SignedStep.forward hf
    · exact Prod.ext ht.symm ((congrArg SignedStep.padding hf).trans hp)
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qgn {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = Qab P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, Qab] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm
lemma QfC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → ℕ) (b : {i // i ∉ S} → ℕ) :
    (∏ i, ((joinCoordinates S a b i : ℕ) : ℝ)⁻¹) =
      (∏ i : S, (a i : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (b i : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [Qa0, QbG]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qav (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qav J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qav J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def familyTuple (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qel (value : (i : α) → P i → ℕ)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qf8 {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma QdJ {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qav J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact Qel (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (Qf8 (fun j => w j i) hdisjoint)
theorem Qfs {J : ℕ} {P : Fin J → Finset ℕ}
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
open Finset
open scoped Classical
variable {R : ℕ}
abbrev ActualPrimeSlot (w : Fin R → SignedStep) :=
  Σ i : Fin R, (w i).tuple.primeFactors ⊕ (w i).padding.primeFactors
def actualSlotPrime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : ℕ :=
  match s.2 with
  | .inl p => p.val
  | .inr p => p.val
def actualSlotKind (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : Bool :=
  match s.2 with
  | .inl _ => false
  | .inr _ => true
theorem QcU (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp
noncomputable def QaP (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)
noncomputable def Qar (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((QaP w).symm j).1
  isPadding j := actualSlotKind w ((QaP w).symm j)
  prime j := actualSlotPrime w ((QaP w).symm j)
lemma QcZ (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (∏ s : ActualPrimeSlot w,
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1) =
        if b then (w i).padding else (w i).tuple := by
  rw [Fintype.prod_sigma]
  rw [prod_eq_single i]
  · rw [Fintype.prod_sum_type]
    cases b
    · have hp := (Finset.prod_coe_sort (s := (w i).tuple.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree ht)
      simpa [actualSlotKind, actualSlotPrime] using hp
    · have hp := (Finset.prod_coe_sort (s := (w i).padding.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree hq)
      simpa [actualSlotKind, actualSlotPrime] using hp
  · intro j _ hji
    simp only [hji, false_and, ite_false, prod_const_one]
  · simp
lemma QbW (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (Qar w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (QaP w).symm.prod_comp
    (fun s : ActualPrimeSlot w =>
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1)
  calc
    _ = ∏ s : ActualPrimeSlot w,
        if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1 := by
      unfold PrimeSlotData.factor PrimeSlotData.slots
      rw [prod_filter]
      refine Eq.trans ?_ he
      apply prod_congr rfl
      intro j _
      dsimp only [Qar]
      congr 1
    _ = _ := QcZ w i b ht hq
theorem QcT (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    (Qar w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [QbW w i false (ht i) (hq i),
    QbW w i true (ht i) (hq i)]
  cases he : w i
  simp [Qar, he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace PrimeSlotData
variable {R N : ℕ}
lemma Qb0 (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.QbZ i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.Qbr i).symm.trans (he.trans
    (a.Qbr j))
lemma QdA (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.Qbr i⟩
lemma Qdy (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.Qbr j)
lemma Qdz (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.QbZ i j).mp he)
end PrimeSlotData
variable {R : ℕ}
lemma QcY (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp
lemma Qc0 (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (s t : ActualPrimeSlot w) (hp : actualSlotPrime w s = actualSlotPrime w t) :
    actualSlotKind w s = actualSlotKind w t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩
  · rfl
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd i j)) p.property
      (by simpa only [hp] using q.property))
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd j i)) q.property
      (by simpa only [← hp] using p.property))
  · rfl
theorem QcQ (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (Qar w).code.KindConsistent := by
  apply PrimeSlotData.Qdy
  intro i j hp
  exact Qc0 w hd _ _ hp
theorem QcR (w : Fin R → SignedStep) :
    (Qar w).code.RowInjective := by
  apply PrimeSlotData.Qdz
  intro i j hr hk hp
  apply (QaP w).symm.injective
  exact QcY w _ _ hr hk hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {R : ℕ}
lemma QcX (w : Fin R → SignedStep) (P : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs
lemma QcW (w : Fin R → SignedStep) (Q : Finset ℕ)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property
lemma QcS (w : Fin R → SignedStep) :
    univ.image (Qar w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(QaP w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨QaP w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((QaP w).symm (QaP w s)) = _
    rw [Equiv.symm_apply_apply]
lemma QcV (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    Qae (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [Qae, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact mem_image.mpr ⟨⟨i, Sum.inr ⟨p, hp⟩⟩, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨⟨i, Sum.inl ⟨p, hp⟩⟩, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨⟨i, p | p⟩, _, rfl⟩ := mem_image.mp hp
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inr p.property
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl p.property
theorem Qc2 (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (Qar w).code.usedClasses,
      ((Qar w).prime z.val : ℝ)⁻¹) =
      ∏ p ∈ Qae (List.ofFn w), (p : ℝ)⁻¹ := by
  rw [QcV w ht hq, ← QcS]
  rw [← PrimeSlotData.QdA, prod_image]
  exact fun z _ t _ h => (Qar w).Qb0 h
theorem Qc1 (w : Fin R → SignedStep) (P Q : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (Qar w).code.tupleClasses → P,
      ∃ b : {z : (Qar w).code.usedClasses //
        z ∉ (Qar w).code.tupleClasses} → Q,
      joinCoordinates (Qar w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (Qar w).prime z.val := by
  let c := (Qar w).code
  have htuple (z : c.tupleClasses) : (Qar w).prime z.val.val ∈ P := by
    apply QcX w P hP
      ((QaP w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (Qar w).prime z.val.val ∈ Q := by
    apply QcW w Q hQ
      ((QaP w).symm z.val.val)
    have hn : ¬c.2.2.2 z.val.val = false := by
      intro hz
      exact z.property (mem_filter.mpr ⟨mem_univ _, hz⟩)
    change c.2.2.2 z.val.val = true
    cases he : c.2.2.2 z.val.val <;> simp_all
  refine ⟨(fun z => ⟨_, htuple z⟩), (fun z => ⟨_, hpadding z⟩), ?_⟩
  funext z
  dsimp only [joinCoordinates]
  split_ifs <;> rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qaf (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qaf
variable {R T : ℕ} {P Q : Finset ℕ}
def decode (e : Qaf R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))
noncomputable def weight (e : Qaf R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
lemma weight_nonneg (e : Qaf R T P Q) : 0 ≤ e.weight := by
  unfold weight
  exact prod_nonneg (fun _ _ => by positivity)
theorem covers (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    ∃ e : Qaf R T P Q, e.decode = List.ofFn w ∧
      e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
      Function.Injective (fun z => (e.2.2.1 z).val) ∧
      e.weight = ∏ p ∈ Qae (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := Qc1 w P Q hP hQ
  let c := (Qar w).code
  let e : Qaf R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, QcQ w hd,
    QcR w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.QeS]
    exact QcT w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (Qar w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [Qa0] using hz
    intro u v huv
    apply Subtype.ext
    apply (Qar w).Qb0
    change (Qar w).prime u.val.val = (Qar w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, ((joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
    rw [hab]
    exact Qc2 w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)
end Qaf
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qd5 (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (3 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 8 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hscaled : C * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (3 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (C + 1) * (((1 / 8 : ℝ) / (C + 1)) * L ^ (3 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [(show C + 1 ≠ 0 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hscaled hLp.le
  have hp : L ^ (203 / 200 : ℝ) = L ^ (3 / 200 : ℝ) * L := by
    calc
      _ = L ^ ((3 / 200 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]
  rw [hp]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
lemma Qgq (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} =
        Fintype.card c.usedClasses := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (fun z => z ∈ c.tupleClasses))
lemma QbY (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ N := by
  rw [c.Qgq]
  simpa only [Fintype.card_fin] using
    (Fintype.card_subtype_le (fun z : Fin N => z ∈ c.usedClasses))
lemma class_mass_le (c : CrudeWordCode R N R) {VP VQ A : ℝ}
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) (hPA : VP ≤ A) (hQA : VQ ≤ A)
    (hA : 1 ≤ A) :
    VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ A ^ N := by
  calc
    _ ≤ A ^ Fintype.card c.tupleClasses *
        A ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} :=
      mul_le_mul (pow_le_pow_left₀ hP hPA _) (pow_le_pow_left₀ hQ hQA _)
        (pow_nonneg hQ _) (pow_nonneg (zero_le_one.trans hA) _)
    _ = A ^ (Fintype.card c.tupleClasses +
        Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := (pow_add _ _ _).symm
    _ ≤ A ^ N := pow_le_pow_right₀ hA c.QbY
end CrudeWordCode
lemma Qgd (s : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log L) : Real.log L ≤ s * (Real.log L) ^ 2 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sq_nonneg (Real.log L))]
lemma Qge (s k : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    L ^ k ≤ Real.exp ((k : ℝ) * s * (Real.log L) ^ 2) := by
  calc
    _ = Real.exp ((k : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (Qgd s L hs hlog)
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
lemma Qgc (R N s : ℕ) (L C : ℝ)
    (hlog : 1 ≤ Real.log L) (hR : R ≤ s)
    (hslots : (N : ℝ) ≤ C * s * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeWordCode R N R) : ℝ) ≤
      Real.exp ((1 + 5 * C) * s * (Real.log L) ^ 2) := by
  have hlog2 : Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have hr : (R : ℝ) ≤ s := by exact_mod_cast hR
    linarith
  have hlogR : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hRpoly
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h1 : (R : ℝ) * Real.log 2 ≤ s * Real.log L :=
    mul_le_mul (by exact_mod_cast hR) hlog2
      (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h4 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h5 := mul_le_mul_of_nonneg_right hslots (show 0 ≤ Real.log L by linarith)
  have h6 : (s : ℝ) * Real.log L ≤ s * (Real.log L) ^ 2 := by
    have hh : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  apply (Qdd R N R).trans
  apply Real.exp_le_exp.mpr
  nlinarith
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qaw (h J M : ℕ) where
  P : Finset ℕ
  Q : Finset ℕ
  pairs : Finset (ℕ × ℕ)
  primeP : ∀ p ∈ P, p.Prime
  primeQ : ∀ p ∈ Q, p.Prime
  disjoint : Disjoint P Q
  excluded : ∀ p ∈ P, ¬p ∣ h
  tuple_squarefree : ∀ dq ∈ pairs, Squarefree dq.1
  padding_squarefree : ∀ dq ∈ pairs, Squarefree dq.2
  tuple_card : ∀ dq ∈ pairs, dq.1.primeFactors.card = J
  padding_card : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M
  tuple_pool : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P
  padding_pool : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q
namespace Qaw
variable {h J M : ℕ} (F : Qaw h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
lemma QgD (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)
lemma support_subset (s : ℕ) (c : QaQ F.pairs h s) :
    Qae (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hdq := c.property.1.2.2.1 a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hpa
  rcases hpa with hpa | hpa
  · exact mem_union_right _ (F.padding_pool _ hdq hpa)
  · exact mem_union_left _ (F.tuple_pool _ hdq hpa)
noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => Qaj B p.val (F.prime p).pos (hB _ p.property))
end Qaw
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qej {W : Type*} [Fintype W]
    (attachment : W → ℕ) (n : ℕ) (hcard : Fintype.card W = n) :
    ∃ e : Fin n ≃ W, Monotone (fun i => attachment (e i)) := by
  classical
  let e₀ : Fin n ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin n → ℕ := fun i => attachment (e₀ i)
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩
theorem Qe2 {ι W A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (prime : ι → ℕ) (hinj : Function.Injective prime)
    (word : W → List SignedStep) (attachment : W → ℕ)
    (I : W → (ι → A) → Bool) (a x : ι → A)
    (hdepends : ∀ w, DependsOn (Qa4 prime (word w)) (I w))
    (hnonzero : mixedDifference a (QaA I) x ≠ 0)
    (s J T : ℕ) (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card ≤ J)
    (hT : T * (s * J) < Fintype.card ι) :
    ∃ index : Fin T → W, Function.Injective index ∧
      Monotone (fun i => attachment (index i)) ∧ ∃ H : Finset ι,
      (∀ i, I (index i) (Qah H a x) = true) ∧
      ∃ mark : Fin T → ι, Function.Injective mark ∧
        ∀ i, (∃ r, TuplePrimeAt (word (index i)) (prime (mark i)) r) ∧
          ∀ j, j ≠ i → ¬∃ r, TuplePrimeAt (word (index j)) (prime (mark i)) r := by
  classical
  obtain ⟨R, hR, H, hI, mark, hmark, hprivate⟩ := QeX
    prime hinj word I a x hdepends hnonzero s J T hlen hsq hcard hT
  obtain ⟨e, he⟩ := Qej (fun i : R => attachment i.val) T
    (by simpa only [Fintype.card_coe] using hR)
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, he, H,
    fun i => hI (e i) (e i).property, fun i => mark (e i), hmark.comp e.injective, ?_⟩
  intro i
  refine ⟨(hprivate (e i)).1, ?_⟩
  intro j hji
  apply (hprivate (e i)).2 (e j) (e j).property
  exact fun hij => hji (e.injective (Subtype.ext hij))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaE {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qad h (w.take k.val) : ℤ) : ZMod (p i))
lemma QdW (w : List SignedStep) (p : ℕ) (hp : p.Prime)
    (hsq : ∀ t ∈ w, Squarefree t.tuple) (hpad : ∀ t ∈ w, ¬p ∣ t.padding)
    (k : Fin w.length) (hk : p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
    p ∈ Qag w := by
  have ht : w.get k ∈ w := List.get_mem w k
  have hd := (Nat.mem_primeFactors.mp hk).2.1
  have hdt : p ∣ (w.get k).tuple := (hp.dvd_mul.mp hd).resolve_left (hpad _ ht)
  exact (QaI p w).mpr
    ⟨w.get k, ht, Nat.mem_primeFactors.mpr ⟨hp, hdt, (hsq _ ht).ne_zero⟩⟩
lemma Qc5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι → ℕ) (h B : ℕ) (w : List SignedStep) (attachment : ℤ)
    (hsq : ∀ t ∈ w, Squarefree t.tuple)
    (hprime : ∀ i ∈ S, (p i).Prime) (hpad : ∀ i ∈ S, ∀ t ∈ w, ¬p i ∣ t.padding)
    (outside : {i // i ∉ S} → Fin B) :
    DependsOn (Qa4 (fun i : S => p i) w)
      (fun z : S → Fin B => decide (QaE p h w attachment B
        (joinCoordinates S z outside))) := by
  intro z z' hzz
  apply decide_eq_decide.mpr
  have he (k : Fin w.length) (i : ι)
      (hi : p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors) :
      joinCoordinates S z outside i = joinCoordinates S z' outside i := by
    by_cases his : i ∈ S
    · have hpw := QdW w (p i) (hprime i his) hsq (hpad i his) k hi
      have hz := hzz ⟨i, his⟩ (mem_filter.mpr ⟨mem_univ _, hpw⟩)
      simpa only [joinCoordinates, his, dite_true] using hz
    · simp only [joinCoordinates, his, dite_false]
  constructor
  · intro hz k i hi
    rw [← he k i hi]
    exact hz k i hi
  · intro hz k i hi
    rw [he k i hi]
    exact hz k i hi
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem Qc6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : ι → Fin B) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ)
    (hsq : ∀ j t, t ∈ word j → Squarefree (t.padding * t.tuple))
    (hcover : ∀ j q, q ∈ Qae (word j) → ∃ i, p i = q)
    (htest : ∀ j, QaE p h (word j) (attachment j) B x) :
    ∃ origin : ℤ, ∀ j, PositiveWord h (origin + attachment j) (word j) := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i))
  obtain ⟨origin, horigin⟩ := Qeh p hcop r
  refine ⟨origin, ?_⟩
  intro j
  let rj (i : ι) : ZMod (p i) := r i + (attachment j : ZMod (p i))
  have hj : ∀ i, ((origin + attachment j : ℤ) : ZMod (p i)) = rj i := by
    intro i
    simp only [Int.cast_add, horigin, rj]
  apply (QfO p h (word j) rj (origin + attachment j)
    hj (hsq j) (hcover j)).mp
  intro k i hi
  have ht := htest j k i hi
  change r i = -((attachment j + Qad h ((word j).take k.val) : ℤ) : ZMod (p i)) at ht
  rw [Int.cast_add] at ht
  change r i + (attachment j : ZMod (p i)) = _
  rw [ht]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
theorem QcP (w : Qaa ι) (h : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (hy : ActivePrime h w.word (value y)) :
    ∃ c a b r, c ≠ y ∧ a ≤ b ∧ b ≤ w.word.length ∧
      TuplePrimeAt w.word (value c) r ∧
      Qay (w.Qao h a b) y c (fun j => (value j : ℤ)) := by
  obtain ⟨p, a, b, hpy, hab, hb, ⟨r, hpr⟩, hdiv, hnonzero⟩ := hy.distinct_controller
  obtain ⟨c, _, hc⟩ := w.Qbx value hprime hw p ⟨r, hpr.index_lt⟩ hpr
  refine ⟨c, a, b, r, ?_, hab, hb, ?_, ?_, ?_⟩
  · intro heq
    exact hpy (by simpa only [heq] using hc.symm)
  · simpa only [hc] using hpr
  · rw [w.Qbv h a b value hw hb]
    change (value c : ℤ) ∣ _
    simpa only [hc] using hdiv
  · apply Qco
    rw [w.Qbu h a b value hinj hprime hw hb y]
    change ¬(value c : ℤ) ∣ _
    simpa only [hc] using hnonzero
end Qaa
theorem Qcx {κ ι : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq ι] (word : κ → Qaa ι) (h : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (active : κ → ℕ) (hactive : ∀ i, ActivePrime h (word i).word (active i))
    (hfresh : ∀ i j, i < j → active j ∉ Qag (word i).word) :
    ∃ selected control : κ → ι, ∃ left right : κ → ℕ,
      Function.Injective selected ∧
      (∀ i, value (selected i) = active i) ∧
      (∀ i, control i ≠ selected i ∧ left i ≤ right i ∧ right i ≤ (word i).word.length ∧
        Qay ((word i).Qao h (left i) (right i))
          (selected i) (control i) (fun j => (value j : ℤ))) ∧
      ∀ i j, i < j →
        selected j ∉ Qap ((word i).Qao h (left i) (right i)) ∧
          control i ≠ selected j := by
  classical
  have hsel (i : κ) : ∃ y : ι, value y = active i := by
    have hm := (hactive i).QaI (hsq i)
    obtain ⟨r, hr⟩ := (QaB _ _ (hsq i)).mp hm
    obtain ⟨y, _, hy⟩ := (word i).Qbx value hprime (hw i) (active i)
      ⟨r, hr.index_lt⟩ hr
    exact ⟨y, hy⟩
  choose selected hselected using hsel
  have hrel (i : κ) := (word i).QcP h value hinj hprime (hw i)
    (selected i) (by simpa only [hselected i] using hactive i)
  choose control left right occurrence hc hl hr hocc hevent using hrel
  refine ⟨selected, control, left, right, ?_, hselected,
    (fun i => ⟨hc i, hl i, hr i, hevent i⟩), ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · apply hfresh i j hij'
      rw [← hselected j, ← hij, hselected i]
      exact (hactive i).QaI (hsq i)
    · apply hfresh j i hji'
      rw [← hselected i, hij, hselected j]
      exact (hactive j).QaI (hsq j)
  · intro i j hij
    have hnot : ∀ r, ¬TuplePrimeAt (word i).word (value (selected j)) r := by
      intro r hpr
      apply hfresh i j hij
      rw [← hselected j]
      exact (QaB _ _ (hsq i)).mpr ⟨r, hpr⟩
    refine ⟨(word i).Qbw h (left i) (right i) value hinj hprime
      (hw i) (selected j) (fun r _ _ => hnot r), ?_⟩
    intro heq
    exact hnot (occurrence i) (by simpa only [← heq] using hocc i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QfZ {n h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ Qag (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + Qad h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, partner i < i.val)
    (ri rj prime : R → ℕ) (hpos : ∀ i : R, attachment i ≤ position i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : ℤ) ∣
      Qak h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        Qay
          (QaG main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i))
          (mark i) (control i) (fun z => (value z : ℤ))) ∧
      ∀ i j : R, i.val < j.val →
        mark j ∉ Qap
          (QaG main (word i) (word (partner i)) h
            (attachment (partner i)) (attachment i) (ri i) (rj i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).Qbx value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply Qcy (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_gt (hpartner i))
    · exact (QaB _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (QaB _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply Qb2 main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (hbound i) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive i) (hpositive (partner i))
        (by simpa only [hcontrol i] using hocc i)
        (by simpa only [hcontrol i] using hocc' i)
      rw [QdZ main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hij
    have he := QdY (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hij (hpos j)
    constructor
    · apply Qb3 main (word i) (word (partner i)) h
        (attachment (partner i)) (attachment i) (ri i) (rj i) value hinj hprime hm
        (hw i) (hw (partner i)) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.1 ((QaB _ _ (hsq i)).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.2.1 ((QaB _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)
theorem Qf2 {n h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ Qag (word j).word)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + Qad h
      (main.word.take (attachment i))) (word i).word)
    (R : Finset (Fin n)) (partner : R → Fin n) (hpartner : ∀ i, i.val < partner i)
    (ri rj prime : R → ℕ) (hpos : ∀ i : R, position i < attachment i)
    (hocc : ∀ i : R, TuplePrimeAt (word i).word (prime i) (ri i))
    (hocc' : ∀ i : R, TuplePrimeAt (word (partner i)).word (prime i) (rj i))
    (hnonzero : ∀ i : R, ¬(prime i : ℤ) ∣
      Qak h (word i).word (value (mark i)) 0 (ri i)) :
    ∃ control : R → ι,
      (∀ i : R, value (control i) = prime i ∧ control i ≠ mark i ∧
        Qay
          (QaG main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i))
          (mark i) (control i) (fun z => (value z : ℤ))) ∧
      ∀ i j : R, j.val < i.val →
        mark j ∉ Qap
          (QaG main (word (partner i)) (word i) h
            (attachment i) (attachment (partner i)) (rj i) (ri i)) ∧
          control i ≠ mark j := by
  classical
  have hc (i : R) : ∃ c : ι, value c = prime i := by
    obtain ⟨c, _, hc⟩ := (word i).Qbx value hprime (hw i) (prime i)
      ⟨ri i, (hocc i).index_lt⟩ (hocc i)
    exact ⟨c, hc⟩
  choose control hcontrol using hc
  have hshared (i : R) : ∀ k, prime i ≠ value (mark k) := by
    apply Qcy (fun i => (word i).word) (fun i => value (mark i)) hprivate
      (ne_of_lt (hpartner i))
    · exact (QaB _ _ (hsq i)).mpr ⟨ri i, hocc i⟩
    · exact (QaB _ _ (hsq (partner i))).mpr ⟨rj i, hocc' i⟩
  refine ⟨control, ?_, ?_⟩
  · intro i
    refine ⟨hcontrol i, ?_, ?_⟩
    · intro heq
      exact hshared i i (by simpa only [heq] using (hcontrol i).symm)
    · apply Qb2 main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (hbound (partner i)) (horder (hpartner i).le) x
        (mark i) (control i) (hpositive (partner i)) (hpositive i)
        (by simpa only [hcontrol i] using hocc' i)
        (by simpa only [hcontrol i] using hocc i)
      rw [QeA main.word (fun i => (word i).word)
        (fun i => value (mark i)) attachment position hsq hprivate hmain
        (hpartner i) (hpos i) (ri i) (rj i)]
      rw [dvd_neg]
      simpa only [hcontrol i] using hnonzero i
  · intro i j hji
    have he := Qez (fun i => (word i).word)
      (fun i => value (mark i)) attachment position horder hprivate (hpartner i) hji (hpos j)
    constructor
    · apply Qb3 main (word (partner i)) (word i) h
        (attachment i) (attachment (partner i)) (rj i) (ri i) value hinj hprime hm
        (hw (partner i)) (hw i) (mark j)
      · intro r har hri hpr
        exact he.2.2 r (mem_Ico.mpr ⟨har, hri⟩) (hmain j r hpr)
      · intro r hpr
        exact he.2.1 ((QaB _ _ (hsq (partner i))).mpr ⟨r, hpr⟩)
      · intro r hpr
        exact he.1 ((QaB _ _ (hsq i)).mpr ⟨r, hpr⟩)
    · intro heq
      exact hshared i j (by simpa only [heq] using (hcontrol i).symm)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qcd {n N h : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (R : Finset (Fin n)) (reverse : Bool)
    (selected control : R → ι) (left right : R → ℕ)
    (hleft : ∀ i, left i ≤ N) (hright : ∀ i, right i ≤ N)
    (hcontrol : ∀ i, control i ≠ selected i)
    (htriangular : ∀ i j : R, (if reverse then j.val < i.val else i.val < j.val) →
      selected j ∉ Qap ((word i).Qao h (left i) (right i)) ∧
        control i ≠ selected j)
    (value : ι → ℕ)
    (hholds : ∀ i : R, Qay ((word i).Qao h (left i) (right i))
      (selected i) (control i) (fun z => (value z : ℤ))) :
    ∃ d : Qai n N ι, d.chosen = R ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  let d : Qai n N ι := {
    mode := if reverse then 1 else 0
    chosen := R
    slot := fun i => (selected i, control i, i.val,
      ⟨left i, Nat.lt_succ_of_le (hleft i)⟩, ⟨right i, Nat.lt_succ_of_le (hright i)⟩, 0, 0) }
  refine ⟨d, rfl, ?_, ?_⟩
  · cases reverse <;> exact ⟨hcontrol, htriangular⟩
  · cases reverse <;> exact hholds
theorem QgO {n K h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hm : main.Realizes value) (hw : ∀ i, (word i).Realizes value)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n)
    (hminimal : ∀ i, MinimalWord (QaC h s supply) (word i).word)
    (hsq : ∀ i t, t ∈ (word i).word → Squarefree t.tuple)
    (hcard : ∀ i t, t ∈ (word i).word → t.tuple.primeFactors.card = J)
    (hsupport : ∀ i p j, TuplePrimeAt (word i).word p j →
      ¬p ∣ h ∧ ∀ t ∈ (word i).word, ¬p ∣ t.padding)
    (hmark : ∀ i, value (mark i) ∈ Qag (word i).word)
    (hprivate : ∀ i j, j ≠ i → value (mark i) ∉ Qag (word j).word)
    (horder : Monotone attachment) (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmain : ∀ i v, TuplePrimeAt main.word (value (mark i)) v → v = position i)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (x : ℤ) (hpositive : ∀ i, PositiveWord h (x + Qad h
      (main.word.take (attachment i))) (word i).word) :
    ∃ d : Qai n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  classical
  obtain ⟨R, hRK, hcase⟩ := Qf3 (fun i => (word i).word)
    (fun i => value (mark i)) attachment position hsize hminimal hsq hcard hsupport hmark hprivate
  rcases hcase with hbefore | hafter | hearlier | hlater
  · obtain ⟨active, _, hactive, hfresh⟩ := Qf1 (fun i => (word i).word)
      R hsq hbefore
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      Qcx (fun i : R => word i) h value hinj hprime
        (fun i => hw i) (fun i => hsq i) active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := Qcd main word R false selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · obtain ⟨active, _, hactive, hfresh⟩ := Qf0 (fun i => (word i).word)
      R hsq hafter
    obtain ⟨selected, control, left, right, _, _, hd, ht⟩ :=
      Qcx (fun i : OrderDual R => word (OrderDual.ofDual i).val) h value hinj hprime
        (fun i => hw (OrderDual.ofDual i).val) (fun i => hsq (OrderDual.ofDual i).val)
        active hactive (fun i j hij => hfresh i j hij)
    obtain ⟨d, hR, htri, hholds⟩ := Qcd main word R true selected control left right
      (fun i : R => (hd i).2.1.trans ((hd i).2.2.1.trans (hwordLength i)))
      (fun i : R => (hd i).2.2.1.trans (hwordLength i)) (fun i : R => (hd i).1)
      ht value (fun i : R => (hd i).2.2.2)
    exact ⟨d, by simpa only [hR] using hRK, htri, hholds⟩
  · have hdata (i : R) := (hearlier i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hearlier i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (QaB _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := QfZ main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : Qai n N ι := {
      mode := 2
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2
  · have hdata (i : R) := (hlater i i.property).2
    choose prime ri partner hpartner _ hocc hnonzero hshared using hdata
    have hpos (i : R) := (hlater i i.property).1
    have hex (i : R) : ∃ rj, TuplePrimeAt (word (partner i)).word (prime i) rj :=
      (QaB _ _ (hsq (partner i))).mp (hshared i)
    choose rj hocc' using hex
    obtain ⟨control, hc, ht⟩ := Qf2 main word value hinj hprime hm hw
      hsq mark attachment position horder hbound hprivate hmain x hpositive R partner hpartner
      ri rj prime hpos hocc hocc' hnonzero
    let d : Qai n N ι := {
      mode := 3
      chosen := R
      slot := fun i => (mark i, control i, partner i,
        ⟨attachment i, Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨attachment (partner i), Nat.lt_succ_of_le ((hbound _).trans hmainLength)⟩,
        ⟨ri i, Nat.lt_succ_of_le ((hocc i).index_lt.le.trans (hwordLength i))⟩,
        ⟨rj i, Nat.lt_succ_of_le ((hocc' i).index_lt.le.trans (hwordLength (partner i)))⟩) }
    refine ⟨d, hRK, ?_, ?_⟩
    · constructor
      · exact fun i => (hc i).2.1
      · intro i j hij
        apply ht i j
        with_unfolding_all exact hij
    · exact fun i => (hc i).2.2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
theorem Qgi (system : I → QaL ι) (K : ℕ)
    (hsize : ∀ i, K ≤ (system i).size)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log N) / H ≤ 1)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * ∑ x : ι → P,
      if (system i).Holds (Qaq Subtype.val x)
        then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      (∑ i, weight i) * Qab P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ K := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hd : 0 ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / H := by positivity
  rw [mul_assoc, sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply ((system i).QfD P hP hV H N hH hN hlo hhi).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hdelta (hsize i))
    (pow_nonneg (by linarith) _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
private lemma QeP {A I : Type*} [Fintype A] [Fintype I]
    (weight : A → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (E : A → Prop) (F : I → A → Prop) (hcover : ∀ x, E x → ∃ i, F i x) :
    (∑ x, if E x then weight x else 0) ≤
      ∑ i, ∑ x, if F i x then weight x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · obtain ⟨i, hi⟩ := hcover x hx
    simp only [hx, ite_true]
    have hs := single_le_sum (f := fun i => if F i x then weight x else 0)
      (fun j _ => by split_ifs; exact hw x; exact le_rfl) (mem_univ i)
    simpa only [hi, ite_true] using hs
  · simp only [hx, ite_false]
    exact sum_nonneg (fun i _ => by split_ifs; exact hw x; exact le_rfl)
theorem QgN {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n N K h : ℕ) (main : Qaa ι) (word : Fin n → Qaa ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ x : ι → P, if ∃ d : Qai n N ι,
      K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (Qaq Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card (Qai n N ι) : ℝ) * Qab P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let D := {d : Qai n N ι // K ≤ d.chosen.card ∧ d.Triangular main word h}
  let system (d : D) : QaL ι := d.val.toSystem main word h d.property.2
  have hcover (x : ι → P)
      (hx : ∃ d : Qai n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
        d.Holds main word h (Qaq Subtype.val x)) :
      ∃ d : D, (system d).Holds (Qaq Subtype.val x) := by
    obtain ⟨d, hd, ht, hh⟩ := hx
    exact ⟨⟨d, hd, ht⟩, hh⟩
  have hu := QeP (fun x : ι → P => ∏ z, ((x z).val : ℝ)⁻¹)
    (fun _ => by positivity) _
    (fun d : D => fun x : ι → P => (system d).Holds (Qaq Subtype.val x)) hcover
  have hs := Qgi system K
    (fun d => by simpa only [system, Qai.toSystem_size] using d.property.1)
    P hP hV H B hH hB hlo hhi hdelta (fun _ => 1) (fun _ => by positivity)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  refine le_trans ?_ (hs.trans ?_)
  · convert! hu using 1
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · have hc : Fintype.card D ≤ Fintype.card (Qai n N ι) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith) _))
      (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QbC {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ) (value : ι → ℕ) : Prop :=
  Function.Injective value ∧
  (∀ j, (value j).Prime) ∧
  (∀ i, MinimalWord (QaC h s supply) ((word i).resample value).word) ∧
  (∀ i t, t ∈ ((word i).resample value).word → Squarefree t.tuple) ∧
  (∀ i t, t ∈ ((word i).resample value).word → t.tuple.primeFactors.card = J) ∧
  (∀ i p j, TuplePrimeAt ((word i).resample value).word p j →
    ¬p ∣ h ∧ ∀ t ∈ ((word i).resample value).word, ¬p ∣ t.padding) ∧
  (∀ i, value (mark i) ∈ Qag ((word i).resample value).word) ∧
  (∀ i j, j ≠ i → value (mark i) ∉ Qag ((word j).resample value).word) ∧
  (∀ i v, TuplePrimeAt (main.resample value).word (value (mark i)) v → v = position i) ∧
  ∃ x : ℤ, ∀ i, PositiveWord h
    (x + Qad h ((main.resample value).word.take (attachment i)))
    ((word i).resample value).word
lemma QfN {n K h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (mark : Fin n → ι) (attachment position : Fin n → ℕ)
    (hsize : 8 * K ≤ n) (horder : Monotone attachment)
    (hbound : ∀ i, attachment i ≤ main.word.length)
    (hmainLength : main.word.length ≤ N) (hwordLength : ∀ i, (word i).word.length ≤ N)
    (value : ι → ℕ) (hevent : QbC main word h s J supply mark attachment position value) :
    ∃ d : Qai n N ι, K ≤ d.chosen.card ∧ d.Triangular main word h ∧
      d.Holds main word h (fun z => (value z : ℤ)) := by
  rcases hevent with ⟨hinj, hprime, hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, x, hpositive⟩
  obtain ⟨d, hd, ht, hh⟩ := QgO
    (main.resample value) (fun i => (word i).resample value) value hinj hprime
    (main.QbM value) (fun i => (word i).QbM value)
    mark attachment position hsize hminimal hsq hcard hsupport hmark hprivate horder
    (by simpa only [Qaa.resample_length] using hbound) hmain
    (by simpa only [Qaa.resample_length] using hmainLength)
    (by simpa only [Qaa.resample_length] using hwordLength) x hpositive
  exact ⟨d, hd,
    (d.Qgo (main.resamplePattern value) (fun i => (word i).resamplePattern value) h).mp ht,
    (d.holds_pattern (main.resamplePattern value) (fun i => (word i).resamplePattern value) h _).mp hh⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qa7 {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) (value : ι → ℕ) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.word.length) ∧
      QbC main word h s J supply mark attachment position value
theorem Qes {n K h s J N : ℕ}
    {supply : ℕ → ℕ → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (hsize : 8 * K ≤ n) (hmainLength : main.word.length ≤ N)
    (hwordLength : ∀ i, (word i).word.length ≤ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ a : ι → P, if Qa7 main word h s J supply
      (fun z => (a z).val) then ∏ z, ((a z).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card (Qai n N ι) : ℝ) * Qab P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  apply le_trans _ (QgN n N K h main word P hP hV
    H B hH hB hlo hhi hdelta)
  apply sum_le_sum
  intro a _
  by_cases he : Qa7 main word h s J supply (fun z => (a z).val)
  · obtain ⟨mark, attachment, position, horder, hbound, hevent⟩ := he
    have hd := QfN main word mark attachment position hsize horder
      hbound hmainLength hwordLength (fun z => (a z).val) hevent
    have hd' : ∃ d : Qai n N ι, K ≤ d.chosen.card ∧
        d.Triangular main word h ∧ d.Holds main word h (Qaq Subtype.val a) := hd
    simp only [if_pos (show Qa7 main word h s J supply
      (fun z => (a z).val) from ⟨mark, attachment, position, horder, hbound, hevent⟩),
      if_pos hd']
    exact le_rfl
  · simp only [he, ite_false]
    split_ifs <;> positivity
end TPC
end OAI
namespace OAI
namespace TPC
namespace Qaa
variable {ι : Type*} [DecidableEq ι]
def segment (w : Qaa ι) (a n : ℕ) : Qaa ι where
  word := (w.word.drop a).take n
  labels i := w.labels ⟨a + i.val, by
    have hi : i.val < min n (w.word.length - a) := by
      simpa only [List.length_take, List.length_drop] using i.isLt
    have := (lt_min_iff.mp hi).2
    omega⟩
omit [DecidableEq ι] in
@[simp] lemma segment_length (w : Qaa ι) (a n : ℕ) :
    (w.segment a n).word.length = min n (w.word.length - a) := by
  simp only [segment, List.length_take, List.length_drop]
omit [DecidableEq ι] in
lemma QbQ (w : Qaa ι) (a n : ℕ) (value : ι → ℕ) :
    ((w.segment a n).resample value).word = ((w.resample value).word.drop a).take n := by
  apply List.ext_getElem
  · simp only [resample_length, segment_length, List.length_take, List.length_drop]
  · intro i hi hj
    have hi' : i < ((w.word.drop a).take n).length := by
      simpa only [resample_length, segment] using hi
    have hj' : a + i < w.word.length := by
      have ht : i < min n (w.word.length - a) := by
        simpa only [List.length_take, List.length_drop] using hi'
      have := (lt_min_iff.mp ht).2
      omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [resample, List.getElem_ofFn]
    change (⟨(((w.word.drop a).take n)[i]'hi').forward,
      ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
      (((w.word.drop a).take n)[i]'hi').padding⟩ : SignedStep) =
      ⟨(w.word[a + i]'hj').forward, ∏ z ∈ w.labels ⟨a + i, hj'⟩, value z,
        (w.word[a + i]'hj').padding⟩
    simp only [List.getElem_take, List.getElem_drop]
end Qaa
end TPC
end OAI
namespace OAI
namespace TPC
def QaK {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, MinimalWord (QaC h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ Qag (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ Qag (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, PositiveWord h
      (x + Qad h (main.take (attachment i))) (word i)
lemma Qer {n : ℕ} {ι : Type*} [DecidableEq ι]
    (main : Qaa ι) (word : Fin n → Qaa ι)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) (value : ι → ℕ) :
    Qa7 main word h s J supply value ↔
      QaK (main.resample value).word
        (fun i => ((word i).resample value).word) value h s J supply := by
  simp only [Qa7, QaK, QbC,
    Qaa.resample_length]
lemma CrudeWordCode.QbQ {R N : ℕ} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective)
    (a : c.tupleClasses → ℕ) (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ)
    (start len : ℕ) :
    (((c.labeledWord b).segment start len).resample a).word =
      ((c.numericalWord (joinCoordinates c.tupleClasses a b)).drop start).take len := by
  rw [Qaa.QbQ, c.Qch hc hi]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgb {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J T : ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (QaC h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hsq : ∀ w t, t ∈ word w → Squarefree t.tuple)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ Qae (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hnonzero : Qam S a
      (QaA (fun w z => decide (QaE p h (word w)
        (Qad h (main.take (attachment w))) B z))) x ≠ 0)
    (hT : T * (s * J) < S.card) :
    ∃ index : Fin T → W, Function.Injective index ∧
      QaK main (fun i => word (index i)) p h s J supply ∧
      ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
        ∀ i, QaE p h (word (index i))
          (Qad h (main.take (attachment (index i)))) B y := by
  let I : W → (S → Fin B) → Bool := fun w z => decide
    (QaE p h (word w)
      (Qad h (main.take (attachment w))) B
      (joinCoordinates S z (fun i => x i)))
  have hdepends (w) : DependsOn (Qa4 (fun i : S => p i) (word w)) (I w) :=
    Qc5 S p h B (word w) _ (hsq w)
      (fun i _ => hprime i) (fun i hi => hpad i hi w) _
  have hn : mixedDifference (fun i : S => a i) (QaA I) (fun i : S => x i) ≠ 0 :=
    hnonzero
  obtain ⟨index, hindex, horder, H, hI, mark, _hmark, hprivate⟩ :=
    Qe2 (fun i : S => p i) (hinj.comp Subtype.val_injective)
      word attachment I (fun i : S => a i) (fun i : S => x i) hdepends hn s J T hlen hsq
      (fun w t ht => (hcard w t ht).le) (by simpa only [Fintype.card_coe] using hT)
  let hybrid := joinCoordinates S (Qah H (fun i : S => a i) (fun i : S => x i))
    (fun i => x i)
  have htests (i : Fin T) : QaE p h (word (index i))
      (Qad h (main.take (attachment (index i)))) B hybrid := by
    have hi := hI i
    exact of_decide_eq_true hi
  obtain ⟨origin, horigin⟩ := Qc6 T B h p hprime hinj hybrid
    (fun i => word (index i)) (fun i => Qad h (main.take (attachment (index i))))
    (fun i => hdivsq (index i)) (fun i => hcover (index i)) htests
  refine ⟨index, hindex, ?_, hybrid, ?_, htests⟩
  · refine ⟨(fun i => (mark i).val), (fun i => attachment (index i)),
      (fun i => position (mark i)), horder, (fun i => hatt (index i)), hinj, hprime,
      (fun i => hminimal (index i)), (fun i => hsq (index i)), (fun i => hcard (index i)),
      (fun i => hsupport (index i)), ?_, ?_, ?_, origin, horigin⟩
    · intro i
      exact (QaB _ _ (hsq (index i))).mpr (hprivate i).1
    · intro i j hji hmem
      exact (hprivate i).2 j hji ((QaB _ _ (hsq (index j))).mp hmem)
    · intro i v hv
      exact hmain (mark i) v hv
  · intro i hi
    simp only [hybrid, joinCoordinates, hi, dite_false]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgk {n K h s J N : ℕ}
    {supply : ℕ → ℕ → Prop} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P Q : Finset ℕ) (main : (κ → Q) → Qaa ι)
    (word : (κ → Q) → Fin n → Qaa ι)
    (hsize : 8 * K ≤ n) (hmain : ∀ b, (main b).word.length ≤ N)
    (hword : ∀ b i, (word b i).word.length ≤ N)
    (E : (ι → P) → (κ → Q) → Prop)
    (hE : ∀ a b, E a b → Qa7 (main b) (word b) h s J supply
      (fun z => (a z).val))
    (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ b : κ → Q, ∑ a : ι → P, if E a b then
      (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (Qai n N ι) : ℝ) *
        Qab P ^ Fintype.card ι * Qab Q ^ Fintype.card κ *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let C : ℝ := (Fintype.card (Qai n N ι) : ℝ) *
    Qab P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K
  have hb (b : κ → Q) : (∑ a : ι → P, if E a b then ∏ i, ((a i).val : ℝ)⁻¹ else 0) ≤ C := by
    apply le_trans _ (Qes (h := h) (s := s) (J := J)
      (supply := supply) (main b) (word b)
      hsize (hmain b) (hword b) P hP hV H B hH hB hlo hhi hdelta)
    apply sum_le_sum
    intro a _
    by_cases he : E a b
    · simp only [if_pos he, if_pos (hE a b he)]
      exact le_rfl
    · simp only [he, ite_false]
      split_ifs <;> positivity
  calc
    _ = ∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) *
        (∑ a : ι → P, if E a b then ∏ i, ((a i).val : ℝ)⁻¹ else 0) := by
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ ≤ ∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) * C :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b) (by positivity))
    _ = (∑ b : κ → Q, ∏ j, ((b j).val : ℝ)⁻¹) * C := (sum_mul _ _ _).symm
    _ = _ := by rw [Qgn]; dsimp [C]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem CrudeWordCode.witness_fiber_reciprocal_bound {R N n K M h s J : ℕ}
    {supply : ℕ → ℕ → Prop} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective) (hRM : R ≤ M)
    (mainLength : ℕ) (start len : Fin n → ℕ) (P Q : Finset ℕ)
    (E : (c.tupleClasses → P) → ({z : c.usedClasses // z ∉ c.tupleClasses} → Q) → Prop)
    (hE : ∀ a b, E a b →
      let w := c.numericalWord (joinCoordinates c.tupleClasses
        (fun i => (a i).val) (fun j => (b j).val))
      QaK (w.take mainLength)
        (fun i => (w.drop (start i)).take (len i)) (fun i => (a i).val) h s J supply)
    (hsize : 8 * K ≤ n) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
      ∑ a : c.tupleClasses → P, if E a b then
        (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card (Qai n M c.tupleClasses) : ℝ) *
        Qab P ^ Fintype.card c.tupleClasses *
        Qab Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  let main := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    (c.labeledWord (fun j => (b j).val)).segment 0 mainLength
  let word := fun b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q =>
    fun i => (c.labeledWord (fun j => (b j).val)).segment (start i) (len i)
  have hm (b) : (main b).word.length ≤ M := by
    dsimp [main]
    rw [Qaa.segment_length, c.QbI]
    omega
  have hw (b) (i) : (word b i).word.length ≤ M := by
    dsimp [word]
    rw [Qaa.segment_length, c.QbI]
    omega
  apply Qgk (h := h) (s := s) (J := J)
    (supply := supply) P Q main word hsize hm hw E ?_
    hP hV H B hH hB hlo hhi hdelta
  intro a b he
  rw [Qer]
  dsimp [main, word]
  simp only [c.QbQ hc hi, List.drop_zero]
  exact hE a b he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qaf.Witnesses {R T : ℕ} {P Q : Finset ℕ}
    (e : Qaf R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
    QaK (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply
theorem Qd2 (R T n K M mainLength h s J : ℕ)
    (start len : Fin n → ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (hRM : R ≤ M) (hsize : 8 * K ≤ n)
    (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qab P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B)
    (hdelta : (H : ℝ)⁻¹ + (1 + Real.log B) / H ≤ 1) :
    (∑ e : Qaf R T P Q,
      if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
      (∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        (Fintype.card (Qai n M c.tupleClasses) : ℝ) *
          Qab P ^ Fintype.card c.tupleClasses *
          Qab Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) ^ K := by
  have hP0 : 0 ≤ Qab P := by unfold Qab; positivity
  have hQ0 : 0 ≤ Qab Q := by unfold Qab; positivity
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro t _
  rw [Fintype.sum_sigma, sum_mul]
  apply sum_le_sum
  intro c _
  rw [Fintype.sum_prod_type]
  by_cases hc : c.KindConsistent
  · by_cases hi : c.RowInjective
    · rw [sum_comm]
      let E (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) : Prop :=
        (show Qaf R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply
      have hb := c.witness_fiber_reciprocal_bound hc hi hRM mainLength start len P Q E
        (fun a b he => he.2.2) hsize hP hV H B hH hB hlo hhi hdelta
      have heq : (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
          ∑ a : c.tupleClasses → P,
            if (show Qaf R T P Q from ⟨t, c, a, b⟩).Witnesses
                n mainLength start len h s J supply
              then Qaf.weight ⟨t, c, a, b⟩ else 0) =
          ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
            ∑ a : c.tupleClasses → P, if E a b then
              (∏ i, ((a i).val : ℝ)⁻¹) * ∏ j, ((b j).val : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        dsimp only [E, Qaf.weight]
        rw [QfC]
      rw [heq]
      exact hb
    · have he (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
          ¬(show Qaf R T P Q from ⟨t, c, a, b⟩).Witnesses
            n mainLength start len h s J supply := fun he => hi he.2.1
      simp only [he, ite_false, sum_const_zero]
      positivity
  · have he (a : c.tupleClasses → P)
        (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
        ¬(show Qaf R T P Q from ⟨t, c, a, b⟩).Witnesses
          n mainLength start len h s J supply := fun he => hc he.1
    simp only [he, ite_false, sum_const_zero]
    positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdP (R T b : ℕ)
    (L C U : ℝ) (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ b) :
    (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T ≤
      Real.exp ((3 + 5 * C + b * C) * R * (Real.log L) ^ 2) := by
  have hcode (n : Fin (T + 1)) :
      (Fintype.card (CrudeWordCode R n.val R) : ℝ) ≤
        Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
    have hn : n.val ≤ T := by omega
    have hnr : (n.val : ℝ) ≤ T := by exact_mod_cast hn
    exact Qgc R n.val R L C hlog le_rfl
      (hnr.trans hslots) (by linarith) hRpoly
  have hcount : (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) ≤
      Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ ((T : ℝ) + 1) * Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          (sum_le_sum (s := (univ : Finset (Fin (T + 1)))) (fun n _ => hcode n))
      _ ≤ Real.exp (2 * R * (Real.log L) ^ 2) *
          Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact hT.trans (by
          simpa using Qge R 2 L hR hL hlog)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmass : U ^ T ≤ Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ b) ^ T := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp ((T : ℝ) * b * Real.log L) := by
        rw [← pow_mul, ← Real.exp_log hL, ← Real.exp_nat_mul, Real.log_exp]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hslots
          (show 0 ≤ (b : ℝ) * Real.log L by positivity)
        nlinarith
  calc
    _ ≤ Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) *
        Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) :=
      mul_le_mul hcount hmass (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qdg (n N : ℕ) (ι : Type*) [Fintype ι]
    (hlabels : Fintype.card ι ≤ N + 1) (hn : n ≤ N + 1) :
    (Fintype.card (Qai n N ι) : ℝ) ≤
      Real.exp (Real.log 4 + (n : ℝ) * (Real.log 2 + 7 * Real.log (N + 1))) := by
  have hpoly : Fintype.card ι ^ 2 * n * (N + 1) ^ 4 ≤ (N + 1) ^ 7 := by
    calc
      _ ≤ (N + 1) ^ 2 * (N + 1) * (N + 1) ^ 4 := by gcongr
      _ = _ := by ring
  have h1 : 1 ≤ (N + 1) ^ 7 := one_le_pow₀ (by omega)
  have hcount := Qdh n N ι
  have hmajor : Fintype.card (Qai n N ι) ≤
      4 * (2 * (N + 1) ^ 7) ^ n := by
    apply hcount.trans
    gcongr
    omega
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have h7 : Real.exp (7 * Real.log ((N : ℝ) + 1)) = ((N : ℝ) + 1) ^ (7 : ℕ) := by
    simpa only [Nat.cast_ofNat, Real.exp_log hpos] using
      (Real.exp_nat_mul (Real.log ((N : ℝ) + 1)) 7)
  calc
    _ ≤ (4 : ℝ) * (2 * ((N : ℝ) + 1) ^ (7 : ℕ)) ^ n := by exact_mod_cast hmajor
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_nat_mul,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), h7]
theorem Qdi (n N : ℕ) (ι : Type*) [Fintype ι]
    (L : ℝ) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hlabels : Fintype.card ι ≤ N + 1) (hnN : n ≤ N + 1)
    (hn : (n : ℝ) ≤ 4 * L) (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Qai n N ι) : ℝ) ≤
      Real.exp (63 * L * (Real.log L) ^ 2) := by
  have hlog4 : Real.log 4 ≤ 3 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using ht
  have hm := mul_le_mul_of_nonneg_left
    (show Real.log 2 + 7 * Real.log ((N : ℝ) + 1) ≤ 15 * Real.log L by linarith)
    (show (0 : ℝ) ≤ n by positivity)
  have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ 15 * Real.log L by linarith)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 60 * L by positivity)
  have hsq : 1 ≤ L * (Real.log L) ^ 2 := by nlinarith [sq_nonneg (Real.log L)]
  apply (Qdg n N ι hlabels hnN).trans
  apply Real.exp_le_exp.mpr
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbg (R T n M : ℕ) (VP VQ : ℝ) : ℝ :=
  ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
    (Fintype.card (Qai n M c.tupleClasses) : ℝ) *
      VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}
lemma QcE (R T n M : ℕ) (VP VQ : ℝ)
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) : 0 ≤ Qbg R T n M VP VQ := by
  unfold Qbg
  positivity
theorem QgH (R T n M : ℕ) (L C : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRp : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hTM : T ≤ M + 1) (hnM : n ≤ M + 1) (hn : (n : ℝ) ≤ 4 * L)
    (hM : (M : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (VP VQ : ℝ) (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPup : VP ≤ L ^ (2 : ℕ)) (hQup : VQ ≤ L ^ (2 : ℕ)) :
    Qbg R T n M VP VQ ≤
      Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) := by
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hmeta (t : Fin (T + 1)) (c : CrudeWordCode R t.val R) :
      (Fintype.card (Qai n M c.tupleClasses) : ℝ) ≤
        Real.exp (63 * L * (Real.log L) ^ 2) := by
    apply Qdi n M c.tupleClasses L hL hlog _ hnM hn hM
    have hc := c.QbY
    omega
  calc
    _ ≤ ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        Real.exp (63 * L * (Real.log L) ^ 2) * (L ^ (2 : ℕ)) ^ T := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro c _
      have hmass := (c.class_mass_le hP hQ hPup hQup hU).trans
        (pow_le_pow_right₀ hU (show t.val ≤ T by omega))
      calc
        _ = (Fintype.card (Qai n M c.tupleClasses) : ℝ) *
            (VP ^ Fintype.card c.tupleClasses *
              VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := by ring
        _ ≤ _ := mul_le_mul (hmeta t c) hmass (by positivity) (by positivity)
    _ = Real.exp (63 * L * (Real.log L) ^ 2) *
        ((∑ t : Fin (T + 1), (Fintype.card (CrudeWordCode R t.val R) : ℝ)) *
          (L ^ (2 : ℕ)) ^ T) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ Real.exp (63 * L * (Real.log L) ^ 2) *
        Real.exp ((3 + 7 * C) * R * (Real.log L) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert! QdP R T 2 L C (L ^ (2 : ℕ)) hR
        (zero_lt_one.trans_le hL) hlog hslots hT hRp hU le_rfl using 1
      congr 1
      ring
    _ = _ := (Real.exp_add _ _).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qea (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  have h8 := (tendsto_rpow_atTop (show 0 < (19 / 300 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 8)
  have h64 := (tendsto_rpow_atTop (show 0 < (17 / 600 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 64)
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qd5 (2 * C) (by positivity), h8, h64] with L hL hlog hcost h8 h64
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have heq1 : L ^ (203 / 200 : ℝ) * L ^ (19 / 300 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq2 : L ^ (21 / 20 : ℝ) * L ^ (17 / 600 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have heq3 : L ^ (1 / 12 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (647 / 600 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hp1 := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hLp.le (203 / 200 : ℝ))
  rw [heq1] at hp1
  have hp2 := mul_le_mul_of_nonneg_left h64 (Real.rpow_nonneg hLp.le (21 / 20 : ℝ))
  rw [heq2] at hp2
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  rw [div_mul_eq_mul_div, heq3] at hnegative
  have hpositive := mul_le_mul_of_nonneg_left hrhi
    (show 0 ≤ C * Real.log L by positivity)
  have hlog' : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hpos2 := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ C * L by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
lemma Qcr (N : ℕ) (H T D : ℝ)
    (hH : Real.exp T ≤ H) (hN : 2 + Real.log N ≤ Real.exp D) :
    H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  calc
    _ = (2 + Real.log N) * H⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ Real.exp D * Real.exp (-T) := by
      apply mul_le_mul hN _ (inv_nonneg.mpr hHp.le) (by positivity)
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hH
    _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]
lemma Qeb :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (H : ℝ), 1 ≤ N → (N : ℝ) ≤ Real.exp L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      H⁻¹ + (1 + Real.log N) / H ≤ Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) ∧
        H⁻¹ + (1 + Real.log N) / H ≤ 1 := by
  have hs := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 2, hs] with L hL hs
  intro N H hN hNL hH
  have hLp : 0 < L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hs
  have hlogN : Real.log (N : ℝ) ≤ L := by
    have ht := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN) hNL
    simpa only [Real.log_exp] using ht
  have hnum : 2 + Real.log N ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    rw [he]
    nlinarith
  have hb := Qcr N H (L ^ (199 / 200 : ℝ)) (2 * Real.log L) hH hnum
  refine ⟨hb, hb.trans ?_⟩
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith
theorem Qec (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r N : ℕ) (H cost total : ℝ),
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      2 + Real.log N ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹ + (1 + Real.log N) / H) ^ r →
      total ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [Qea C hC] with L hL
  intro r N H cost total hrlo hrhi hH hN hcost hcost' htotal
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hnum : 0 ≤ 2 + Real.log N := by
    by_cases hzero : N = 0
    · simp [hzero]
    · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
      have hl := Real.log_nonneg hn
      linarith
  have hbase := Qcr N H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) hH hN
  have hnonneg : 0 ≤ H⁻¹ + (1 + Real.log N) / H := by
    rw [show H⁻¹ + (1 + Real.log N) / H = (2 + Real.log N) * H⁻¹ by
      rw [div_eq_mul_inv]; ring]
    positivity
  apply htotal.trans
  calc
    _ ≤ cost * (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hbase r) hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_right hcost' (by positivity)
    _ ≤ _ := hL r hrlo hrhi
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qd6 (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M mainLength h s J H B : ℕ)
      (start len : Fin n → ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ Qab P →
      Qab P ≤ L ^ (2 : ℕ) → Qab Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      W * (∑ e : Qaf R T P Q,
        if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  let A := 63 + Cw + 4 * (3 + 7 * C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qeb, Qec A hA]
      with L hL hlog hfactor hdecay
  intro R T n K M mainLength h s J H B start len P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  have hLp : 0 < L := by linarith
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  have hraw := Qd2 R T n K M mainLength h s J start len P Q supply
    hRM hsize hP hV H B hHN hB hlo hhi (hfactor B H hB hBexp hH).2
  have hcost : W * Qbg R T n M (Qab P) (Qab Q) ≤
      Real.exp (A * L * (Real.log L) ^ 2) := by
    have hb := QgH R T n M L C hR (by linarith) hlog
      hslots hT hRp hTM hnM hn hM (Qab P) (Qab Q)
      (by unfold Qab; positivity) (by unfold Qab; positivity) hPup hQup
    have hr := mul_le_mul_of_nonneg_right hRL
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    calc
      _ ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) :=
        mul_le_mul hWup hb (QcE _ _ _ _ _ _
          (by unfold Qab; positivity) (by unfold Qab; positivity))
          (Real.exp_pos _).le
      _ = Real.exp (Cw * L * (Real.log L) ^ 2 +
          (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2)) :=
        (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [A]; nlinarith)
  have hlogB : Real.log (B : ℝ) ≤ L := by
    have hb := Real.log_le_log (show (0 : ℝ) < B by exact_mod_cast (by omega : 0 < B)) hBexp
    simpa only [Real.log_exp] using hb
  have hnum : 2 + Real.log B ≤ Real.exp (A * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    calc
      _ ≤ L ^ (2 : ℕ) := by nlinarith
      _ = Real.exp (2 * Real.log L) := he.symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA2 (by linarith))
  apply hdecay K B H (W * Qbg R T n M (Qab P) (Qab Q))
    _ hKlo hKhi hH hnum (mul_nonneg hW (QcE _ _ _ _ _ _
      (by unfold Qab; positivity) (by unfold Qab; positivity))) hcost
  have hb := mul_le_mul_of_nonneg_left hraw hW
  simpa only [Qbg, mul_assoc] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev Qa8 (n R : ℕ) :=
  Fin (R + 1) × (Fin n → Fin (R + 1)) × (Fin n → Fin (R + 1))
lemma Qdf (n R : ℕ) :
    Fintype.card (Qa8 n R) = (R + 1) ^ (2 * n + 1) := by
  simp only [Qa8, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [show 2 * n + 1 = n + n + 1 by omega, pow_add, pow_add]
  ring
lemma QgM (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Qa8 n R) : ℝ) ≤
      Real.exp (18 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = ((R : ℝ) + 1) ^ (2 * n + 1) := by
      rw [Qdf]
      push_cast
      rfl
    _ ≤ (L ^ (2 : ℕ)) ^ (2 * n + 1) :=
      pow_le_pow_left₀ (by positivity) hR _
    _ = Real.exp (((2 * n + 1 : ℕ) : ℝ) * (2 * Real.log L)) := by
      rw [Real.exp_nat_mul, he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hcoef : 4 * (n : ℝ) + 2 ≤ 18 * L := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Real.log L by linarith)
      have hm' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 18 * L by positivity)
      nlinarith
lemma QcB {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (B : ℝ) (hf : ∀ i, (Fintype.card ι : ℝ) * f i ≤ B) :
    ∑ i, f i ≤ B := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    (Fintype.card ι : ℝ) * (∑ i, f i) = ∑ i, (Fintype.card ι : ℝ) * f i :=
      mul_sum _ _ _
    _ ≤ ∑ _i : ι, B := sum_le_sum (fun i _ => hf i)
    _ = (Fintype.card ι : ℝ) * B := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def Qal {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten
theorem QfJ {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    ∃ d : Qa8 n (Qal main word).length,
      (Qal main word).take d.1.val = main ∧
      ∀ i, ((Qal main word).drop (d.2.1 i).val).take (d.2.2 i).val = word i := by
  let v := Qal main word
  have hmain : main.length ≤ v.length := by simp [v, Qal]
  have hseg (i : Fin n) : ∃ start len : Fin (v.length + 1),
      (v.drop start.val).take len.val = word i := by
    obtain ⟨before, after, he⟩ := List.mem_iff_append.mp
      (List.mem_ofFn.mpr ⟨i, rfl⟩ : word i ∈ List.ofFn word)
    let preword := main ++ before.flatten
    have hv : v = preword ++ (word i ++ after.flatten) := by
      simp only [v, Qal, he, List.flatten_append, List.flatten_cons,
        preword, List.append_assoc]
    have hs : preword.length ≤ v.length := by rw [hv]; simp
    have hl : (word i).length ≤ v.length := by rw [hv]; simp; omega
    refine ⟨⟨preword.length, by omega⟩, ⟨(word i).length, by omega⟩, ?_⟩
    change (v.drop preword.length).take (word i).length = word i
    rw [hv, List.drop_left, List.take_left]
  choose start len hsegments using hseg
  refine ⟨(⟨main.length, Nat.lt_succ_of_le hmain⟩, start, len), ?_, hsegments⟩
  exact List.take_left
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
abbrev WitnessRecord (n R : ℕ) :=
  Qa8 n R × (Fin n → Fin (R + 1))
lemma QgE (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin n → Fin (R + 1)) : ℝ) ≤
      Real.exp (8 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = ((R : ℝ) + 1) ^ n := by simp
    _ ≤ (L ^ (2 : ℕ)) ^ n := pow_le_pow_left₀ (by positivity) hR n
    _ = Real.exp ((n : ℝ) * (2 * Real.log L)) := by rw [Real.exp_nat_mul, he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * Real.log L by positivity)
      have hm' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * L by positivity)
      nlinarith
lemma QgL (n R : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hn : (n : ℝ) ≤ 4 * L) (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (WitnessRecord n R) : ℝ) ≤
      Real.exp (26 * L * (Real.log L) ^ 2) := by
  change (Fintype.card (Qa8 n R × (Fin n → Fin (R + 1))) : ℝ) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ Real.exp (18 * L * (Real.log L) ^ 2) *
        Real.exp (8 * L * (Real.log L) ^ 2) :=
      mul_le_mul (QgM n R L hL hlog hn hR)
        (QgE n R L hL hlog hn hR) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
theorem QfI {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (attachment : Fin n → ℕ)
    (hattachment : ∀ i, attachment i ≤ main.length) :
    ∃ d : WitnessRecord n (Qal main word).length,
      (Qal main word).take d.1.1.val = main ∧
      (∀ i, ((Qal main word).drop (d.1.2.1 i).val).take
        (d.1.2.2 i).val = word i) ∧ ∀ i, (d.2 i).val = attachment i := by
  obtain ⟨d, hd, hw⟩ := QfJ main word
  have hmain : main.length ≤ (Qal main word).length := by
    simp [Qal]
  exact ⟨(d, fun i => ⟨attachment i, Nat.lt_succ_of_le ((hattachment i).trans hmain)⟩),
    hd, hw, fun _ => rfl⟩
theorem Qd3 (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M h s J H B : ℕ)
      (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ Qab P →
      Qab P ≤ L ^ (2 : ℕ) → Qab Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ d : WitnessRecord n R, W * (∑ e : Qaf R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0)) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qd6 C (Cw + 26) hC (by positivity)]
      with L hL hlog hdecay
  intro R T n K M h s J H B P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (WitnessRecord n R) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 26) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (26 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (QgL n R L hL hlog hn hRp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply QcB
  intro d
  have hb := hdecay R T n K M d.1.1.val h s J H B
    (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val) P Q supply W'
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
  dsimp only [W'] at hb
  rw [mul_assoc, mul_left_comm W (Fintype.card (WitnessRecord n R) : ℝ)] at hb
  exact hb
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem QaK.relabel {n : ℕ} {ι κ : Type*}
    {main : List SignedStep} {word : Fin n → List SignedStep}
    {p : ι → ℕ} {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (he : QaK main word p h s J supply)
    (q : κ → ℕ) (hq : Function.Injective q) (hprime : ∀ j, (q j).Prime)
    (hcover : ∀ i r, r ∈ Qag (word i) → ∃ j, q j = r) :
    QaK main word q h s J supply := by
  obtain ⟨mark, attachment, position, horder, hbound, _hp, _hprime,
    hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, origin, hpositive⟩ := he
  have hex (i : Fin n) : ∃ j, q j = p (mark i) := hcover i _ (hmark i)
  choose mark' hmark' using hex
  refine ⟨mark', attachment, position, horder, hbound, hq, hprime,
    hminimal, hsq, hcard, hsupport, ?_, ?_, ?_, origin, hpositive⟩
  · intro i
    rw [hmark' i]
    exact hmark i
  · intro i j hji
    rw [hmark' i]
    exact hprivate i j hji
  · intro i v hv
    rw [hmark' i] at hv
    exact hmain i v hv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qaa.realizes_support_covered {ι : Type*} [DecidableEq ι]
    (w : Qaa ι) (value : ι → ℕ) (hw : w.Realizes value)
    (hprime : ∀ i, (value i).Prime) (r : ℕ) (hr : r ∈ Qag w.word) :
    ∃ i, value i = r := by
  obtain ⟨t, ht, hr⟩ := (QaI r w.word).mp hr
  obtain ⟨k, hk⟩ := List.get_of_mem ht
  have hpr := (Nat.mem_primeFactors.mp hr).1
  have hdvd := (Nat.mem_primeFactors.mp hr).2.1
  have htup : (∏ i ∈ w.labels k, value i) = t.tuple := (hw k).trans (congrArg SignedStep.tuple hk)
  rw [← htup] at hdvd
  obtain ⟨i, _, hi⟩ := (hpr.prime.dvd_finsetProd_iff value).mp hdvd
  exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hpr (hprime i)).mp hi).symm⟩
lemma QgU {v w : List SignedStep}
    (hvw : ∀ t ∈ v, t ∈ w) : Qag v ⊆ Qag w := by
  intro p hp
  obtain ⟨t, ht, hpt⟩ := (QaI p v).mp hp
  exact (QaI p w).mpr ⟨t, hvw t ht, hpt⟩
lemma Qaf.tuple_support_covered {R T : ℕ} {P Q : Finset ℕ}
    (e : Qaf R T P Q) (hc : e.2.1.KindConsistent)
    (hi : e.2.1.RowInjective) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ) (hr : r ∈ Qag e.decode) :
    ∃ z, (e.2.2.1 z).val = r := by
  let a := fun z => (e.2.2.1 z).val
  let b := fun z => (e.2.2.2 z).val
  have he := e.2.1.Qch hc hi a b
  apply ((e.2.1.labeledWord b).resample a).realizes_support_covered a
    ((e.2.1.labeledWord b).QbM a) (fun z => hP _ (e.2.2.1 z).property) r
  rw [he]
  exact hr
theorem Qaf.covers_witnesses {R T n : ℕ} {P Q : Finset ℕ}
    (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hprime : ∀ p ∈ P, p.Prime)
    (mainLength : ℕ) (start len : Fin n → ℕ) (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    {ι : Type*} (p : ι → ℕ)
    (hnum : QaK ((List.ofFn w).take mainLength)
      (fun i => ((List.ofFn w).drop (start i)).take (len i)) p h s J supply) :
    ∃ e : Qaf R T P Q, e.Witnesses n mainLength start len h s J supply ∧
      e.decode = List.ofFn w ∧
      e.weight = ∏ q ∈ Qae (List.ofFn w), (q : ℝ)⁻¹ := by
  obtain ⟨e, he, hc, hi, hinj, hweight⟩ := covers w hT ht hq hP hQ hd
  have hnum' : QaK (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i)) p h s J supply := by
    simpa only [he] using hnum
  have hcover (i : Fin n) (r : ℕ)
      (hr : r ∈ Qag ((e.decode.drop (start i)).take (len i))) :
      ∃ z, (e.2.2.1 z).val = r := by
    apply e.tuple_support_covered hc hi hprime r
    apply QgU (fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take ht)) hr
  exact ⟨e, ⟨hc, hi, hnum'.relabel _ hinj (fun z => hprime _ (e.2.2.1 z).property) hcover⟩,
    he, hweight⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qc3 {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℕ) (hatt : ∀ i, attachment i ≤ main.length)
    (P Q : Finset ℕ) (T h s J : ℕ) (supply : ℕ → ℕ → Prop) (p : ι → ℕ)
    (hnum : QaK main word p h s J supply)
    (hT : Fintype.card (ActualPrimeSlot (Qal main word).get) ≤ T)
    (ht : ∀ t ∈ Qal main word, Squarefree t.tuple)
    (hq : ∀ t ∈ Qal main word, Squarefree t.padding)
    (hP : ∀ t ∈ Qal main word, t.tuple.primeFactors ⊆ P)
    (hQ : ∀ t ∈ Qal main word, t.padding.primeFactors ⊆ Q)
    (hd : ∀ t ∈ Qal main word, ∀ u ∈ Qal main word,
      Disjoint t.tuple.primeFactors u.padding.primeFactors)
    (hprime : ∀ p ∈ P, p.Prime) :
    ∃ d : WitnessRecord n (Qal main word).length,
      ∃ e : Qaf (Qal main word).length T P Q,
        e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply ∧
        e.decode = Qal main word ∧
        e.decode.take d.1.1.val = main ∧
        (∀ i, (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val = word i) ∧
        (∀ i, (d.2 i).val = attachment i) ∧
        e.weight = ∏ q ∈ Qae e.decode, (q : ℝ)⁻¹ := by
  let v := Qal main word
  obtain ⟨d, hdmain, hdword, hdatt⟩ := QfI main word attachment hatt
  have hnum' : QaK ((List.ofFn v.get).take d.1.1.val)
      (fun i => ((List.ofFn v.get).drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
      p h s J supply := by
    simpa only [List.ofFn_get, v, hdmain, hdword] using hnum
  obtain ⟨e, he, hdecode, hweight⟩ := Qaf.covers_witnesses v.get hT
    (fun i => ht _ (List.get_mem v i)) (fun i => hq _ (List.get_mem v i))
    (fun i => hP _ (List.get_mem v i)) (fun i => hQ _ (List.get_mem v i))
    (fun i j => hd _ (List.get_mem v i) _ (List.get_mem v j)) hprime
    d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
    h s J supply p hnum'
  rw [List.ofFn_get] at hdecode hweight
  refine ⟨d, e, he, hdecode, ?_, ?_, hdatt, ?_⟩
  · simpa only [hdecode] using hdmain
  · intro i
    simpa only [hdecode] using hdword i
  · simpa only [hdecode] using hweight
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ Qae (word j))
def QbV {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment j + Qad h ((word j).take k.val) : ℤ) : ZMod (p i))
theorem QfR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
      (QbV p S h B word attachment) ≤
      ∏ i ∈ Qbj p S word, (p i : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (v.val : ZMod (p i)) =
          -((attachment j + Qad h ((word j).take k.val) : ℤ) : ZMod (p i))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.Qev]
  unfold Qbj
  rw [prod_filter]
  apply Finset.prod_le_prod
  · intro i _
    exact FiniteLaw.Qfw _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ Qae (word j)
    · rw [if_pos hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (Qcj (word j) (p i)).mp hj
      exact ((Qaj B (p i) (hp i) (hpB i)).QbL
        (fun v hv => hv hi.1 j k hk)).trans_eq (Qgt B (p i) (hp i) (hpB i) _)
    · rw [if_neg hi]
      exact FiniteLaw.Qcq _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfE {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
    (∏ i ∈ M, weight i) * (∏ i ∈ W \ M, weight i) = ∏ i ∈ M ∪ W, weight i := by
  have hd : Disjoint M (W \ M) := by
    apply disjoint_left.mpr
    intro i hi hwi
    exact (mem_sdiff.mp hwi).2 hi
  rw [← prod_union hd]
  congr 1
  ext i
  simp only [mem_union, mem_sdiff]
  tauto
lemma Qep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    Qbj p S word =
      (univ.filter (fun i => ∃ j, p i ∈ Qae (word j))) \ S := by
  ext i
  simp only [Qbj, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto
theorem QeI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
        (∏ i ∈ Qbj p S word, (p i : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ Qae (word j)),
        (p i : ℝ)⁻¹ := by
  rw [Qep]
  exact QfE _ _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgR (v w : List SignedStep) :
    Qae (v ++ w) =
      Qae v ∪ Qae w := by
  simp only [Qae, List.toFinset_append, union_biUnion]
lemma Qcs {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    Qae (Qal main word) =
      Qae main ∪ univ.biUnion (fun j => Qae (word j)) := by
  rw [Qal, QgR]
  congr 1
  ext p
  simp only [Qae, mem_biUnion, List.mem_toFinset,
    List.mem_flatten, List.mem_ofFn, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ⟨i, rfl⟩, ha⟩, hp⟩
    exact ⟨i, a, ha, hp⟩
  · rintro ⟨i, a, ha, hp⟩
    exact ⟨a, ⟨word i, ⟨i, rfl⟩, ha⟩, hp⟩
lemma QdO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hinj : Function.Injective p) (Q : Finset ℕ)
    (hcover : ∀ q ∈ Q, ∃ i, p i = q) :
    (∏ i ∈ univ.filter (fun i => p i ∈ Q), (p i : ℝ)⁻¹) =
      ∏ q ∈ Q, (q : ℝ)⁻¹ := by
  have he : (univ.filter (fun i => p i ∈ Q)).image p = Q := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  conv_rhs => rw [← he, prod_image (fun i _ j _ hij => hinj hij)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def WitnessRecord.Realizes {R T n : ℕ} {P Q : Finset ℕ}
    (d : WitnessRecord n R) (e : Qaf R T P Q) (main : List SignedStep) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = Qal main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ Qae e.decode, (q : ℝ)⁻¹
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qaf.divisor_support_subset {R T : ℕ} {P Q : Finset ℕ}
    (e : Qaf R T P Q)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    Qae e.decode ⊆ P ∪ Q := by
  let c := e.2.1
  let value := joinCoordinates c.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val)
  have hv (z : c.usedClasses) : value z ∈ P ∪ Q := by
    by_cases hz : z ∈ c.tupleClasses
    · exact mem_union_left _ (by simpa only [value, joinCoordinates, hz, dite_true]
        using (e.2.2.1 ⟨z, hz⟩).property)
    · exact mem_union_right _ (by simpa only [value, joinCoordinates, hz, dite_false]
        using (e.2.2.2 ⟨z, hz⟩).property)
  have hpv (z : c.usedClasses) : (value z).Prime := by
    rcases mem_union.mp (hv z) with hz | hz
    · exact hP _ hz
    · exact hQ _ hz
  intro q hq
  have hm : ∃ i : Fin R, q ∈
      ((c.primeData value).factor i true * (c.primeData value).factor i false).primeFactors := by
    change q ∈ Qae (c.primeData value).word at hq
    simpa only [Qae, PrimeSlotData.word, mem_biUnion,
      List.mem_toFinset, List.mem_ofFn, exists_exists_eq_and] using hq
  obtain ⟨i, hi⟩ := hm
  have hprime := (Nat.mem_primeFactors.mp hi).1
  have hdvd := (Nat.mem_primeFactors.mp hi).2.1
  have hf (b : Bool) (hd : q ∣ (c.primeData value).factor i b) : q ∈ P ∪ Q := by
    obtain ⟨j, _, hj⟩ := (hprime.prime.dvd_finsetProd_iff
      (c.primeData value).prime).mp hd
    have he : q = value (c.classAt j) :=
      (Nat.prime_dvd_prime_iff_eq hprime (hpv (c.classAt j))).mp hj
    rw [he]
    exact hv _
  rcases hprime.dvd_mul.mp hdvd with hd | hd
  · exact hf true hd
  · exact hf false hd
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qci {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (t : SignedStep) :
    t ∈ Qal main word ↔ t ∈ main ∨ ∃ i, t ∈ word i := by
  simp [Qal]
lemma QfF {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    (Qal main word).length = main.length + ∑ i, (word i).length := by
  simp [Qal, List.length_flatten, List.sum_ofFn]
lemma QfG {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (s : ℕ) (hlen : ∀ i, (word i).length ≤ s) :
    (Qal main word).length ≤ main.length + n * s := by
  rw [QfF]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, s := sum_le_sum (fun i _ => hlen i)
    _ = _ := by simp
theorem QfH {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) (J M : ℕ)
    (hmain : ∀ t ∈ main, t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M)
    (hword : ∀ i t, t ∈ word i →
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot (Qal main word).get) ≤
      (Qal main word).length * (J + M) := by
  have hvalid (t : SignedStep) (ht : t ∈ Qal main word) :
      t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M := by
    rcases (Qci main word t).mp ht with ht | ⟨i, hi⟩
    · exact hmain t ht
    · exact hword i t hi
  exact QcU _ J M
    (fun i => (hvalid _ (List.get_mem _ i)).1)
    (fun i => (hvalid _ (List.get_mem _ i)).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaR (P Q : Finset ℕ) (J M : ℕ) (t : SignedStep) : Prop :=
  Squarefree t.tuple ∧ Squarefree t.padding ∧
    t.tuple.primeFactors.card ≤ J ∧ t.padding.primeFactors.card ≤ M ∧
    t.tuple.primeFactors ⊆ P ∧ t.padding.primeFactors ⊆ Q
end TPC
end OAI
namespace OAI
namespace TPC.Qaw
open Finset
open scoped Classical
variable {h J M : ℕ} (F : Qaw h J M)
lemma catalog_pairs (s : ℕ) (c : QaQ F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : (t.tuple, t.padding) ∈ F.pairs :=
  c.property.1.2.2.1 t ht
lemma Qdj (s : ℕ) (c : QaQ F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : QaR F.P F.Q J M t := by
  have hp := F.catalog_pairs s c t ht
  exact ⟨F.tuple_squarefree _ hp, F.padding_squarefree _ hp,
    (F.tuple_card _ hp).le, F.padding_card _ hp, F.tuple_pool _ hp, F.padding_pool _ hp⟩
lemma Qdn (s : ℕ) (c : QaQ F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : Squarefree (t.padding * t.tuple) :=
  F.QgD _ (F.catalog_pairs s c t ht)
lemma Qdm (s : ℕ) (c : QaQ F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : t.tuple.primeFactors.card = J :=
  F.tuple_card _ (F.catalog_pairs s c t ht)
lemma Qdl (s : ℕ) (c : QaQ F.pairs h s)
    (q v : ℕ) (hq : TuplePrimeAt (decodeStepWord c.val) q v) :
    ¬q ∣ h ∧ ∀ t ∈ decodeStepWord c.val, ¬q ∣ t.padding := by
  obtain ⟨hqprime, t, ht, hqt⟩ := hq
  have htpairs := F.catalog_pairs s c t (List.mem_of_getElem? ht)
  have hqP : q ∈ F.P := F.tuple_pool _ htpairs
    (hqprime.mem_primeFactors hqt (F.tuple_squarefree _ htpairs).ne_zero)
  refine ⟨F.excluded q hqP, ?_⟩
  intro a ha hqa
  have hapairs := F.catalog_pairs s c a ha
  have hqQ : q ∈ F.Q := F.padding_pool _ hapairs
    (hqprime.mem_primeFactors hqa (F.padding_squarefree _ hapairs).ne_zero)
  exact disjoint_left.mp F.disjoint hqP hqQ
lemma Qdk (s : ℕ) (c : QaQ F.pairs h s)
    (q : ℕ) (hq : q ∈ F.P) (t : SignedStep) (ht : t ∈ decodeStepWord c.val) :
    ¬q ∣ t.padding := by
  intro hd
  have hpairs := F.catalog_pairs s c t ht
  have hqQ : q ∈ F.Q := F.padding_pool _ hpairs
    ((F.primeP q hq).mem_primeFactors hd (F.padding_squarefree _ hpairs).ne_zero)
  exact disjoint_left.mp F.disjoint hq hqQ
end TPC.Qaw
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaM {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((Qad h (main.take k.val) : ℤ) : ZMod (p i))
theorem QbO {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    QaM p S h B main x ↔ QaM p S h B main y := by
  constructor
  · intro hx i hi k hk
    rw [← hxy i hi]
    exact hx i hi k hk
  · intro hy i hi k hk
    rw [hxy i hi]
    exact hy i hi k hk
theorem Qgr {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ)
    (hS : ∀ i ∈ S, p i ∈ Qae main)
    (hcover : ∀ q ∈ Qae (Qal main word), ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (fun x => QaM p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, QaE p h (word j) (attachment j) B y) ≤
      ∏ q ∈ Qae (Qal main word), (q : ℝ)⁻¹ := by
  let words : Fin (n + 1) → List SignedStep := Fin.cases main word
  let atts : Fin (n + 1) → ℤ := Fin.cases 0 attachment
  have hmono :
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (fun x => QaM p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, QaE p h (word j) (attachment j) B y) ≤
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (QbV p S h B words atts) := by
    apply FiniteLaw.QbL
    rintro x ⟨hm, y, hy, hw⟩ i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [words, atts, Fin.cases_zero, zero_add] using hm i hi
    · intro k hk
      rw [← hy i hi]
      exact hw j k i hk
  have hb := hmono.trans (QfR (n + 1) B h p hp hpB S words atts)
  apply (mul_le_mul_of_nonneg_left hb (prod_nonneg (fun _ _ => by positivity))).trans_eq
  rw [QeI]
  have hw (q : ℕ) : (∃ j, q ∈ Qae (words j)) ↔
      q ∈ Qae (Qal main word) := by
    rw [Qcs, mem_union, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun hj => Or.inl hj
      · exact fun hj => Or.inr ⟨i, mem_univ _, hj⟩
    · rintro (hm | ⟨j, _, hj⟩)
      · exact ⟨0, hm⟩
      · exact ⟨j.succ, hj⟩
  have he : S ∪ univ.filter (fun i => ∃ j, p i ∈ Qae (words j)) =
      univ.filter (fun i => p i ∈ Qae (Qal main word)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro (hi | hi)
      · rw [Qcs]
        exact mem_union_left _ (hS i hi)
      · exact hi
    · intro hi
      exact Or.inr hi
  rw [he]
  exact QdO p hinj _ hcover
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qf6 {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S M : Finset ι) (hSM : S ⊆ M) (a x : ι → A)
    (R F : (ι → A) → ℝ)
    (hR : ∀ y z, (∀ i, i ∉ M → y i = z i) → R y = R z) :
    Qam S a (fun y => R y * F y) x =
      R x * Qam S a F x := by
  have hsame (z : S → A) :
      R (joinCoordinates S z (fun i : {i // i ∉ S} => x i)) = R x := by
    apply hR
    intro i hi
    have hiS : i ∉ S := fun his => hi (hSM his)
    simp only [joinCoordinates, hiS, dite_false]
  unfold Qam
  simp_rw [hsame]
  exact Qck _ _ _ _
theorem Qf5 {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (S T : Finset ι) (hST : Disjoint S T)
    (a b x : ι → A) (F : (ι → A) → ℝ) :
    Qam S a (fun y => F (Qah T b y)) x =
      Qam S a F (Qah T b x) := by
  have hcomm (z : S → A) :
      Qah T b (joinCoordinates S z (fun i : {i // i ∉ S} => x i)) =
        joinCoordinates S z (fun i : {i // i ∉ S} => Qah T b x i) := by
    funext i
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun hiT => disjoint_left.mp hST hiS hiT
      simp only [QaZ, hiT, ite_false, joinCoordinates, hiS, dite_true]
    · simp only [joinCoordinates, hiS, dite_false, QaZ]
  have hx : (fun i : S => Qah T b x i) = (fun i : S => x i) := by
    funext i
    have hiT : i.val ∉ T := fun hiT => disjoint_left.mp hST i.property hiT
    simp only [QaZ, hiT, ite_false]
  unfold Qam
  simp_rw [hcomm]
  rw [hx]
lemma QgF {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) : |QaA I x| ≤ 1 := by
  unfold QaA
  rw [abs_prod]
  calc
    _ ≤ ∏ _w : W, (1 : ℝ) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro w _
      cases hi : I w x <;> norm_num [hi]
    _ = _ := prod_const_one
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbq {h J M : ℕ}
    (F : Qaw h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  QaA
    (fun a : Fin (D + 1) × QaQ F.pairs h s => fun z => decide
      (QaE (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qad h (main.take (min a.1.val main.length))) B z)) x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
lemma Qfx (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ S, θ (label t)) = ∏ i, θ i ^ (S.filter (fun t => label t = i)).card := by
  rw [← prod_fiberwise' S label θ]
  simp only [prod_const]
omit [Fintype ι] in
lemma QeJ (S : Finset τ) (label : τ → ι) (i : ι) :
    i ∈ S.image label ↔ 0 < (S.filter (fun t => label t = i)).card := by
  rw [card_pos, filter_nonempty_iff]
  exact mem_image
lemma Qcg (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ i ∈ S.image label, θ i) =
      ∏ i, θ i ^ (if (S.filter (fun t => label t = i)).card = 0 then 0 else 1) := by
  have he : (∏ i ∈ S.image label, θ i) =
      ∏ i, if i ∈ S.image label then θ i else 1 := by
    rw [← prod_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
  rw [he]
  apply prod_congr rfl
  intro i _
  have hi := QeJ S label i
  by_cases hc : (S.filter (fun t => label t = i)).card = 0
  · have hn : i ∉ S.image label := by simpa [hc] using hi
    simp [hc, hn]
  · have hm : i ∈ S.image label := hi.mpr (Nat.pos_of_ne_zero hc)
    simp [hc, hm]
lemma QdS (L U : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ U, θ (label t)) * (∏ i ∈ L.image label, θ i) =
      ∏ i, θ i ^ Qbk
        (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card := by
  rw [Qfx, Qcg, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add]
  rfl
omit [Fintype ι] [DecidableEq ι] in
lemma QcO (U : Finset τ) (label : τ → ι) (θ : ι → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) :
    |(-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)| = ∏ t ∈ U, θ (label t) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (prod_nonneg (fun t _ => hθ (label t)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def Qa1 (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ QaF label ∧ lit t = true)
def Qa2 (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ QaF label ∧ lit t = false)
lemma QeQ (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (Qa1 label lit).filter (fun t => label t = i) =
      if i ∈ QaF label then litOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ QaF label <;>
    simp [Qa1, litOccurrences, Qaz, ht, hi]
lemma QeR (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (Qa2 label lit).filter (fun t => label t = i) =
      if i ∈ QaF label then QaU label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ QaF label <;>
    simp [Qa2, QaU, Qaz, ht, hi]
lemma Qgj (label : τ → ι) (i : ι)
    (hi : i ∈ singletonLabels label) : i ∉ QaF label := by
  have hc := (mem_filter.mp hi).2
  simp only [QaF, mem_filter, mem_univ, true_and, hc]
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
noncomputable def Qbb (p : ι → ℕ) (S : Finset ι)
    (L U : Finset τ) (label : τ → ι) : ℝ :=
  (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
    (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)
theorem Qgw (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (L U : Finset τ) (label : τ → ι) (target : τ → Fin B)
    (a base : ι → Fin B) (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hR : 0 ≤ R) (hL : LitConsistent L label target)
    (hSL : Disjoint S (L.image label))
    (ha : ∀ i ∈ S, (a i).val < p i)
    (htarget : ∀ t ∈ L, (target t).val < p (label t)) :
    |(FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹)) * G x)))| ≤
      R * Qbb p S L U label *
        (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
          (fun x => |Qam S a
            (fun x => G (Qah (L.image label)
              (litForcedTarget L label target base) x)) x|) := by
  let μ := fun i => Qaj B (p i) (hp i) (hpB i)
  have hs : ∀ x : ι → Fin B,
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
        ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    intro x
    apply prod_congr rfl
    intro i hi
    rw [Qbf B (p i) (hp i) (hpB i) (a i) (ha i hi)]
  have hsp : (∏ i ∈ S, (μ i).weight (a i)) = ∏ i ∈ S, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    exact Qbf B (p i) (hp i) (hpB i) (a i) (ha i hi)
  have hlp : (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) =
      ∏ i ∈ L.image label, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [QbJ L label target base hL t ht]
    exact Qbf B (p (label t)) (hp _) (hpB _) _ (htarget t ht)
  have hc : |R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)| =
      R * ∏ t ∈ U, (p (label t) : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_nonneg hR,
      QcO U label (fun i => (p i : ℝ)⁻¹)
        (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hb := QdQ μ S L label target a base
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL hSL
  simp only [hs, hc, hsp, hlp] at hb
  simpa only [Qbb, mul_assoc] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ A : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def singletonSlots (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ singletonLabels label)
def Qac (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ QaF label)
lemma Qbm (label : τ → ι) (i : singletonLabels label) :
    ∃ t, label t = i.val := by
  have hc := (mem_filter.mp i.property).2
  have hn : (Qaz label i.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  exact ⟨t, (mem_filter.mp ht).2⟩
noncomputable def QaS (label : τ → ι) (i : singletonLabels label) : τ :=
  Classical.choose (Qbm label i)
lemma Qbl (label : τ → ι) (i : singletonLabels label) :
    label (QaS label i) = i.val :=
  Classical.choose_spec (Qbm label i)
lemma Qbz (label : τ → ι) (i : singletonLabels label)
    (t : τ) (ht : label t = i.val) : t = QaS label i := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp i.property).2
  have htmem : t ∈ Qaz label i.val := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hrmem : QaS label i ∈ Qaz label i.val :=
    mem_filter.mpr ⟨mem_univ _, Qbl label i⟩
  rw [ha, mem_singleton] at htmem hrmem
  exact htmem.trans hrmem.symm
noncomputable def singletonTarget (label : τ → ι) (target : τ → A) (base : ι → A) : ι → A :=
  fun i => if hi : i ∈ singletonLabels label
    then target (QaS label ⟨i, hi⟩) else base i
lemma Qgf (label : τ → ι) (f : τ → ℝ) :
    (∏ t ∈ singletonSlots label, f t) =
      ∏ i : singletonLabels label, f (QaS label i) := by
  apply prod_bij (fun t ht => (⟨label t, (mem_filter.mp ht).2⟩ : singletonLabels label))
  · intro t ht
    exact mem_univ _
  · intro t ht u hu he
    have htu : label t = label u := congrArg Subtype.val he
    exact (Qbz label ⟨label t, (mem_filter.mp ht).2⟩ t rfl).trans
      (Qbz label ⟨label t, (mem_filter.mp ht).2⟩ u htu.symm).symm
  · intro i _
    refine ⟨QaS label i, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (Qbl label i).symm ▸ i.property⟩
    · exact Subtype.ext (Qbl label i)
  · intro t ht
    rw [← Qbz label ⟨label t, (mem_filter.mp ht).2⟩ t rfl]
lemma Qdr [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t ∈ singletonSlots label,
      ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [Qgf]
  rw [← Finset.prod_coe_sort (s := singletonLabels label) (f := fun i : ι =>
    ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i))]
  apply prod_congr rfl
  intro i _
  simp only [Qbl, singletonTarget, dif_pos i.property]
lemma Qdu [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      (∏ t ∈ Qac label,
        ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) *
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [← Qdr label target base x θ]
  have he : singletonSlots label = univ.filter (fun t => t ∉ Qac label) := by
    ext t
    have hp : 0 < (Qaz label (label t)).card :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    simp only [singletonSlots, Qac, singletonLabels, QaF,
      mem_filter, mem_univ, true_and]
    omega
  rw [he]
  have hcomp : univ.filter (fun t => t ∉ Qac label) =
      (Qac label)ᶜ := by ext t; simp
  rw [hcomp]
  exact (prod_mul_prod_compl (Qac label) (fun t : τ =>
    ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t)))).symm
lemma Qds [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ)
    (R : ℝ) (G : (ι → A) → ℝ) :
    R * (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x =
      ∑ U ∈ (Qac label).powerset,
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ Qac label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x)) := by
  rw [Qdu label target base x θ,
    Qdq (Qac label) label target θ x]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro U _
  ring
theorem Qdt [Fintype A] [DecidableEq A]
    (μ : FiniteLaw (ι → A)) (label : τ → ι) (target : τ → A)
    (base : ι → A) (θ : ι → ℝ) (R : ℝ) (G : (ι → A) → ℝ) :
    μ.average (fun x => R *
      (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x) =
      ∑ U ∈ (Qac label).powerset, μ.average (fun x =>
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ Qac label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x))) := by
  simp_rw [Qds label target base _ θ R G]
  simp only [FiniteLaw.average, mul_sum]
  rw [sum_comm]
lemma Qcz (label : τ → ι) (U : Finset τ) :
    Disjoint (singletonLabels label) ((Qac label \ U).image label) := by
  apply disjoint_left.mpr
  intro i hi hiL
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hiL
  exact Qgj label _ hi ((mem_filter.mp (mem_sdiff.mp ht).1).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma QcD (B : ℕ) (p : ι → ℕ) (label : τ → ι)
    (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (i : ι)
    (hi : i ∈ singletonLabels label) :
    (singletonTarget label target base i).val < p i := by
  simp only [singletonTarget, dif_pos hi]
  simpa only [Qbl] using
    htarget (QaS label ⟨i, hi⟩)
lemma QgB (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (U : Finset τ)
    (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hL : ¬LitConsistent (Qac label \ U) label target) :
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ Qac label \ U,
          if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ singletonLabels label,
            ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
              (p i : ℝ)⁻¹)) * G x))) = 0 := by
  have hprod (x : ι → Fin B) :
      (∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
          (Qaj B (p i) (hp i) (hpB i)).weight
            (singletonTarget label target base i))) =
        ∏ i ∈ singletonLabels label,
          ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    apply prod_congr rfl
    intro i hi
    rw [Qbf B (p i) (hp i) (hpB i) _
      (QcD B p label target base htarget i hi)]
  have hz := QdR
    (fun i => Qaj B (p i) (hp i) (hpB i)) (singletonLabels label)
    (Qac label \ U) label target (singletonTarget label target base)
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL
  simpa only [hprod] using hz
theorem Qgv (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R : ℝ) (hR : 0 ≤ R) (G : (ι → Fin B) → ℝ) :
    |(FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun x => R * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (Qac label).powerset,
        if LitConsistent (Qac label \ U) label target then
          R * Qbb p (singletonLabels label) (Qac label \ U) U label *
            (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
              (fun x => |Qam (singletonLabels label)
                (singletonTarget label target base)
                (fun x => G (Qah ((Qac label \ U).image label)
                  (litForcedTarget (Qac label \ U) label target base) x)) x|)
        else 0 := by
  rw [Qdt _ label target base (fun i => (p i : ℝ)⁻¹) R G]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro U _
  by_cases hL : LitConsistent (Qac label \ U) label target
  · rw [if_pos hL]
    exact Qgw B p hp hpB (singletonLabels label)
      (Qac label \ U) U label target (singletonTarget label target base) base
      R G hR hL (Qcz label U)
      (QcD B p label target base htarget)
      (fun t _ => htarget t)
  · rw [if_neg hL,
      QgB B p hp hpB label target base htarget U R G hL, abs_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qb7 (S : Finset ι) (θ : ι → ℝ) (e : ι → ℕ) :
    (∏ i ∈ S, θ i ^ e i) = ∏ i, θ i ^ (if i ∈ S then e i else 0) := by
  calc
    _ = ∏ i, if i ∈ S then θ i ^ e i else 1 := by
      rw [← prod_filter]
      simp
    _ = _ := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp
theorem Qe0 (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) :
    (∏ t ∈ Qa2 label lit, (p (label t))⁻¹) *
      (∏ i ∈ (Qa1 label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) =
        (∏ i ∈ univ.image label, (p i)⁻¹) *
          ∏ i ∈ QaF label, (p i)⁻¹ ^
            Qbi (litOccurrences label lit i).card
              (QaU label lit i).card := by
  rw [QdS (Qa1 label lit)
    (Qa2 label lit) label (fun i => (p i)⁻¹)]
  have hs : (∏ i ∈ singletonLabels label, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ singletonLabels label then 1 else 0) := by
    simpa only [pow_one] using
      Qb7 (singletonLabels label) (fun i => (p i)⁻¹) (fun _ => 1)
  rw [hs, Qcg univ label (fun i => (p i)⁻¹),
    Qb7 (QaF label) (fun i => (p i)⁻¹)
      (fun i => Qbi (litOccurrences label lit i).card
        (QaU label lit i).card), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add]
  congr 1
  rw [QeQ, QeR]
  by_cases hn : i ∈ QaF label
  · have hc := (mem_filter.mp hn).2
    have hm := lit_unlit_count label lit i
    have hp := QeB (litOccurrences label lit i).card
      (QaU label lit i).card (by omega)
    have hns : i ∉ singletonLabels label := by
      simp only [singletonLabels, mem_filter, mem_univ, true_and]
      omega
    simp only [if_pos hn, if_neg hns, add_zero,
      Qbi]
    have hz : (univ.filter (fun t => label t = i)).card ≠ 0 := by
      change (Qaz label i).card ≠ 0
      omega
    simp only [if_neg hz]
    omega
  · have hc : (Qaz label i).card < 2 := by
      simpa only [QaF, mem_filter, mem_univ, true_and, not_le] using hn
    simp only [if_neg hn, card_empty, Qbk, ↓reduceIte,
      add_zero, zero_add]
    by_cases hzero : (Qaz label i).card = 0
    · have hns : i ∉ singletonLabels label := by
        simp [singletonLabels, hzero]
      simp only [if_neg hns]
      change 0 = if (Qaz label i).card = 0 then 0 else 1
      rw [if_pos hzero]
    · have hone : (Qaz label i).card = 1 := by omega
      have hss : i ∈ singletonLabels label := by simp [singletonLabels, hone]
      simp only [if_pos hss]
      change 1 = if (Qaz label i).card = 0 then 0 else 1
      rw [if_neg hzero]
theorem QeZ (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) (H : ℝ) (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ Qa2 label lit, (p (label t))⁻¹) *
      (∏ i ∈ (Qa1 label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) ≤
        (∏ i ∈ univ.image label, (p i)⁻¹) * H⁻¹ ^
          (∑ i ∈ QaF label,
            Qbi (litOccurrences label lit i).card
              (QaU label lit i).card) := by
  rw [Qe0, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod
    · intro i _
      exact pow_nonneg (inv_nonneg.mpr (hH.trans_le (hp i)).le) _
    · intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans_le (hp i)).le)
        (inv_anti₀ hH (hp i)) _
  · exact prod_nonneg (fun i _ => inv_nonneg.mpr (hH.trans_le (hp i)).le)
noncomputable def designationLit (U : Finset τ) (t : τ) : Bool := decide (t ∉ U)
lemma QdU (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qac label) :
    Qa2 label (designationLit U) = U := by
  ext t
  simp only [Qa2, mem_filter, mem_univ, true_and, designationLit,
    decide_eq_false_iff_not, not_not]
  constructor
  · exact And.right
  · intro ht
    exact ⟨(mem_filter.mp (hU ht)).2, ht⟩
lemma QdT (label : τ → ι) (U : Finset τ) :
    Qa1 label (designationLit U) = Qac label \ U := by
  ext t
  simp [Qa1, Qac, designationLit, and_comm]
theorem Qeq (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qac label) (p : ι → ℕ) (H : ℝ)
    (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    Qbb p (singletonLabels label) (Qac label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ QaF label,
          Qbi (litOccurrences label (designationLit U) i).card
            (QaU label (designationLit U) i).card) := by
  simpa only [QdU label U hU, QdT, Qbb]
    using QeZ label (designationLit U)
      (fun i => (p i : ℝ)) H hH hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qc8 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {f g : A → ℝ} (h : ∀ x, μ.weight x ≠ 0 → f x = g x) :
    μ.average f = μ.average g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · rw [h x hx]
noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
lemma Qem (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) :
    (forcedResidue B p hp hpB offset).val < p := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _
lemma QdX (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (offset : ℤ) (z : Fin B) (hz : z.val < p) :
    (p : ℤ) ∣ (z.val : ℤ) + offset ↔ z = forcedResidue B p hp hpB offset := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (p : ℤ) ∣ (z.val : ℤ) + offset ↔
      (z.val : ZMod p) = -(offset : ZMod p) :=
    QbN (z.val : ZMod p) (z.val : ℤ) offset (by simp)
  rw [he]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hz, forcedResidue] using hv
  · intro h
    subst z
    exact ZMod.natCast_zmod_val _
theorem Qgx {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R : ℝ) (G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  apply FiniteLaw.Qc8
  intro z hz
  have hs := (Qgs B p hp hpB z).mp hz
  have he (t : τ) := QdX B (p (label t)) (hp _) (hpB _)
    (offset t) (z (label t)) (hs (label t))
  simp only [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaV {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((Qad h (main.take k.val) : ℤ) : ZMod (p i))
theorem QeF {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : QaV p h B main x) : QaM p S h B main x := by
  intro i hi k hk
  rw [Nat.primeFactors_mul (hpad _ (List.get_mem main k))
    (htuple _ (List.get_mem main k)), mem_union] at hk
  rcases hk with hk | hk
  · exact hx k i hk
  · exact (hi (hcover k i hk)).elim
theorem QeE {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    QaV p h B main x ↔ QaV p h B main y := by
  constructor
  · intro hx k i hi
    rw [← hxy i (hsep k i hi)]
    exact hx k i hi
  · intro hy k i hi
    rw [hxy i (hsep k i hi)]
    exact hy k i hi
noncomputable def QaH {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (x : ι → Fin B) : ℝ :=
  if QaV p h B main x then R x else 0
lemma Qe6 {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ)
    (hR : ∀ x, 0 ≤ R x) (x : ι → Fin B) :
    0 ≤ QaH p h B main R x := by
  unfold QaH
  split_ifs
  · exact hR x
  · exact le_rfl
lemma Qe5 {ι : Type*} (p : ι → ℕ)
    (h B : ℕ) (main : List SignedStep) (R : (ι → Fin B) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hR : ∀ x, R x ≤ C) (x : ι → Fin B) :
    QaH p h B main R x ≤ C := by
  unfold QaH
  split_ifs
  · exact hR x
  · exact hC
theorem Qe7 {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : QaH p h B main R x ≠ 0) :
    QaM p S h B main x := by
  apply QeF p S h B main x hpad htuple hcover
  by_contra hn
  exact hx (if_neg hn)
theorem Qe4 {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (R : (ι → Fin B) → ℝ)
    (hsep : ∀ (k : Fin main.length) i, p i ∈ (main.get k).padding.primeFactors → i ∉ S)
    (hR : ∀ x y, (∀ i, i ∉ S → x i = y i) → R x = R y)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    QaH p h B main R x = QaH p h B main R y := by
  unfold QaH
  rw [QeE p S h B main hsep x y hxy, hR x y hxy]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdI {J R : ℕ} {P : Fin J → Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun a : Qav J R P × (Fin R → ℕ) =>
      columnTupleWord a.1 forward a.2) := by
  intro a b hab
  have hsteps := List.ofFn_injective hab
  apply Prod.ext
  · funext j i
    have htuple := congrArg SignedStep.tuple (congrFun hsteps i)
    have hvalues := Qfs hprime hdisjoint htuple
    exact congrFun hvalues j
  · funext i
    exact congrArg SignedStep.padding (congrFun hsteps i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgz {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (Qac label).powerset,
        if LitConsistent (Qac label \ U) label target then
          Qbb p (singletonLabels label) (Qac label \ U) U label *
            (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
              (fun x => R x * |Qam (singletonLabels label)
                (singletonTarget label target base)
                (fun y => G (Qah ((Qac label \ U).image label)
                  (litForcedTarget (Qac label \ U) label target base) y)) x|)
        else 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := Qbm label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hforce (U : Finset τ) (x : ι → Fin B) :
      R (Qah ((Qac label \ U).image label)
        (litForcedTarget (Qac label \ U) label target base) x) = R x := by
    apply hRdep
    intro i hi
    have hiT : i ∉ (Qac label \ U).image label := by
      intro hit
      obtain ⟨t, _, ht⟩ := mem_image.mp hit
      exact hi (mem_image.mpr ⟨t, mem_univ _, ht⟩)
    simp only [QaZ, hiT, ite_false]
  have hdelta (U : Finset τ) (x : ι → Fin B) :
      Qam (singletonLabels label) (singletonTarget label target base)
        (fun y => R (Qah ((Qac label \ U).image label)
          (litForcedTarget (Qac label \ U) label target base) y) *
          G (Qah ((Qac label \ U).image label)
            (litForcedTarget (Qac label \ U) label target base) y)) x =
      R x * Qam (singletonLabels label) (singletonTarget label target base)
        (fun y => G (Qah ((Qac label \ U).image label)
          (litForcedTarget (Qac label \ U) label target base) y)) x := by
    simp_rw [hforce]
    exact Qf6 _ _ hS _ x R _ hRdep
  have he : (fun x => R x * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x) =
      (fun x => (1 : ℝ) * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R x * G x)) := by
    funext x
    ring
  rw [he]
  apply (Qgv B p hp hpB label target base htarget
    1 (by norm_num) (fun x => R x * G x)).trans_eq
  apply sum_congr rfl
  intro U _
  split_ifs
  · simp only [one_mul, hdelta, abs_mul, abs_of_nonneg (hR _)]
  · rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QgA {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  have he := Qgx B p hp hpB label offset 1 (fun z => R z * G z)
  have hl : (fun z : ι → Fin B => R z * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  have hr : (fun z : ι → Fin B => R z * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  rw [hl, hr]
  exact he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaX {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] {A : Type*} [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ U ∈ (Qac label).powerset,
    if LitConsistent (Qac label \ U) label target then
      R x * |Qam (singletonLabels label)
        (singletonTarget label target base)
        (fun y => G (Qah ((Qac label \ U).image label)
          (litForcedTarget (Qac label \ U) label target base) y)) x|
    else 0
lemma QbX {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (hR : ∀ x, 0 ≤ R x) (x : ι → A) :
    0 ≤ QaX label target base R G x := by
  apply sum_nonneg
  intro U _
  split_ifs
  · exact mul_nonneg (hR x) (abs_nonneg _)
  · exact le_rfl
lemma Qdo {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1) (x : ι → A) :
    QaX label target base R G x ≤
      C * 2 ^ (Fintype.card τ + (singletonLabels label).card) := by
  have hi (U : Finset τ) :
      (if LitConsistent (Qac label \ U) label target then
        R x * |Qam (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (Qah ((Qac label \ U).image label)
            (litForcedTarget (Qac label \ U) label target base) y)) x|
      else 0) ≤ C * 2 ^ (singletonLabels label).card := by
    split_ifs
    · exact mul_le_mul (hRC x)
        (Qf4 _ _ _ (fun _ => hG _) x)
        (abs_nonneg _) hC
    · positivity
  calc
    _ ≤ ∑ _U ∈ (Qac label).powerset,
        C * 2 ^ (singletonLabels label).card := sum_le_sum (fun U _ => hi U)
    _ = ((Qac label).powerset.card : ℝ) *
        (C * 2 ^ (singletonLabels label).card) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card τ * (C * 2 ^ (singletonLabels label).card) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (card_le_univ _)
    _ = _ := by rw [pow_add]; ring
lemma Qdp {ι τ A : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base : ι → A)
    (R G : (ι → A) → ℝ) (x : ι → A)
    (hx : QaX label target base R G x ≠ 0) :
    ∃ U ∈ (Qac label).powerset,
      LitConsistent (Qac label \ U) label target ∧ R x ≠ 0 ∧
      Qam (singletonLabels label) (singletonTarget label target base)
        (fun y => G (Qah ((Qac label \ U).image label)
          (litForcedTarget (Qac label \ U) label target base) y)) x ≠ 0 := by
  by_contra hn
  apply hx
  apply sum_eq_zero
  intro U hU
  split_ifs with hL
  · by_cases hRx : R x = 0
    · rw [hRx, zero_mul]
    · have hd : Qam (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (Qah ((Qac label \ U).image label)
            (litForcedTarget (Qac label \ U) label target base) y)) x = 0 := by
        by_contra hd
        exact hn ⟨U, hU, hL, hRx, hd⟩
      rw [hd, abs_zero, mul_zero]
  · rfl
theorem Qgy {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
        (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
          (QaX label target base R G) := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  apply (Qgz B p hp hpB label target base
    htarget R G hR hRdep).trans
  calc
    _ ≤ ∑ U ∈ (Qac label).powerset,
        (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * μ.average
          (fun x => if LitConsistent (Qac label \ U) label target then
            R x * |Qam (singletonLabels label)
              (singletonTarget label target base)
              (fun y => G (Qah ((Qac label \ U).image label)
                (litForcedTarget (Qac label \ U) label target base) y)) x|
          else 0) := by
      apply sum_le_sum
      intro U hU
      split_ifs
      · apply mul_le_mul_of_nonneg_right
        · simpa only [inv_one, one_pow, mul_one] using
            Qeq label U (mem_powerset.mp hU) p 1
              (by norm_num) (fun i => by exact_mod_cast hp i)
        · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · simp only [FiniteLaw.average_const, mul_zero, le_refl]
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [QaX, FiniteLaw.average, mul_sum]
      rw [sum_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QcC {h J M R B : ℕ}
    (data : Qaw h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (t : Fin R × Fin J) : Fin B :=
  forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
    (Qad h (word.take t.1.val))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbd {h J M R B : ℕ}
    (data : Qaw h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) : ℝ :=
  (data.residueLaw B hB).average (fun x => weight x * (∏ t,
    ((if ((label t).val : ℤ) ∣ (x (label t)).val + Qad h (word.take t.1.val)
      then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
        Qbq data s B D word x)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnNatCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (a : Qav J R P × (Fin R → Q)) :
    Qav J R P × (Fin R → ℕ) :=
  (a.1, fun i => (a.2 i).val)
lemma QdD {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (Qav J R P) (Fin R → ℕ)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (Qav J R P) (Fin R → ℕ)) hab) i)
def columnStepCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : Qav J R P × (Fin R → Q)) :
    Fin R → SignedStep :=
  fun i => ⟨forward i, columnTuple a.1 i, (a.2 i).val⟩
lemma Qb1 {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : Qav J R P × (Fin R → Q)) :
    List.ofFn (columnStepCode forward a) =
      columnTupleWord a.1 forward (fun i => (a.2 i).val) := rfl
lemma QdH {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (columnStepCode (P := P) (Q := Q) forward) := by
  intro a b hab
  apply QdD
  apply QdI forward hprime hdisjoint
  exact congrArg List.ofFn hab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qas {R T n : ℕ} {P Q : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : Qaf R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ QaM p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, QaE p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (Qad h (main.take (d.2 j).val)) B y
lemma Qas.congr {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : WitnessRecord n R)
    (e : Qaf R T P Q) (main : List SignedStep) (p : ι → ℕ)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    Qas S d e main p B h s J supply x ↔
      Qas S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (QbO p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (QbO p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm
theorem Qd1 {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : Qaf R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hS : ∀ i ∈ S, p i ∈ Qae main)
    (hcover : ∀ q ∈ Qae e.decode, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (Qas S d e main p B h s J supply) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  have hnonneg : 0 ≤ ∏ i ∈ S, (p i : ℝ)⁻¹ := by positivity
  by_cases hw : e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
      (fun i => (d.1.2.2 i).val) h s J supply
  · rw [if_pos hw]
    by_cases hr : d.Realizes e main
    · have hc : ∀ q ∈ Qae (Qal main
          (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)),
          ∃ i, p i = q := by
        simpa only [← hr.2.1] using hcover
      have hb := Qgr n B h p hinj hp hpB S main
        (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val)
        (fun i => Qad h (main.take (d.2 i).val)) hS hc
      have hmono := μ.QbL
        (fun x (he : Qas S d e main p B h s J supply x) => he.2.2)
      apply (mul_le_mul_of_nonneg_left hmono hnonneg).trans
      simpa only [← hr.2.1, ← hr.2.2] using hb
    · have he : ∀ x, ¬Qas S d e main p B h s J supply x :=
        fun _ hx => hr hx.2.1
      simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
        sum_const_zero]
      exact e.weight_nonneg
  · rw [if_neg hw]
    have he : ∀ x, ¬Qas S d e main p B h s J supply x :=
      fun _ hx => hw hx.1
    simp only [FiniteLaw.probability, FiniteLaw.average, he, ite_false, mul_zero,
      sum_const_zero, le_refl]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgm {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : WitnessRecord n R) (e : Qaf R T P Q)
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hcover : ∀ q ∈ Qae e.decode, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ Qae main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (Qas (S main) d e main p B h s J supply)) ≤
      if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
        h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  let g (main : List SignedStep) :=
    (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      μ.probability (Qas (S main) d e main p B h s J supply)
  have hzero (main : List SignedStep) (hne : main ≠ e.decode.take d.1.1.val) : g main = 0 := by
    have hfalse : ∀ x, ¬Qas (S main) d e main p B h s J supply x := by
      intro x hx
      exact hne hx.2.1.1.symm
    simp only [g, FiniteLaw.probability, FiniteLaw.average, hfalse, ite_false,
      mul_zero, sum_const_zero]
  change ∑ main ∈ F, g main ≤ _
  by_cases hm : e.decode.take d.1.1.val ∈ F
  · rw [sum_eq_single_of_mem (e.decode.take d.1.1.val) hm (fun main _ hne => hzero main hne)]
    exact Qd1 (S _) d e _ p hinj B h s J supply hp hpB (hS _ hm) hcover
  · rw [sum_eq_zero (fun main hmain => hzero main (fun he => hm (he ▸ hmain)))]
    split_ifs
    · exact e.weight_nonneg
    · exact le_refl 0
theorem QeH {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ Qae main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (fun x => ∃ d : WitnessRecord n R, ∃ e : Qaf R T P Q,
          Qas (S main) d e main p B h s J supply x)) ≤
      ∑ d : WitnessRecord n R, ∑ e : Qaf R T P Q,
        if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
          h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ d : WitnessRecord n R, ∑ e : Qaf R T P Q,
        (∏ i ∈ S main, (p i : ℝ)⁻¹) *
          μ.probability (Qas (S main) d e main p B h s J supply) := by
      apply sum_le_sum
      intro main _
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
      apply (μ.QbK _).trans
      exact sum_le_sum (fun d _ => μ.QbK _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      exact Qgm d e F S p hinj B h s J supply hp hpB
        (fun q hq => hcover q (e.divisor_support_subset hP hQ hq)) hS
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem FiniteLaw.Qc7 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (f : A → ℝ) (E : A → Prop) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (hsupport : ∀ x, f x ≠ 0 → E x) :
    μ.average (fun x => |f x|) ≤ C * μ.probability E := by
  calc
    _ ≤ μ.average (fun x => (if E x then 1 else 0) * C) := by
      apply μ.average_mono
      intro x
      by_cases hx : E x
      · simpa only [if_pos hx, one_mul] using hf x
      · have hz : f x = 0 := by by_contra hn; exact hx (hsupport x hn)
        simp only [hz, abs_zero, if_neg hx, zero_mul, le_refl]
    _ = C * μ.probability E := by rw [μ.Qc9]; exact mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeG {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ Qae main) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).probability
        (fun x => ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
          ∃ e : Qaf R.val (T R.val) P Q,
            Qas (S main) d e main p B h s J supply x)) ≤
      ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : Qaf R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  calc
    _ ≤ ∑ main ∈ F, ∑ R : Fin (D + 1),
        (∏ i ∈ S main, (p i : ℝ)⁻¹) * μ.probability
          (fun x => ∃ d : WitnessRecord n R.val, ∃ e : Qaf R.val (T R.val) P Q,
            Qas (S main) d e main p B h s J supply x) := by
      apply sum_le_sum
      intro main _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (μ.QbK _)
        (prod_nonneg (fun _ _ => by positivity))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro R _
      exact QeH F S p hinj B h s J supply hp hpB hP hQ hcover hS
theorem QgC {D n : ℕ} (T : ℕ → ℕ) {P Q : Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (List SignedStep)) (S : List SignedStep → Finset ι) (p : ι → ℕ) (hinj : Function.Injective p)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (hS : ∀ main ∈ F, ∀ i ∈ S main, p i ∈ Qae main)
    (f : List SignedStep → (ι → Fin B) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ main ∈ F, ∀ x, |f main x| ≤ C)
    (hsupport : ∀ main ∈ F, ∀ x, f main x ≠ 0 →
      ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
        ∃ e : Qaf R.val (T R.val) P Q,
          Qas (S main) d e main p B h s J supply x) :
    (∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
        (fun x => |f main x|)) ≤
      C * ∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        ∑ e : Qaf R.val (T R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  let E (main : List SignedStep) (x : ι → Fin B) :=
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : Qaf R.val (T R.val) P Q, Qas (S main) d e main p B h s J supply x
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
        (C * μ.probability (E main)) := by
      apply sum_le_sum
      intro main hm
      exact mul_le_mul_of_nonneg_left
        (μ.Qc7 (f main) (E main) C (hf main hm) (hsupport main hm))
        (prod_nonneg (fun _ _ => by positivity))
    _ = C * ∑ main ∈ F, (∏ i ∈ S main, (p i : ℝ)⁻¹) *
        μ.probability (E main) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro main _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (QeG T F S p hinj B h s J supply hp hpB hP hQ hcover hS) hC
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdv {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι] {D n : ℕ} (slots : ℕ → ℕ)
    (P Q : Finset ℕ) (F : Finset (List SignedStep))
    (p : ι → ℕ) (hinj : Function.Injective p) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R G : List SignedStep → (ι → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < p (label main t))
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hG : ∀ main ∈ F, ∀ x, |G main x| ≤ 1)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ K)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hS : ∀ main ∈ F, ∀ i ∈ univ.image (label main), p i ∈ Qae main)
    (hsupport : ∀ main ∈ F, ∀ x,
      QaX (label main) (target main) base (R main) (G main) x ≠ 0 →
      ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
        ∃ e : Qaf r.val (slots r.val) P Q,
          Qas (univ.image (label main)) d e main p B h s J supply x) :
    (∑ main ∈ F,
      |(FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (p (label main t) : ℝ)⁻¹)) * G main x)|) ≤
      K * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : Qaf r.val (slots r.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0 := by
  let μ := FiniteLaw.independent (fun i => Qaj B (p i) (hp i) (hpB i))
  let envelope (main : List SignedStep) :=
    QaX (label main) (target main) base (R main) (G main)
  calc
    _ ≤ ∑ main ∈ F, (∏ i ∈ univ.image (label main), (p i : ℝ)⁻¹) *
        μ.average (fun x => |envelope main x|) := by
      apply sum_le_sum
      intro main hm
      have hb := Qgy B p hp hpB (label main)
        (target main) base (htarget main hm) (R main) (G main) (hR main hm) (hRdep main hm)
      have he : (fun x => |envelope main x|) = envelope main := by
        funext x
        exact abs_of_nonneg (QbX _ _ _ _ _ (hR main hm) x)
      rw [he]
      exact hb
    _ ≤ _ := by
      apply QgC slots F
        (fun main => univ.image (label main)) p hinj B h s J supply hp hpB hP hQ
        hcover hS envelope K hK _ hsupport
      intro main hm x
      rw [abs_of_nonneg (QbX _ _ _ _ _ (hR main hm) x)]
      exact (Qdo (label main) (target main) base (R main) (G main)
        (C main) (hC main hm) (hRC main hm) (hG main hm) x).trans (hcost main hm)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qga {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a x : ι → Fin B)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (QaC h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ Qae (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hretain : QaM p V h B main x)
    (hmainvalid : ∀ t ∈ main, QaR P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → QaR P Q J M t)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : Qam S a
      (QaA (fun w z => decide (QaE p h (word w)
        (Qad h (main.take (attachment w))) B z))) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : Qaf R.val (R.val * (J + M)) P Q,
        Qas V d e main p B h s J supply x := by
  have hsq (w) (t) (ht : t ∈ word w) := (hwordvalid w t ht).1
  obtain ⟨index, _hindex, hnum, y, hy, htests⟩ :=
    Qgb S p hprime hinj B h s J n supply main word
      attachment a x hatt hminimal hlen hsq hdivsq hcard hsupport hpad hcover
      position hmain hnonzero hn
  let v := Qal main (fun i => word (index i))
  have hvlen : v.length ≤ D :=
    (QfG main (fun i => word (index i)) s
      (fun i => hlen (index i))).trans hD
  have hvalid (t) (ht : t ∈ v) : QaR P Q J M t := by
    rcases (Qci main (fun i => word (index i)) t).mp ht with
      ht | ⟨i, hi⟩
    · exact hmainvalid t ht
    · exact hwordvalid (index i) t hi
  have hslots : Fintype.card (ActualPrimeSlot v.get) ≤ v.length * (J + M) := by
    exact QfH main (fun i => word (index i)) J M
      (fun t ht => ⟨(hmainvalid t ht).2.2.1, (hmainvalid t ht).2.2.2.1⟩)
      (fun i t ht => ⟨(hwordvalid (index i) t ht).2.2.1,
        (hwordvalid (index i) t ht).2.2.2.1⟩)
  have hdisjoint (t) (ht : t ∈ v) (u) (hu : u ∈ v) :
      Disjoint t.tuple.primeFactors u.padding.primeFactors :=
    hPQ.mono (hvalid t ht).2.2.2.2.1 (hvalid u hu).2.2.2.2.2
  obtain ⟨d, e, he, hdecode, hem, hew, hea, heweight⟩ :=
    Qc3 main (fun i => word (index i))
      (fun i => attachment (index i)) (fun i => hatt (index i)) P Q (v.length * (J + M))
      h s J supply p hnum hslots (fun t ht => (hvalid t ht).1)
      (fun t ht => (hvalid t ht).2.1) (fun t ht => (hvalid t ht).2.2.2.2.1)
      (fun t ht => (hvalid t ht).2.2.2.2.2) hdisjoint hP
  refine ⟨⟨v.length, Nat.lt_succ_of_le hvlen⟩, d, e, he, ⟨hem, ?_, heweight⟩, hretain, y, ?_, ?_⟩
  · rw [hdecode]
    congr 1
    funext i
    simpa only [hdecode] using (hew i).symm
  · intro i hi
    exact hy i (fun his => hi (hSV his))
  · intro i
    rw [hew i, hea i]
    exact htests i
theorem Qen {ι W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (S : Finset ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (a b x : ι → Fin B) (lit : Finset ι) (hSlit : Disjoint S lit)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (QaC h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ S, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ Qae (word w) → ∃ i, p i = q)
    (position : S → ℕ)
    (hmain : ∀ i : S, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (V : Finset ι) (hSV : S ⊆ V) (hlitV : lit ⊆ V)
    (hretain : QaM p V h B main x)
    (hmainvalid : ∀ t ∈ main, QaR P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → QaR P Q J M t)
    (hP : ∀ p ∈ P, p.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hnonzero : Qam S a
      (fun z => QaA (fun w y => decide (QaE p h (word w)
        (Qad h (main.take (attachment w))) B y)) (Qah lit b z)) x ≠ 0)
    (hn : n * (s * J) < S.card) :
    ∃ R : Fin (D + 1), ∃ d : WitnessRecord n R.val,
      ∃ e : Qaf R.val (R.val * (J + M)) P Q,
        Qas V d e main p B h s J supply x := by
  let F : (ι → Fin B) → ℝ := QaA (fun w z => decide
    (QaE p h (word w)
      (Qad h (main.take (attachment w))) B z))
  have hnz : Qam S a F (Qah lit b x) ≠ 0 := by
    rw [← Qf5 S lit hSlit a b x F]
    exact hnonzero
  have hsame : ∀ i, i ∉ V → Qah lit b x i = x i := by
    intro i hi
    have hilit : i ∉ lit := fun hilit => hi (hlitV hilit)
    simp only [QaZ, hilit, ite_false]
  have hretain' : QaM p V h B main (Qah lit b x) :=
    (QbO p V h B main _ x hsame).mpr hretain
  obtain ⟨R, d, e, he⟩ := Qga S p hprime hinj
    B h s J n M D P Q supply main word attachment a (Qah lit b x)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain V hSV hretain'
    hmainvalid hwordvalid hP hPQ hD hnz hn
  exact ⟨R, d, e, (Qas.congr V d e main p B h s J supply
    (Qah lit b x) x hsame).mp he⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgh {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (label : τ → ι) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (B h s J n M D : ℕ)
    (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (main : List SignedStep) (word : W → List SignedStep) (attachment : W → ℕ)
    (target : τ → Fin B) (base x : ι → Fin B) (R : (ι → Fin B) → ℝ)
    (hatt : ∀ w, attachment w ≤ main.length)
    (hminimal : ∀ w, MinimalWord (QaC h s supply) (word w))
    (hlen : ∀ w, (word w).length ≤ s)
    (hdivsq : ∀ w t, t ∈ word w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ w t, t ∈ word w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ w q j, TuplePrimeAt (word w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word w, ¬q ∣ t.padding)
    (hpad : ∀ i ∈ singletonLabels label, ∀ w t, t ∈ word w → ¬p i ∣ t.padding)
    (hcover : ∀ w q, q ∈ Qae (word w) → ∃ i, p i = q)
    (position : singletonLabels label → ℕ)
    (hmain : ∀ i : singletonLabels label, ∀ v, TuplePrimeAt main (p i) v → v = position i)
    (hretain : R x ≠ 0 → QaM p (univ.image label) h B main x)
    (hmainvalid : ∀ t ∈ main, QaR P Q J M t)
    (hwordvalid : ∀ w t, t ∈ word w → QaR P Q J M t)
    (hP : ∀ q ∈ P, q.Prime) (hPQ : Disjoint P Q)
    (hD : main.length + n * s ≤ D)
    (hn : n * (s * J) < (singletonLabels label).card)
    (hne : QaX label target base R
      (QaA (fun w z => decide (QaE p h (word w)
        (Qad h (main.take (attachment w))) B z))) x ≠ 0) :
    ∃ r : Fin (D + 1), ∃ d : WitnessRecord n r.val,
      ∃ e : Qaf r.val (r.val * (J + M)) P Q,
        Qas (univ.image label) d e main p B h s J supply x := by
  obtain ⟨U, _hU, _hL, hRx, hd⟩ := Qdp label target base R _ x hne
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := Qbm label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hlit : (Qac label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  exact Qen (singletonLabels label) p hprime hinj
    B h s J n M D P Q supply main word attachment (singletonTarget label target base)
    (litForcedTarget (Qac label \ U) label target base) x
    ((Qac label \ U).image label) (Qcz label U)
    hatt hminimal hlen hdivsq hcard hsupport hpad hcover position hmain
    (univ.image label) hS hlit (hretain hRx) hmainvalid hwordvalid hP hPQ hD hd hn
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgg {ι τ W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype W] [DecidableEq W]
    (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (B h s J n M D : ℕ) (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ι) (target : List SignedStep → τ → Fin B)
    (base : ι → Fin B) (R : List SignedStep → (ι → Fin B) → ℝ)
    (word : List SignedStep → W → List SignedStep)
    (attachment : List SignedStep → W → ℕ)
    (C : List SignedStep → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpB : ∀ i, p i ≤ B) (hP : ∀ q ∈ P, q.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (hPQ : Disjoint P Q) (hcover : ∀ q ∈ P ∪ Q, ∃ i, p i = q)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < p (label main t))
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ K)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hS : ∀ main ∈ F, ∀ i ∈ univ.image (label main), p i ∈ Qae main)
    (hatt : ∀ main ∈ F, ∀ w, attachment main w ≤ main.length)
    (hminimal : ∀ main ∈ F, ∀ w,
      MinimalWord (QaC h s supply) (word main w))
    (hlen : ∀ main ∈ F, ∀ w, (word main w).length ≤ s)
    (hdivsq : ∀ main ∈ F, ∀ w t, t ∈ word main w → Squarefree (t.padding * t.tuple))
    (hcard : ∀ main ∈ F, ∀ w t, t ∈ word main w → t.tuple.primeFactors.card = J)
    (hsupport : ∀ main ∈ F, ∀ w q j, TuplePrimeAt (word main w) q j →
      ¬q ∣ h ∧ ∀ t ∈ word main w, ¬q ∣ t.padding)
    (hpad : ∀ main ∈ F, ∀ i ∈ singletonLabels (label main), ∀ w t,
      t ∈ word main w → ¬p i ∣ t.padding)
    (hwordcover : ∀ main ∈ F, ∀ w q,
      q ∈ Qae (word main w) → ∃ i, p i = q)
    (position : ∀ main, singletonLabels (label main) → ℕ)
    (hmain : ∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
      TuplePrimeAt main (p i) v → v = position main i)
    (hretain : ∀ main ∈ F, ∀ x,
      R main x ≠ 0 → QaM p (univ.image (label main)) h B main x)
    (hmainvalid : ∀ main ∈ F, ∀ t ∈ main, QaR P Q J M t)
    (hwordvalid : ∀ main ∈ F, ∀ w t, t ∈ word main w → QaR P Q J M t)
    (hD : ∀ main ∈ F, main.length + n * s ≤ D)
    (hn : ∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) :
    (∑ main ∈ F,
      |(FiniteLaw.independent (fun i => Qaj B (p i) (hprime i).pos (hpB i))).average
        (fun x => R main x * (∏ t,
          ((if x (label main t) = target main t then (1 : ℝ) else 0) -
            (p (label main t) : ℝ)⁻¹)) *
          QaA (fun w z => decide (QaE p h (word main w)
            (Qad h (main.take (attachment main w))) B z)) x)|) ≤
      K * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : Qaf r.val (r.val * (J + M)) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0 := by
  apply Qdv (fun r => r * (J + M)) P Q F p hinj B h s J supply
    (fun i => (hprime i).pos) hpB hP hQ hcover label target base R _ C K hK
    htarget hR hRC hC (fun _ _ x => QgF _ x) hcost hRdep hS
  intro main hm x hx
  exact Qgh (label main) p hprime hinj B h s J n M D
    P Q supply main (word main) (attachment main) (target main) base x (R main)
    (hatt main hm) (hminimal main hm) (hlen main hm) (hdivsq main hm) (hcard main hm)
    (hsupport main hm) (hpad main hm) (hwordcover main hm) (position main) (hmain main hm)
    (hretain main hm x) (hmainvalid main hm) (hwordvalid main hm) hP hPQ (hD main hm)
    (hn main hm) hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfy {h J M : ℕ} {τ : Type*} [Fintype τ]
    (data : Qaw h J M) (B s n D : ℕ)
    (F : Finset (List SignedStep))
    (label : List SignedStep → τ → ↥(data.P ∪ data.Q))
    (target : List SignedStep → τ → Fin B) (base : ↥(data.P ∪ data.Q) → Fin B)
    (R : List SignedStep → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (C : List SignedStep → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (htarget : ∀ main ∈ F, ∀ t, (target main t).val < (label main t).val)
    (hR : ∀ main ∈ F, ∀ x, 0 ≤ R main x)
    (hRC : ∀ main ∈ F, ∀ x, R main x ≤ C main)
    (hC : ∀ main ∈ F, 0 ≤ C main)
    (hcost : ∀ main ∈ F,
      C main * 2 ^ (Fintype.card τ + (singletonLabels (label main)).card) ≤ A)
    (hRdep : ∀ main ∈ F, ∀ x y,
      (∀ i, i ∉ univ.image (label main) → x i = y i) → R main x = R main y)
    (hseen : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ Qae main)
    (hlabelP : ∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ data.P)
    (hmainpairs : ∀ main ∈ F, ∀ t ∈ main, (t.tuple, t.padding) ∈ data.pairs)
    (htupleCover : ∀ main ∈ F, ∀ (k : Fin main.length) (i : ↥(data.P ∪ data.Q)),
      i.val ∈ (main.get k).tuple.primeFactors → i ∈ univ.image (label main))
    (position : ∀ main, singletonLabels (label main) → ℕ)
    (hposition : ∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
      TuplePrimeAt main i.val v → v = position main i)
    (hD : ∀ main ∈ F, main.length + n * s ≤ D)
    (hn : ∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) :
    (∑ main ∈ F,
      |(data.residueLaw B hB).average (fun x =>
        QaH (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (R main) x *
        (∏ t, ((if x (label main t) = target main t then (1 : ℝ) else 0) -
          ((label main t).val : ℝ)⁻¹)) * Qbq data s B D main x)|) ≤
      A * ∑ r : Fin (D + 1), ∑ d : WitnessRecord n r.val,
        ∑ e : Qaf r.val (r.val * (J + M)) data.P data.Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
            (fun i => (d.1.2.2 i).val) h s J (fun d q => (d, q) ∈ data.pairs)
          then e.weight else 0 := by
  let p : ↥(data.P ∪ data.Q) → ℕ := Subtype.val
  let R' (main : List SignedStep) := QaH p h B main (R main)
  let word (_main : List SignedStep) (a : Fin (D + 1) × QaQ data.pairs h s) :=
    decodeStepWord a.2.val
  let attachment (main : List SignedStep) (a : Fin (D + 1) × QaQ data.pairs h s) :=
    min a.1.val main.length
  have hsingle (main : List SignedStep) (hm : main ∈ F)
      (i : ↥(data.P ∪ data.Q)) (hi : i ∈ singletonLabels (label main)) : i.val ∈ data.P := by
    obtain ⟨t, ht⟩ := Qbm (label main) ⟨i, hi⟩
    exact hlabelP main hm i (mem_image.mpr ⟨t, mem_univ _, ht⟩)
  apply Qgg p data.prime Subtype.val_injective B h s J n M D
    data.P data.Q (fun d q => (d, q) ∈ data.pairs) F label target base R' word attachment C A hA
    (fun i => hB i.val i.property) data.primeP data.primeQ data.disjoint
    (fun q hq => ⟨⟨q, hq⟩, rfl⟩) htarget
    (fun main hm => Qe6 p h B main (R main) (hR main hm))
    (fun main hm => Qe5 p h B main (R main) (C main)
      (hC main hm) (hRC main hm)) hC hcost ?_ hseen
    (fun _ _ a => Nat.min_le_right a.1.val _) (fun _ _ a => a.2.property)
    (fun _ _ a => a.2.property.1.2.1)
    (fun _ _ a => data.Qdn s a.2)
    (fun _ _ a => data.Qdm s a.2)
    (fun _ _ a => data.Qdl s a.2)
    (fun main hm i hi a => data.Qdk s a.2 i.val (hsingle main hm i hi))
    (fun _ _ a q hq => ⟨⟨q, data.support_subset s a.2 hq⟩, rfl⟩)
    position hposition ?_ ?_ (fun _ _ a => data.Qdj s a.2) hD hn
  · intro main hm x y hxy
    apply Qe4 p (univ.image (label main)) h B main (R main)
      _ (hRdep main hm) x y hxy
    intro k i hi his
    have hq := data.padding_pool _ (hmainpairs main hm _ (List.get_mem main k)) hi
    exact disjoint_left.mp data.disjoint (hlabelP main hm i his) hq
  · intro main hm x hx
    exact Qe7 p (univ.image (label main)) h B main (R main) x
      (fun t ht => (data.padding_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (fun t ht => (data.tuple_squarefree _ (hmainpairs main hm t ht)).ne_zero)
      (htupleCover main hm) hx
  · intro main hm t ht
    have ht' := hmainpairs main hm t ht
    exact ⟨data.tuple_squarefree _ ht', data.padding_squarefree _ ht',
      (data.tuple_card _ ht').le, data.padding_card _ ht', data.tuple_pool _ ht',
      data.padding_pool _ ht'⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qaf.Witnesses.length_pos {R T n mainLength h s J : ℕ}
    {P Q : Finset ℕ} {start len : Fin n → ℕ} {supply : ℕ → ℕ → Prop}
    {e : Qaf R T P Q}
    (he : e.Witnesses n mainLength start len h s J supply) (hn : 0 < n) : 0 < R := by
  obtain ⟨_, _, _, _, _, _, _, hminimal, _⟩ := he.2.2
  have hl := (hminimal ⟨0, hn⟩).1.1
  have ht := List.length_take_le' (len ⟨0, hn⟩) (e.decode.drop (start ⟨0, hn⟩))
  have hd : (e.decode.drop (start ⟨0, hn⟩)).length ≤ e.decode.length := by
    rw [List.length_drop]
    exact Nat.sub_le _ _
  have heLen : e.decode.length = R := e.2.1.Qbc _
  have hR : 3 ≤ R := hl.trans (ht.trans (hd.trans_eq heLen))
  omega
lemma QgJ (D : ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hD : (D : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Fin (D + 1)) : ℝ) ≤ Real.exp (2 * L * (Real.log L) ^ 2) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
      Real.exp_add, Real.exp_log hLp]
    ring
  calc
    _ = (D : ℝ) + 1 := by simp
    _ ≤ L ^ (2 : ℕ) := hD
    _ = Real.exp (2 * Real.log L) := he.symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log L))
      nlinarith
theorem Qd4 (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (D n K M h s J H B : ℕ) (slots : ℕ → ℕ)
      (P Q : Finset ℕ) (supply : ℕ → ℕ → Prop) (W : ℝ),
      (D : ℝ) ≤ 4 * L → D ≤ M →
      (∀ R ≤ D, (slots R : ℝ) ≤ C * R * Real.log L) →
      (∀ R ≤ D, (slots R : ℝ) + 1 ≤ L ^ (2 : ℕ)) →
      (D : ℝ) + 1 ≤ L ^ (2 : ℕ) → (∀ R ≤ D, slots R ≤ M + 1) →
      0 < n → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, p.Prime) → 1 ≤ Qab P →
      Qab P ≤ L ^ (2 : ℕ) → Qab Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ p) → (∀ p ∈ P, p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ R : Fin (D + 1), ∑ d : WitnessRecord n R.val,
        W * (∑ e : Qaf R.val (slots R.val) P Q,
          if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
            h s J supply then e.weight else 0)) ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qd3 C (Cw + 2) hC (by positivity)]
      with L hL hlog hdecay
  intro D n K M h s J H B slots P Q supply W
    hD hDM hslots hslotpoly hDp hslotM hn hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  let W' := W * (Fintype.card (Fin (D + 1)) : ℝ)
  have hW' : W' ≤ Real.exp ((Cw + 2) * L * (Real.log L) ^ 2) := by
    calc
      W' ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * L * (Real.log L) ^ 2) :=
        mul_le_mul hWup (QgJ D L hL hlog hDp)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply QcB
  intro r
  have hrD : r.val ≤ D := by omega
  by_cases hr : 0 < r.val
  · have hrL : (r.val : ℝ) ≤ 4 * L :=
      (by exact_mod_cast hrD : (r.val : ℝ) ≤ D).trans hD
    have hrp : (r.val : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
      have hh : (r.val : ℝ) ≤ D := by exact_mod_cast hrD
      linarith
    have hb := hdecay r.val (slots r.val) n K M h s J H B P Q supply W'
      hr hrL (hrD.trans hDM) (hslots _ hrD) (hslotpoly _ hrD) hrp
      (hslotM _ hrD) hnM hnL hM hsize hKlo hKhi hP hV hPup hQup
      hB hBexp hlo hhi hH (by dsimp [W']; positivity) hW'
    calc
      _ = ∑ d : WitnessRecord n r.val, W' *
          (∑ e : Qaf r.val (slots r.val) P Q,
            if e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
                (fun i => (d.1.2.2 i).val) h s J supply then e.weight else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        dsimp only [W']
        ring
      _ ≤ _ := hb
  · have he (d : WitnessRecord n r.val) (e : Qaf r.val (slots r.val) P Q) :
        ¬e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val)
          (fun i => (d.1.2.2 i).val) h s J supply := fun he => hr (he.length_pos hn)
    simp only [he, ite_false, sum_const_zero, mul_zero]
    exact (Real.exp_pos _).le
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
def Qa3 (D J M n : ℕ) : ℕ := D * (J + M) + D + n
lemma QgK (D J M n r : ℕ) (hr : r ≤ D) :
    r * (J + M) ≤ Qa3 D J M n := by
  exact (Nat.mul_le_mul_right (J + M) hr).trans (by unfold Qa3; omega)
lemma Qed (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ D J M n : ℕ,
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (n : ℝ) ≤ 4 * L → (Qa3 D J M n : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (16 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (64 : ℝ), hsmall] with L hL hlog
  intro D J M n hD hJM hn
  have hLp : 0 < L := by linarith
  have hlogpos : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hlogpos, Real.norm_eq_abs,
    Real.rpow_one, abs_of_pos hLp] at hlog
  have hbudget : C * Real.log L ≤ L / 16 := by
    have hh : 16 * (C + 1) * Real.log L ≤ L := by
      have ht := hlog
      rw [one_div, inv_mul_eq_div] at ht
      simpa only [mul_comm] using
        (le_div_iff₀ (show 0 < 16 * (C + 1) by positivity)).mp ht
    nlinarith
  have hslots : (D : ℝ) * ((J + M : ℕ) : ℝ) ≤ L ^ (2 : ℕ) / 4 := by
    have hj : ((J + M : ℕ) : ℝ) ≤ L / 16 := hJM.trans hbudget
    have hm := mul_le_mul hD hj (Nat.cast_nonneg _) (by positivity : 0 ≤ 4 * L)
    nlinarith
  unfold Qa3
  push_cast
  push_cast at hslots
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qd9 (Cs Cw : ℝ) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : Qaw h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (List SignedStep))
      (label : List SignedStep → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : List SignedStep → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : List SignedStep → ℝ) (A : ℝ),
      0 ≤ A →
      (∀ main ∈ F, 0 ≤ cap main) →
      (∀ main ∈ F, ∀ x, 0 ≤ weight main x) →
      (∀ main ∈ F, ∀ x, weight main x ≤ cap main) →
      (∀ main ∈ F, cap main * 2 ^ (R * J + (singletonLabels (label main)).card) ≤ A) →
      (∀ main ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label main) → x i = y i) →
        weight main x = weight main y) →
      (∀ main ∈ F, ∀ x, weight main x ≠ 0 → QaV
        (fun p : ↥(data.P ∪ data.Q) => p.val) h B main x) →
      (∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ Qae main) →
      (∀ main ∈ F, ∀ i ∈ univ.image (label main), i.val ∈ data.P) →
      (∀ main ∈ F, ∀ t ∈ main, (t.tuple, t.padding) ∈ data.pairs) →
      (∀ main ∈ F, ∀ (k : Fin main.length) (i : ↥(data.P ∪ data.Q)),
        i.val ∈ (main.get k).tuple.primeFactors → i ∈ univ.image (label main)) →
      (∀ main ∈ F, ∀ i : singletonLabels (label main), ∀ v,
        TuplePrimeAt main i.val v → v = (QaS (label main) i).1.val) →
      (∀ main ∈ F, main.length + n * s ≤ D) →
      (∀ main ∈ F, n * (s * J) < (singletonLabels (label main)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ Qab data.P →
      Qab data.P ≤ L ^ (2 : ℕ) → Qab data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ main ∈ F, |Qbd data hB s D main (label main) (weight main)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [Qd4 Cs Cw hCs hCw,
    Qed Cs hCs] with L hdecay hbudgetScale
  intro h J M R B s n D K H Y data hB F label base weight cap A hA hcap hw hwcap hcost
    hdep hpadding hseen hlabelP hpairs hcover hposition hD hn hDL hJM
    hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  let N := Qa3 D J M n
  have hbudget := hbudgetScale D J M n hDL hJM hnL
  have hDN : D ≤ N := by dsimp [N, Qa3]; omega
  have hnN : n ≤ N := by dsimp [N, Qa3]; omega
  have hslotsN (r : ℕ) (hr : r ≤ D) : r * (J + M) ≤ N :=
    QgK D J M n r hr
  have hslots (r : ℕ) (_hr : r ≤ D) : ((r * (J + M) : ℕ) : ℝ) ≤ Cs * r * Real.log L := by
    have he := mul_le_mul_of_nonneg_left hJM (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    push_cast at he ⊢
    nlinarith
  have hmasked (main : List SignedStep) (hm : main ∈ F) (x : ↥(data.P ∪ data.Q) → Fin B) :
      QaH (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (weight main) x =
        weight main x := by
    by_cases hx : weight main x = 0
    · simp [QaH, hx]
    · simp [QaH, hpadding main hm x hx]
  have hc := Qfy data B s n D F label
    (fun main => QcC data hB main (label main)) base weight cap A hA hB
    (fun main _ t => Qem B (label main t).val (data.prime _).pos
      (hB _ (label main t).property) (Qad h (main.take t.1.val)))
    hw hwcap hcap (by simpa only [Fintype.card_prod, Fintype.card_fin] using hcost)
    hdep hseen hlabelP hpairs hcover (fun main i => (QaS (label main) i).1.val)
    hposition hD hn
  have hslotpoly (r : ℕ) (hr : r ≤ D) : ((r * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have he : ((r * (J + M) : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hslotsN r hr) 1
    exact he.trans hbudget
  have hDpoly : (D : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have he : (D : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hDN 1
    exact he.trans hbudget
  have hb := hdecay D n K N h s J H Y (fun r => r * (J + M)) data.P data.Q
    (fun d q => (d, q) ∈ data.pairs) A hDL hDN hslots hslotpoly hDpoly
    (fun r hr => (hslotsN r hr).trans (Nat.le_succ _)) hnpos
    (hnN.trans (Nat.le_succ _)) hnL hbudget hKn hKlo hKhi data.primeP hmass hPmass hQmass
    hYpos hYexp hlo hhi hH hA hAexp
  have hleft : (∑ main ∈ F, |Qbd data hB s D main (label main) (weight main)|) =
      ∑ main ∈ F, |(data.residueLaw B hB).average (fun x =>
        QaH (fun p : ↥(data.P ∪ data.Q) => p.val) h B main (weight main) x *
        (∏ t, ((if x (label main t) = QcC data hB main (label main) t
          then (1 : ℝ) else 0) - ((label main t).val : ℝ)⁻¹)) *
        Qbq data s B D main x)| := by
    apply sum_congr rfl
    intro main hm
    unfold Qbd
    simp_rw [hmasked main hm]
    congr 1
    exact QgA B _ (fun p => (data.prime p).pos)
      (fun p => hB _ p.property) (label main)
      (fun t => Qad h (main.take t.1.val)) (weight main)
      (Qbq data s B D main)
  rw [hleft]
  apply hc.trans
  convert! hb using 1
  simp only [mul_sum]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma ofFn_step_get {R : ℕ} (step : Fin R → SignedStep) (k : Fin (List.ofFn step).length) :
    (List.ofFn step).get k = step ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩ := by
  change (List.ofFn step)[k.val] = _
  simp only [List.getElem_ofFn]
lemma QeT {h J M R : ℕ} (data : Qaw h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ k : Fin (List.ofFn step).length, ∀ p : ↥(data.P ∪ data.Q),
      p.val ∈ ((List.ofFn step).get k).tuple.primeFactors → p ∈ univ.image label := by
  intro k p hp
  rw [ofFn_step_get, hlabel] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(_, j), mem_univ _, Subtype.ext hj⟩
lemma QeU {h J M R : ℕ} (data : Qaw h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ data.P := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply data.tuple_pool _ (hpairs i)
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
lemma QeY {h J M R : ℕ} (data : Qaw h J M)
    (step : Fin R → SignedStep)
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs) :
    ∀ a ∈ List.ofFn step, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i
lemma QeV {h J M R : ℕ} (data : Qaw h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ Qae (List.ofFn step) := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply mem_biUnion.mpr
  refine ⟨step i, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  rw [Nat.primeFactors_mul (data.padding_squarefree _ (hpairs i)).ne_zero
    (data.tuple_squarefree _ (hpairs i)).ne_zero]
  apply mem_union_right
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
lemma QeW {h J M R : ℕ} (data : Qaw h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (c : singletonLabels label) (v : ℕ)
    (hv : TuplePrimeAt (List.ofFn step) c.val.val v) :
    v = (QaS label c).1.val := by
  have hvR : v < R := by simpa only [List.length_ofFn] using hv.index_lt
  let i : Fin R := ⟨v, hvR⟩
  have hd := ((QaT _ _ _ hv.index_lt).mp hv).2
  have hd' : c.val.val ∣ (step i).tuple := by
    simpa only [List.getElem_ofFn] using hd
  have hm : c.val.val ∈ (step i).tuple.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hv.1, hd', (data.tuple_squarefree _ (hpairs i)).ne_zero⟩
  rw [hlabel] at hm
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  have he : label (i, j) = c.val := Subtype.ext hj
  exact congrArg (fun t : Fin R × Fin J => t.1.val)
    (Qbz label c (i, j) he)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qd8 (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : Qaw h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Fin R → SignedStep) → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (A : ℝ),
      0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
      (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → QaV Subtype.val h B (List.ofFn w) x) →
      (∀ w ∈ F, ∀ i, ((w i).tuple, (w i).padding) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors = univ.image (fun j => (label w (i, j)).val)) →
      R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ Qab data.P →
      Qab data.P ≤ L ^ (2 : ℕ) → Qab data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ w ∈ F, |Qbd data hB s D (List.ofFn w) (label w) (weight w)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [Qd9 Cs Cw hCs hCw] with L hdecay
  intro h J M R B s n D K H Y data hB F label base weight cap A hA hcap hweight hwcap hcost
    hdep hpadding hpairs hlabel hD hn hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass
    hYpos hYexp hlo hhi hH hAexp
  have : Nonempty (Fin R → SignedStep) := ⟨fun _ => ⟨true, 1, 1⟩⟩
  let decode : List SignedStep → Fin R → SignedStep := Function.invFun List.ofFn
  have hdecode (w : Fin R → SignedStep) : decode (List.ofFn w) = w :=
    Function.leftInverse_invFun List.ofFn_injective w
  let E := F.image List.ofFn
  have hpull (w : List SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = List.ofFn v := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact ⟨v, hv, rfl⟩
  have hb := hdecay h J M R B s n D K H Y data hB E (fun w => label (decode w)) base
    (fun w => weight (decode w)) (fun w => cap (decode w)) A hA
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcost v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hdep v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hpadding v hv)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      QeV data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      QeU data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact QeY data v (hpairs v hv))
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using
      QeT data v (label v) (hlabel v hv))
    (by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := hpull w hw
      rw [hdecode]
      exact QeW data v (label v) (hpairs v hv) (hlabel v hv))
    (by intro w hw; obtain ⟨v,_,rfl⟩ := hpull w hw; simpa only [List.length_ofFn] using hD)
    (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hn v hv)
    hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  simpa only [E, sum_image (fun _ _ _ _ he => List.ofFn_injective he), hdecode] using hb
end TPC
end OAI
namespace OAI.TPC
open Finset Filter
open scoped Classical
theorem Qd7 (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : Qaw h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (forward : Fin R → Bool)
      (F : Finset (Qav J R P × (Fin R → Q)))
      (label : (Qav J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qav J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qav J R P × (Fin R → Q)) → ℝ) (A : ℝ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
      (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → QaV Subtype.val h B
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
      (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
      R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ Qab data.P →
      Qab data.P ≤ L ^ (2 : ℕ) → Qab data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ w ∈ F, |Qbd data hB s D
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [Qd8 Cs Cw hCs hCw] with L hdecay
  intro h J M R B s n D K H Y data hB P Q forward F label base weight cap A hprime hdisjoint
    hA hcap hweight hwcap hcost hdep hpadding hpairs hlabel hD hn hDL hJM hnpos hnL hKn
    hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
  by_cases hF : F.Nonempty
  · have : Nonempty (Qav J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnStepCode (P := P) (Q := Q) forward
    have hinj : Function.Injective encode := QdH forward hprime hdisjoint
    let decode := Function.invFun encode
    have hdecode (w : Qav J R P × (Fin R → Q)) : decode (encode w) = w :=
      Function.leftInverse_invFun hinj w
    let E := F.image encode
    have hpull (w : Fin R → SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = encode v := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨v, hv, rfl⟩
    have hb := hdecay h J M R B s n D K H Y data hB E (fun w => label (decode w)) base
      (fun w => weight (decode w)) (fun w => cap (decode w)) A hA
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcost v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hdep v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode, encode, Qb1] using hpadding v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact hpairs v hv)
      (by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := hpull w hw
        intro i
        change (columnTuple v.1 i).primeFactors = univ.image (fun j => (label (decode (encode v)) (i,j)).val)
        rw [hdecode, QdJ v.1 i hprime hdisjoint]
        congr 1
        funext j
        exact (hlabel v hv i j).symm)
      hD
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hn v hv)
      hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hYpos hYexp hlo hhi hH hAexp
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simpa only [hdecode, encode, Qb1] using hb
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le
end OAI.TPC
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  have esingle : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.single_bound_exists = (fun (Cs Cw L:ℝ) (limit:ℝ) =>
    ∀ (h J M R B s n D K H Y : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (forward : Fin R → Bool)
        (F : Finset (Qav J R P × (Fin R → Q)))
        (label : (Qav J R P × (Fin R → Q)) →
          Fin R × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qav J R P × (Fin R → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (Qav J R P × (Fin R → Q)) → ℝ) (A : ℝ),
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
        (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
        (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
        (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
        (∀ w ∈ F, ∀ x, weight w x ≠ 0 → QaV Subtype.val h B
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
        (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ dpairs) →
        (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
        R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
        (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
        0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
        L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
        1 ≤ Qab dP →
        Qab dP ≤ L ^ (2 : ℕ) → Qab dQ ≤ L ^ (2 : ℕ) →
        1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        (∑ w ∈ F, |Qbd (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qaw h J M) hB s D
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤ limit) := by
    funext Cs Cw L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.single_bound_exists Cs Cw L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qad) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QaN) rfl
      (@QaC) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@QaE) rfl
      (@QaA) rfl
      (@QaV) rfl
      (@Qab) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
  unfold OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
  rw [esingle]
  intro Cs Cw hCs hCw
  filter_upwards [Qd7 Cs Cw hCs hCw] with L hs h J M R B s n D K H Y dP dQ dpairs hprimeP hprimeQ hdis hexc hts hps htc hpc htp hpp
  exact hs h J M R B s n D K H Y (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qaw h J M)
