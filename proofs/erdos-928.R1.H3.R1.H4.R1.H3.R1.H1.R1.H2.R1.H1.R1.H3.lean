import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。
比较几何窗口上的周期积分、主弧和与分组后的素数质量。
-/
namespace OAI
namespace JD
open ArithmeticFunction Finset
noncomputable def xbm (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
noncomputable def xaf (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else
    if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
@[simp] theorem xdk (E : Finset ℕ) (z : ℝ) :
    xaf E z 1 = 1 := by simp [xaf]
theorem xdi (E : Finset ℕ) (z : ℝ) :
    (xaf E z).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xdk E z, fun {m n} hm hn _ => ?_⟩
  simp only [xaf, coe_mk, hm, hn, mul_ne_zero hm hn,
    ↓reduceIte, Nat.primeFactors_mul hm hn, union_subset_iff,
    cardFactors_mul hm hn, pow_add, ite_zero_mul_ite_zero]
noncomputable def xcV (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Disjoint n.primeFactors E then xbm z n else 0, by simp⟩
theorem xdl (E : Finset ℕ) (z : ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    xaf E z (p ^ k) = if p ∈ E then (-z) ^ k else 0 := by
  rw [xaf, coe_mk, if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk, hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xdz (z Y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, xbm z n
noncomputable def xal (z : ℝ) : ℝ :=
  (∏' p : {p : ℕ // p.Prime},
    (1 + z / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ z) / Real.Gamma z
namespace PI
def xdO : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∃ c : ℕ → ℝ, c 0 = xal z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
        |xdz z Y -
          Y * ∑ j ∈ range (H + 1), c j * (Real.log Y) ^ (z - 1 - j)| ≤
            C * Y * (Real.log Y) ^ (z - 2 - H)
def xai : Prop :=
  ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      Real.log (Real.log x) - M| ≤ C / Real.log x
def xao : Prop :=
  Tendsto (fun x : ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PI
end JD
end OAI

namespace OAI
namespace JD
open Filter Asymptotics
open scoped Topology
theorem xbf (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun B : ℝ => (Real.log B) ^ r / B ^ s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology BigOperators
noncomputable def xak (N y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xas (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)
theorem xaR (N : ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime := by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.two_le, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩
theorem xcz {N y : ℝ} (hy : 0 ≤ y) :
    xak N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xak, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hp⟩, hpy⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    rintro ⟨hpy', _⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN, hp⟩, hnot⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h), hp⟩
theorem xcA {N y : ℝ} (hy : 0 ≤ y) (hyN : y ≤ N) :
    (∑ p ∈ xak N y, 1 / (p : ℝ)) = xas N - xas y := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊ := by
    intro p hp
    obtain ⟨hpy, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN), hp⟩
  rw [xcz hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PI
end PI
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xcc {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xbz {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
noncomputable def xbr (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xdC (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xbe {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using h
  have hden : 0 < 1 - x := by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
theorem xcq {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    |Real.log (∏ i ∈ P, (1 - x i)) + ∑ i ∈ P, x i| ≤ 2 * ∑ i ∈ P, (x i) ^ 2 := by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]), ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P, |Real.log (1 - x i) + x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, 2 * (x i) ^ 2 := sum_le_sum fun i hi =>
      xbe (hx i hi).1 (hx i hi).2
    _ = _ := (mul_sum _ _ _).symm
theorem xcM (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ P, N < p) :
    |Real.log (∏ p ∈ P, (1 - z / (p : ℝ))) + z * ∑ p ∈ P, 1 / (p : ℝ)| ≤
      2 * z ^ 2 / (N : ℝ) := by
  have hx (p : ℕ) (hp : p ∈ P) : 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le, (div_le_iff₀ hp0).mpr (by linarith)⟩
  have h := xcq P (fun p => z / (p : ℝ)) hx
  have heq : (∑ p ∈ P, (z / (p : ℝ)) ^ 2) = z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow, mul_one_div]
  rw [heq] at h
  have hlin : (∑ p ∈ P, z / (p : ℝ)) = z * ∑ p ∈ P, 1 / (p : ℝ) := by
    simp only [mul_sum, mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2 * (z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := h
    _ ≤ 2 * (z ^ 2 * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xdC P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _ := by ring
theorem xcy {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∏ i ∈ P, (1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P, x i) := by
  have hpoint (i : ι) (hi : i ∈ P) : (1 - x i)⁻¹ ≤ Real.exp (2 * x i) := by
    have hpos : 0 < 1 - x i := by linarith [(hx i hi).2]
    have herr := xbe (hx i hi).1 (hx i hi).2
    have hlog : Real.log ((1 - x i)⁻¹) ≤ 2 * x i := by
      rw [Real.log_inv]
      have hmul := mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2 * x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P, Real.exp (2 * x i) := Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P, 2 * x i) := (Real.exp_sum P (fun i => 2 * x i)).symm
    _ = _ := by rw [← mul_sum]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xae (P : Finset ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ P, (1 - z / (p : ℝ))
theorem xcL
    (hM : PI.xai) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 2 ≤ X → X ≤ Y →
      |(∑ p ∈ xak Y X, 1 / (p : ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C / Real.log Y + C / Real.log X := by
  obtain ⟨M, C, hC, hbound⟩ := hM
  refine ⟨C, hC, fun X Y hX hXY => ?_⟩
  have hY : 2 ≤ Y := hX.trans hXY
  have h₁ : |xas X - Real.log (Real.log X) - M| ≤ C / Real.log X := by
    simpa [xas, xaR] using hbound X hX
  have h₂ : |xas Y - Real.log (Real.log Y) - M| ≤ C / Real.log Y := by
    simpa [xas, xaR] using hbound Y hY
  rw [xcA (by linarith) hXY]
  calc
    _ = |(xas Y - Real.log (Real.log Y) - M) -
        (xas X - Real.log (Real.log X) - M)| := by congr 1; ring
    _ ≤ |xas Y - Real.log (Real.log Y) - M| +
        |xas X - Real.log (Real.log X) - M| := abs_sub _ _
    _ ≤ _ := add_le_add h₂ h₁
theorem xcJ
    (hM : PI.xai) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Y z : ℝ), 2 ≤ N → (N : ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (xae (xak Y N) z) +
        z * Real.log (Real.log Y / Real.log N)| ≤
        2 * z ^ 2 / (N : ℝ) + z * (C / Real.log Y + C / Real.log N) := by
  obtain ⟨C, hC, hinterval⟩ := xcL hM
  refine ⟨C, hC, fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hP : ∀ p ∈ xak Y (N : ℝ), p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xak Y (N : ℝ), N < p := by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁ := xcM (xak Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂ := hinterval (N : ℝ) Y hNreal hNY
  have hlog : Real.log (Real.log Y / Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N) :=
    Real.log_div hlogY.ne' hlogN.ne'
  let S := ∑ p ∈ xak Y (N : ℝ), 1 / (p : ℝ)
  change |Real.log (xae (xak Y N) z) + z * Real.log (Real.log Y / Real.log N)| ≤ _
  calc
    _ = |(Real.log (xae (xak Y N) z) + z * S) +
        z * (Real.log (Real.log Y / Real.log N) - S)| := by congr 1; ring
    _ ≤ |Real.log (xae (xak Y N) z) + z * S| +
        |z * (Real.log (Real.log Y / Real.log N) - S)| := abs_add_le _ _
    _ ≤ 2 * z ^ 2 / (N : ℝ) + z * (C / Real.log Y + C / Real.log N) := by
      apply add_le_add h₁
      rw [abs_mul, abs_of_nonneg hz, abs_sub_comm, hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xcK
    (hM : PI.xai)
    (N : ℕ → ℕ) (Y : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (hY : Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop, (N B : ℝ) ≤ Y B)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => xae (xak (Y B) (N B)) z *
      (Real.log (Y B) / Real.log (N B)) ^ z) atTop (𝓝 1) := by
  obtain ⟨C, _, hbound⟩ := xcJ hM
  have hNreal : Tendsto (fun B => (N B : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim : Tendsto (fun B => 2 * z ^ 2 / (N B : ℝ) +
      z * (C / Real.log (Y B) + C / Real.log (N B))) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * z ^ 2) atTop (𝓝 (2 * z ^ 2))).div_atTop hNreal
    have h₂ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃ := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hNreal)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E := fun B => Real.log (xae (xak (Y B) (N B)) z) +
    z * Real.log (Real.log (Y B) / Real.log (N B))
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hNY] with B hNB hNYB
    simpa [E, Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq : (fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xae (xak (Y B) (N B)) z *
        (Real.log (Y B) / Real.log (N B)) ^ z) := by
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hNY] with B hNB hNYB
    have hN2 : (2 : ℝ) ≤ N B := by exact_mod_cast hNB
    have hlogN : 0 < Real.log (N B) := Real.log_pos (by linarith)
    have hlogY : 0 < Real.log (Y B) := Real.log_pos (by linarith)
    have hprod : 0 < xae (xak (Y B) (N B)) z := by
      apply prod_pos
      intro p hp
      have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hfrac : z / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add, Real.exp_log hprod,
      Real.rpow_def_of_pos (div_pos hlogY hlogN)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xar (z : ℝ) (p : ℕ) : ℝ :=
  (1 + z / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ z
noncomputable def xav (z : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then xar z n else 1
theorem xcC {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg, abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1 + x) - x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_neg, abs_of_nonneg hx, sub_neg_eq_add, sub_eq_add_neg, add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
theorem xdv {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) :
    0 < xar z p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h := div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h := (div_lt_one hp0).mpr hp1
    linarith
theorem xdu {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    |Real.log (xar z p)| ≤ 4 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : 0 < 1 - 1 / (p : ℝ) := by
    have h := (div_lt_one hp0).mpr hp1
    linarith
  have hadd : 0 < 1 + z / (p : ℝ) := by positivity
  have hfrac : z / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hrec : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have h₁ := xcC (div_nonneg hz hp0.le) hfrac
  have h₂ := xbe (by positivity : (0 : ℝ) ≤ 1 / p) hrec
  have heq : Real.log (xar z p) =
      (Real.log (1 + z / (p : ℝ)) - z / p) + z *
        (Real.log (1 - 1 / (p : ℝ)) + 1 / p) := by
    rw [xar, Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
      Real.log_rpow hsub]
    ring
  rw [heq]
  calc
    _ ≤ |Real.log (1 + z / (p : ℝ)) - z / p| +
        |z * (Real.log (1 - 1 / (p : ℝ)) + 1 / p)| := abs_add_le _ _
    _ ≤ 2 * (z / (p : ℝ)) ^ 2 + z * (2 * (1 / (p : ℝ)) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hz]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz)
    _ ≤ 4 / (p : ℝ) ^ 2 := by
      have hzsq : z ^ 2 ≤ 1 := by nlinarith
      field_simp
      nlinarith
theorem xbJ {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    0 < xav z n := by
  by_cases hn : n.Prime
  · simpa only [xav, if_pos hn] using xdv hz hn
  · simp [xav, hn]
theorem xbI {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun n => Real.log (xav z n)) := by
  have hsum := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn : n.Prime
  · simpa only [xav, if_pos hn, mul_one_div] using xdu hz hz1 hn
  · simp [xav, hn]
theorem xcH {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Multipliable (xav z) :=
  Real.multipliable_of_summable_log (xbJ hz) (xbI hz hz1)
theorem xdy {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < ∏' n : ℕ, xav z n := by
  rw [← Real.rexp_tsum_eq_tprod (xbJ hz) (xbI hz hz1)]
  exact Real.exp_pos _
theorem xbT (z : ℝ) :
    (∏' n : ℕ, xav z n) =
      ∏' p : {p : ℕ // p.Prime}, xar z p := by
  calc
    _ = ∏' n : ℕ, ({p : ℕ | p.Prime}.mulIndicator (xar z)) n := by
      apply tprod_congr
      intro n
      by_cases hn : n.Prime <;> simp [xav, Set.mulIndicator, hn]
    _ = _ := (tprod_subtype {p : ℕ | p.Prime} (xar z)).symm
theorem xdw (z : ℝ) (N : ℕ) :
    (∏ n ∈ range (N + 1), xav z n) =
      ∏ p ∈ Nat.primesLE N, xar z p := by
  have hset : (range (N + 1)).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
  simp only [xav]
  rw [← prod_filter, hset]
theorem xdx {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N, xar z p)
      atTop (𝓝 (∏' p : {p : ℕ // p.Prime}, xar z p)) := by
  have h := (xcH hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, xdw, xbT] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xag (E : Finset ℕ) (z s : ℝ) (n : ℕ) : ℝ :=
  xaf E z n / (n : ℝ) ^ s
@[simp] theorem xdq (E : Finset ℕ) (z s : ℝ) :
    xag E z s 1 = 1 := by
  simp [xag]
theorem xdp (E : Finset ℕ) (z s : ℝ) {m n : ℕ}
    (hmn : m.Coprime n) :
    xag E z s (m * n) =
      xag E z s m * xag E z s n := by
  simp only [xag, (xdi E z).map_mul_of_coprime hmn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xbR (E : Finset ℕ) (z s : ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    xag E z s (p ^ k) =
      (if p ∈ E then -z / (p : ℝ) ^ s else 0) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  simp only [xag, xdl E z hp hk, Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (k : ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow, hk]
theorem xbS (E : Finset ℕ) {z s : ℝ}
    (hz : |z| < 1) (hs : 0 ≤ s) {p : ℕ} (hp : p.Prime) :
    ‖(if p ∈ E then -z / (p : ℝ) ^ s else 0)‖ < 1 := by
  by_cases hpE : p ∈ E
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ s := Real.one_le_rpow hp1 hs
    simp only [hpE, if_pos, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xdr (E : Finset ℕ) (z s : ℝ) :
    Function.support (xag E z s) ⊆ Nat.factoredNumbers E := by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp [xag] at hn
  refine ⟨hn0, ?_⟩
  by_contra h
  simp [xag, xaf, hn0, h] at hn
theorem xbP (E : Finset ℕ) {z s : ℝ}
    (hz : |z| < 1) (hs : 0 ≤ s) :
    Summable (fun n => ‖xag E z s n‖) ∧
      HasSum (xag E z s)
        (∏ p ∈ E with p.Prime, (1 + z / (p : ℝ) ^ s)⁻¹) := by
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun k => ‖xag E z s (p ^ k)‖) := by
    intro p hp
    simp_rw [xbR E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xbS E hz hs hp)
  obtain ⟨hnorm, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xdq E z s) (xdp E z s) hlocal E
  have hsupport := xdr E z s
  have habs_support : Function.support (fun n => ‖xag E z s n‖) ⊆
      Nat.factoredNumbers E := by
    intro n hn
    apply hsupport
    simpa only [Function.mem_support, norm_ne_zero_iff] using hn
  refine ⟨((hasSum_subtype_iff_of_support_subset habs_support).mp hnorm.hasSum).summable, ?_⟩
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  convert! hsum using 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨_, hprime⟩ := mem_filter.mp hp
  simp_rw [xbR E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (xbS E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp, sub_eq_add_neg, neg_div]
theorem xdn (E : Finset ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => xaf E z n / (n : ℝ))
      (∏ p ∈ E with p.Prime, (1 + z / (p : ℝ))⁻¹) := by
  have h := (xbP E hz (by norm_num : (0 : ℝ) ≤ 1)).2
  have hf : xag E z 1 = fun n => xaf E z n / (n : ℝ) := by
    funext n
    simp [xag]
  rw [hf] at h
  simpa using h
theorem xdo (E : Finset ℕ) {z : ℝ} (hz : 0 ≤ z)
    (s : ℝ) (n : ℕ) :
    |xag E z s n| = xag E (-z) s n := by
  simp only [xag, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xaf, ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow, abs_neg, abs_of_nonneg hz]
theorem xbO (E : Finset ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hs : 0 ≤ s) :
    HasSum (fun n => |xaf E z n| / (n : ℝ) ^ s)
      (∏ p ∈ E with p.Prime, (1 - z / (p : ℝ) ^ s)⁻¹) := by
  have hz' : |-z| < 1 := by simpa [abs_of_nonneg hz] using hz1
  have h := (xbP E hz' hs).2
  have hf : xag E (-z) s =
      fun n => |xaf E z n| / (n : ℝ) ^ s := by
    funext n
    rw [← xdo E hz]
    simp [xag, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div, sub_eq_add_neg] using h
theorem xdh (E S : Finset ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (hs : 0 ≤ s) :
    (∑ n ∈ S, |xaf E z n| / (n : ℝ) ^ s) ≤
      Real.exp (2 * z * ∑ p ∈ E with p.Prime, 1 / (p : ℝ) ^ s) := by
  have hsum := xbO E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime, (1 - z / (p : ℝ) ^ s)⁻¹ := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _ ≤ Real.exp (2 * ∑ p ∈ E with p.Prime, z / (p : ℝ) ^ s) := by
      apply xcy
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow := Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity), ?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _ := by
      congr 1
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Asymptotics
open scoped Topology
def xad (B : ℕ) : ℕ := B ^ 1000
noncomputable def xay (B : ℕ) : ℝ := Real.exp (4 * (B : ℝ))
noncomputable def xaj (B : ℕ) : ℝ :=
  (B : ℝ) / (1000 * Real.log B)
noncomputable def xaa (B : ℕ) : Finset ℕ :=
  xak (xay B) (xad B)
theorem xaS : Tendsto xad atTop atTop :=
  tendsto_pow_atTop (by norm_num : (1000 : ℕ) ≠ 0)
theorem xbY : Tendsto xay atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
theorem xbX :
    ∀ᶠ B in atTop, (xad B : ℝ) ≤ xay B := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num : (0 : ℝ) < 4)).def
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow : (0 : ℝ) ≤ (B : ℝ) ^ 1000 := pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _), one_mul, xad, xay,
    Nat.cast_pow] using hB
theorem xaX {B : ℕ} (hB : 1 < B) : 0 < xaj B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xca (B : ℕ) :
    Real.log (xay B) / Real.log (xad B) =
      4 * xaj B := by
  simp only [xay, Real.log_exp, xad, Nat.cast_pow,
    Real.log_pow, xaj]
  ring
theorem xbq
    (hM : PI.xai)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => xae (xaa B) z *
      xaj B ^ z) atTop (𝓝 ((4 : ℝ) ^ (-z))) := by
  have h := xcK hM xad xay
    xaS xbY xbX hz hz1
  simp_rw [xca] at h
  have hdiv := h.div_const ((4 : ℝ) ^ z)
  have heq : (fun B => xae (xak (xay B)
      (xad B)) z * (4 * xaj B) ^ z / (4 : ℝ) ^ z)
      =ᶠ[atTop] (fun B => xae (xaa B) z * xaj B ^ z) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (xaX hB).le]
    change _ = xae (xak (xay B) (xad B)) z * _
    have hfour : (4 : ℝ) ^ z ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] using hdiv.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xdd {p P : ℝ} (hp : 0 < p) (hpP : p ≤ P)
    (hlog : 0 < Real.log P) :
    1 / p ^ (1 - 1 / Real.log P) ≤ Real.exp 1 / p := by
  have hpow : p ^ (1 / Real.log P) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle : Real.log p ≤ Real.log P := Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp, Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xdc (P : ℕ) (hlog : 0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P)) ≤
      Real.exp 1 * xas P := by
  simp only [xas, Nat.floor_natCast, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP, hprime⟩ := Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xdd
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog
theorem xdm
    (hM : PI.xai) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (S : Finset ℕ) (z : ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      (∑ n ∈ S, |xaf (Nat.primesLE P) z n| /
        (n : ℝ) ^ (1 - 1 / Real.log P)) ≤
        A * (Real.log P) ^ (Real.exp 1) := by
  obtain ⟨M, C, hC, hbound⟩ := hM
  refine ⟨Real.exp (Real.exp 1 * (|M| + C)), Real.exp_pos _, ?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos : 0 < Real.log P := by linarith
  have hshift : 0 ≤ 1 - 1 / Real.log P := by
    have h := (div_le_one hlogpos).mpr hlog
    linarith
  have hMertens : xas P ≤ Real.log (Real.log P) + |M| + C := by
    have h := (abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv : C / Real.log P ≤ C := (div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs := le_abs_self M
    simp only [← xaR] at h
    change xas P - Real.log (Real.log P) - M ≤ C / Real.log P at h
    linarith
  have hprime : (Nat.primesLE P).filter Nat.Prime = Nat.primesLE P :=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _ ≤ Real.exp (2 * z * ∑ p ∈ Nat.primesLE P,
        1 / (p : ℝ) ^ (1 - 1 / Real.log P)) := by
      simpa only [hprime] using xdh
        (Nat.primesLE P) S hz hzhalf hshift
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P)) := by
      apply Real.exp_le_exp.mpr
      have hsum : 0 ≤ ∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P) :=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _ ≤ Real.exp (Real.exp 1 * xas P) :=
      Real.exp_le_exp.mpr (xdc P hlogpos)
    _ ≤ Real.exp (Real.exp 1 * (Real.log (Real.log P) + |M| + C)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _ := by
      rw [show Real.exp 1 * (Real.log (Real.log P) + |M| + C) =
        Real.exp 1 * (|M| + C) + Real.log (Real.log P) * Real.exp 1 by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hlogpos]
theorem xcD (k : ℕ) {v ε : ℝ} (hv : 1 ≤ v) (hε : 0 < ε) :
    (Real.log v) ^ k ≤ ((k.factorial : ℝ) / ε ^ k) * v ^ ε := by
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h := (div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp (ε * Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp : Real.exp (ε * Real.log v) = v ^ ε := by
    rw [Real.rpow_def_of_pos hv0, mul_comm]
  rw [mul_pow, hexp] at h
  calc
    (Real.log v) ^ k ≤ (v ^ ε * (k.factorial : ℝ)) / ε ^ k :=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _ := by ring
theorem xbQ (E S : Finset ℕ) (k : ℕ)
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∑ n ∈ S, |xaf E z n| / (n : ℝ) * (Real.log n) ^ k) ≤
      ((k.factorial : ℝ) / ε ^ k) *
        ∑ n ∈ S, |xaf E z n| / (n : ℝ) ^ (1 - ε) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _ ≤ (|xaf E z n| / (n : ℝ)) *
        (((k.factorial : ℝ) / ε ^ k) * (n : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (xcD k hn1 hε) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hnpos, Real.rpow_one]
      field_simp
theorem xdj
    (hM : PI.xai) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (S : Finset ℕ) (z : ℝ) (k : ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      (∑ n ∈ S, |xaf (Nat.primesLE P) z n| / (n : ℝ) *
        (Real.log n) ^ k) ≤
        A * (k.factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + k) := by
  obtain ⟨A, hA, hbound⟩ := xdm hM
  refine ⟨A, hA, fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos : 0 < Real.log P := by linarith
  calc
    _ ≤ ((k.factorial : ℝ) / (1 / Real.log P) ^ k) *
        ∑ n ∈ S, |xaf (Nat.primesLE P) z n| /
          (n : ℝ) ^ (1 - 1 / Real.log P) :=
      xbQ _ _ k z (by positivity)
    _ ≤ ((k.factorial : ℝ) / (1 / Real.log P) ^ k) *
        (A * (Real.log P) ^ (Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (hbound P S z hP hlog hz hzhalf) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hlogpos, Real.rpow_natCast]
      simp only [one_div, inv_pow, div_inv_eq_mul]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaB (E : Finset ℕ) (z : ℝ) (k n : ℕ) : ℝ :=
  xaf E z n / (n : ℝ) * (Real.log n) ^ k
noncomputable def xaG (E : Finset ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  ∑' n, xaB E z k n
theorem xbx (E : Finset ℕ) (z : ℝ) (k n : ℕ) :
    ‖xaB E z k n‖ =
      |xaf E z n| / (n : ℝ) * (Real.log n) ^ k := by
  rw [xaB, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xcm (E : Finset ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    Summable (fun n => ‖xaB E z k n‖) := by
  have hbase := (xbO E hz hz1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).summable
  have hdom : Summable (fun n => ((k.factorial : ℝ) / (1 / 2 : ℝ) ^ k) *
      (|xaf E z n| / (n : ℝ) ^ (1 - (1 / 2 : ℝ)))) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      hbase.mul_left ((k.factorial : ℝ) / (1 / 2 : ℝ) ^ k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xbx]
  simpa using xbQ E {n} k z (by norm_num : (0 : ℝ) < 1 / 2)
theorem xcl (E : Finset ℕ) {z : ℝ} (hz : |z| < 1) :
    xaG E z 0 =
      ∏ p ∈ E with p.Prime, (1 + z / (p : ℝ))⁻¹ := by
  simpa [xaG, xaB] using
    (xdn E hz).tsum_eq
theorem xck
    (hM : PI.xai) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (z : ℝ) (k : ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      |xaG (Nat.primesLE P) z k| ≤
        A * (k.factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + k) := by
  obtain ⟨A, hA, hbound⟩ := xdj hM
  refine ⟨A, hA, fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum := xcm (Nat.primesLE P) hz (by linarith) k
  have hnorm := hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xbx] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n, xaB (Nat.primesLE P) z k n‖ := by
      rw [Real.norm_eq_abs, xaG]
    _ ≤ ∑' n, ‖xaB (Nat.primesLE P) z k n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := hnorm
end JD
end OAI

namespace OAI
namespace JD
open Finset Set
noncomputable def xaA (a : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    iteratedDerivWithin k (fun t : ℝ => (1 - t) ^ a) (Icc 0 (1 / 2)) 0
@[simp] theorem xdP (a : ℝ) : xaA a 0 = 1 := by
  simp [xaA]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaD (c : ℕ → ℝ) (E : Finset ℕ) (z : ℝ) (ν : ℕ) : ℝ :=
  ∑ j ∈ range (ν + 1), c j * xaA (z - 1 - j) (ν - j) *
    xaG E z (ν - j)
theorem xcP (c : ℕ → ℝ) (E : Finset ℕ) {z : ℝ} (hz : |z| < 1) :
    xaD c E z 0 = c 0 *
      ∏ p ∈ E with p.Prime, (1 + z / (p : ℝ))⁻¹ := by
  simp [xaD, xcl E hz]
theorem xcO
    (hM : PI.xai) (c : ℕ → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (ν : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℕ, 2 ≤ P → 1 ≤ Real.log P →
      |xaD c (Nat.primesLE P) z ν| ≤
        C * (Real.log P) ^ (Real.exp 1 + ν) := by
  obtain ⟨A, hA, hmom⟩ := xck hM
  let C := ∑ j ∈ range (ν + 1),
    |c j * xaA (z - 1 - j) (ν - j)| * A * ((ν - j).factorial : ℝ)
  have hC : 0 ≤ C := sum_nonneg (fun _ _ => by positivity)
  refine ⟨C, hC, fun P hP hlog => ?_⟩
  unfold xaD
  calc
    _ ≤ ∑ j ∈ range (ν + 1),
        |c j * xaA (z - 1 - j) (ν - j) *
          xaG (Nat.primesLE P) z (ν - j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (ν + 1),
        (|c j * xaA (z - 1 - j) (ν - j)| * A * ((ν - j).factorial : ℝ)) *
          (Real.log P) ^ (Real.exp 1 + ν) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      have hpow : (Real.log P) ^ (Real.exp 1 + (ν - j : ℕ)) ≤
          (Real.log P) ^ (Real.exp 1 + ν) := by
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hsub : ((ν - j : ℕ) : ℝ) ≤ ν := by exact_mod_cast Nat.sub_le ν j
        linarith
      calc
        _ ≤ |c j * xaA (z - 1 - j) (ν - j)| *
            (A * ((ν - j).factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + (ν - j : ℕ))) :=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz hzhalf) (abs_nonneg _)
        _ ≤ |c j * xaA (z - 1 - j) (ν - j)| *
            (A * ((ν - j).factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + ν)) := by
          gcongr
        _ = _ := by ring
    _ = _ := by rw [← sum_mul]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaV (z : ℝ) (P : ℕ) : ℝ :=
  xal z * ∏ p ∈ Nat.primesLE P, (1 + z / (p : ℝ))⁻¹
theorem xcR {z : ℝ} (hz : 0 ≤ z) (P : ℕ) :
    xaV z P * (Real.log P) ^ z =
      (xal z / ∏ p ∈ Nat.primesLE P, xar z p) *
        (Real.log P * ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ))) ^ z := by
  let S := Nat.primesLE P
  have hlocal (p : ℕ) (hp : p ∈ S) : 0 < 1 - 1 / (p : ℝ) := by
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hh := (div_lt_one hp0).mpr hp1
    linarith
  have hU : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_pos hlocal
  have hA : 0 < ∏ p ∈ S, (1 + z / (p : ℝ)) := by
    apply prod_pos
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hh := div_nonneg hz hp0.le
    linarith
  have hF : (∏ p ∈ S, xar z p) =
      (∏ p ∈ S, (1 + z / (p : ℝ))) * (∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ z := by
    simp only [xar, prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (hlocal p hp).le)]
  change (xal z * ∏ p ∈ S, (1 + z / (p : ℝ))⁻¹) *
    (Real.log P) ^ z = (xal z / ∏ p ∈ S, xar z p) *
      (Real.log P * ∏ p ∈ S, (1 - 1 / (p : ℝ))) ^ z
  rw [hF, Real.mul_rpow (Real.log_natCast_nonneg P) hU.le, prod_inv_distrib]
  have hUz := (Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne', hUz]
theorem xcS
    (hM : PI.xao) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1) :
    Tendsto (fun P => xaV z P * (Real.log P) ^ z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)) := by
  let G := ∏' p : {p : ℕ // p.Prime}, xar z p
  have hG : 0 < G := by
    dsimp only [G]
    rw [← xbT]
    exact xdy hz.le hz1
  have hprod : Tendsto (fun P : ℕ => Real.log P *
      ∏ p ∈ Nat.primesLE P, (1 - 1 / (p : ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    simpa only [← xaR, Function.comp_def, Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => xal z) atTop
      (𝓝 (xal z))).div
        (xdx hz.le hz1) hG.ne').mul
          (hprod.rpow_const (Or.inr hz.le))
  have hconstant : xal z / G *
      Real.exp (-Real.eulerMascheroniConstant) ^ z =
        Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z := by
    change (G / Real.Gamma z) / G * _ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne', (Real.Gamma_pos_of_pos hz).ne']
  rw [hconstant] at h
  exact h.congr' (Eventually.of_forall (fun P => (xcR hz.le P).symm))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xah (c : ℕ → ℝ) (z : ℝ) (j B : ℕ) : ℝ :=
  xae (xaa B) z *
    xaD c (Nat.primesLE (xad B)) z j * (B : ℝ) ^ (z - j)
theorem xcI (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ xae E z ∧ xae E z ≤ 1 := by
  have hlocal (p : ℕ) (hp : p ∈ E) : 0 ≤ 1 - z / (p : ℝ) ∧ 1 - z / (p : ℝ) ≤ 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hE p hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hE p hp).one_le
    have hdiv : z / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem xbo (B : ℕ) : ∀ p ∈ xaa B, p.Prime := by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xcQ (c : ℕ → ℝ) {z : ℝ}
    (hc : c 0 = xal z) (hz : |z| < 1) (P : ℕ) :
    xaD c (Nat.primesLE P) z 0 = xaV z P := by
  rw [xcP c _ hz, hc]
  have hp : (Nat.primesLE P).filter Nat.Prime = Nat.primesLE P :=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xaV, hp]
theorem xbp {B : ℕ} (hB : 1 < B) :
    xaj B * Real.log (xad B) = B := by
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  have hlog : Real.log B ≠ 0 := (Real.log_pos hBreal).ne'
  simp only [xaj, xad, Nat.cast_pow, Real.log_pow]
  norm_num
  field_simp
theorem xbM
    (hM : PI.xai)
    (hMP : PI.xao)
    (c : ℕ → ℝ) {z : ℝ} (hc : c 0 = xal z)
    (hz : 0 < z) (hz1 : z < 1) :
    Tendsto (fun B => xah c z 0 B) atTop
      (𝓝 ((4 : ℝ) ^ (-z) *
        (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z))) := by
  have hlead := (xcS hMP hz hz1.le).comp xaS
  have h := (xbq hM hz.le hz1.le).mul hlead
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR : 0 ≤ xaj B := (xaX hB).le
  have hlog : 0 ≤ Real.log (xad B) := Real.log_natCast_nonneg _
  have hpow : (xaj B) ^ z * (Real.log (xad B)) ^ z = (B : ℝ) ^ z := by
    rw [← Real.mul_rpow hR hlog, xbp hB]
  unfold xah
  rw [Nat.cast_zero, sub_zero,
    xcQ c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm, hpow]
theorem xbL
    (hM : PI.xai)
    (c : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (j : ℕ) :
    Tendsto (fun B => xah c z (j + 1) B) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := xcO hM c hz hzhalf (j + 1)
  let a : ℝ := (j + 1 : ℕ) - z
  let r : ℝ := Real.exp 1 + (j + 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α := ℝ)]
  have hlimit := ((xbf r ha).const_mul
    (C * (1000 : ℝ) ^ r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlimit
  have hP : ∀ᶠ B : ℕ in atTop, 2 ≤ xad B :=
    xaS.eventually (eventually_ge_atTop 2)
  have hlogP : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (xad B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xaS)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP, hlogP, eventually_gt_atTop 1] with B hp hlog hB
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hQ := xcI _ (xbo B) hz (by linarith : z ≤ 1)
  have hb := hbound (xad B) hp hlog
  rw [Real.norm_eq_abs, xah, abs_mul, abs_mul,
    abs_of_nonneg hQ.1, abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _ ≤ 1 * (C * (Real.log (xad B)) ^ (Real.exp 1 + (j + 1 : ℕ))) *
        (B : ℝ) ^ (z - (j + 1 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _ = C * (1000 : ℝ) ^ r * ((Real.log B) ^ r / (B : ℝ) ^ a) := by
      have hcut : Real.log (xad B) = 1000 * Real.log B := by
        simp only [xad, Nat.cast_pow, Real.log_pow]; norm_num
      rw [one_mul, hcut, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_pos hBreal).le]
      have hexp : z - (j + 1 : ℕ) = -a := by dsimp [a]; ring
      rw [hexp, Real.rpow_neg hB0.le]
      dsimp [r]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbh (c : ℕ → ℝ) (E : Finset ℕ)
    (z : ℝ) (H : ℕ) (L : ℝ) : ℝ :=
  ∑ j ∈ range (H + 1), xaD c E z j *
    (L ^ (z - 1 - j) + (z - 1 - j) * L ^ (z - 2 - j))
noncomputable def xaE (c : ℕ → ℝ) (z : ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ range (H + 1), xah c z j B * s ^ (z - 1 - j)) +
    ∑ j ∈ range (H + 1),
      (xah c z j B / B * (z - 1 - j)) * s ^ (z - 2 - j)
theorem xcZ (c : ℕ → ℝ) (z : ℝ) (H B : ℕ) {s : ℝ}
    (hB : 0 < B) (hs : 0 < s) :
    xaE c z H B s =
      B * xae (xaa B) z *
        xbh c (Nat.primesLE (xad B)) z H (B * s) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  unfold xaE xbh
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xah
  have hfirst : (B : ℝ) ^ (z - j) = B * (B : ℝ) ^ (z - 1 - j) := by
    rw [show z - (j : ℝ) = 1 + (z - 1 - j) by ring, Real.rpow_add hB0, Real.rpow_one]
  have hsecond : (B : ℝ) ^ (z - 1 - j) = B * (B : ℝ) ^ (z - 2 - j) := by
    rw [show z - 1 - (j : ℝ) = 1 + (z - 2 - j) by ring, Real.rpow_add hB0, Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le, Real.mul_rpow hB0.le hs.le, hfirst]
  have hBn : (B : ℝ) ≠ 0 := hB0.ne'
  field_simp
  rw [hsecond]
  ring
theorem xcW {a δ c : ℝ} {u : ℕ → ℝ}
    (ha : a ≤ 0) (hδ : 0 < δ) (hu : Tendsto u atTop (𝓝 c)) :
    TendstoUniformlyOn (fun (B : ℕ) (s : ℝ) => u B * s ^ a)
      (fun s => c * s ^ a) atTop (Set.Ici δ) := by
  have hnorm : Tendsto (fun n : ℕ => |u n - c| * δ ^ a) atTop (𝓝 0) := by
    simpa using ((hu.sub_const c).abs.mul_const (δ ^ a))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall := hnorm.eventually (eventually_lt_nhds hε)
  filter_upwards [hsmall] with B hB
  intro s hs
  have hs0 : 0 < s := hδ.trans_le hs
  have hp := Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    dist (c * s ^ a) (u B * s ^ a) = |u B - c| * s ^ a := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_sub_comm,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |u B - c| * δ ^ a := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ < ε := hB
theorem xaU (S : Finset ℕ) (a c : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ j ∈ S, a j ≤ 0)
    (hu : ∀ j ∈ S, Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j ∈ S, u B j * s ^ a j)
      (fun s => ∑ j ∈ S, c j * s ^ a j) atTop (Set.Ici δ) := by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have hfirst := xcW (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have hrest := ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! hfirst.add hrest using 1 <;> ext <;> simp [sum_insert hi]
theorem xda
    (hM : PI.xai)
    (hMP : PI.xao)
    (c : ℕ → ℝ) {z δ : ℝ} (hc : c 0 = xal z)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) (hδ : 0 < δ) (H : ℕ) :
    TendstoUniformlyOn (fun B s => xaE c z H B s)
      (fun s => ((4 : ℝ) ^ (-z) *
        (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)) * s ^ (z - 1))
      atTop (Set.Ici δ) := by
  let k := (4 : ℝ) ^ (-z) * (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)
  let b : ℕ → ℝ := fun j => if j = 0 then k else 0
  have hcoef (j : ℕ) : Tendsto (fun B => xah c z j B) atTop (𝓝 (b j)) := by
    cases j with
    | zero => exact xbM hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xbL hM c hz.le hzhalf j
  have hfirst := xaU (range (H + 1)) (fun j => z - 1 - j) b
    (fun B j => xah c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)]) (fun j _ => hcoef j)
  have hsecond := xaU (range (H + 1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xah c z j B / B * (z - 1 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)]) (fun j _ => by
      simpa using ((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const (z - 1 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b, k]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbi (c : ℕ → ℝ) (z : ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ range (H + 1), (xah c z j B * (z - 1 - j)) * s ^ (z - 2 - j)) +
    ∑ j ∈ range (H + 1),
      (xah c z j B / B * (z - 1 - j) * (z - 2 - j)) * s ^ (z - 3 - j)
theorem xcu (c : ℕ → ℝ) (z : ℝ) (H B : ℕ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (xaE c z H B) (xbi c z H B s) s := by
  have hfirst : ∀ j ∈ range (H + 1),
      HasDerivAt (fun t => xah c z j B * t ^ (z - 1 - j))
        ((xah c z j B * (z - 1 - j)) * s ^ (z - 2 - j)) s := by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p := z - 1 - j) (Or.inl hs.ne')).const_mul
      (xah c z j B) using 1
    rw [show z - 1 - (j : ℝ) - 1 = z - 2 - j by ring]
    ring
  have hsecond : ∀ j ∈ range (H + 1),
      HasDerivAt (fun t => (xah c z j B / B * (z - 1 - j)) * t ^ (z - 2 - j))
        ((xah c z j B / B * (z - 1 - j) * (z - 2 - j)) * s ^ (z - 3 - j)) s := by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p := z - 2 - j) (Or.inl hs.ne')).const_mul
      (xah c z j B / B * (z - 1 - j)) using 1
    rw [show z - 2 - (j : ℝ) - 1 = z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum hfirst).add (HasDerivAt.fun_sum hsecond)
theorem xcX
    (hM : PI.xai)
    (hMP : PI.xao)
    (c : ℕ → ℝ) {z δ : ℝ} (hc : c 0 = xal z)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) (hδ : 0 < δ) (H : ℕ) :
    TendstoUniformlyOn (fun B s => xbi c z H B s)
      (fun s => ((4 : ℝ) ^ (-z) *
        (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)) *
          (z - 1) * s ^ (z - 2)) atTop (Set.Ici δ) := by
  let k := (4 : ℝ) ^ (-z) * (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)
  let b : ℕ → ℝ := fun j => if j = 0 then k else 0
  have hcoef (j : ℕ) : Tendsto (fun B => xah c z j B) atTop (𝓝 (b j)) := by
    cases j with
    | zero => exact xbM hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xbL hM c hz.le hzhalf j
  have hfirst := xaU (range (H + 1)) (fun j => z - 2 - j)
    (fun j => b j * (z - 1 - j)) (fun B j => xah c z j B * (z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)])
    (fun j _ => (hcoef j).mul_const _)
  have hsecond := xaU (range (H + 1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xah c z j B / B * (z - 1 - j) * (z - 2 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α := ℝ)]) (fun j _ => by
      simpa using (((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (z - 1 - j)).mul_const (z - 2 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b, k]
end JD
end OAI

namespace OAI
namespace JD
open Finset
section Channel
variable {Ω A : Type*} [Fintype Ω] [Fintype A]
noncomputable def xby (w : Ω → ℝ) (μ : A → ℝ) (p : Ω → A → ℝ)
    (f : Ω → ℝ) (a : A) : ℝ := (∑ s, w s * p s a * f s) / μ a
noncomputable def xbb (μ : A → ℝ) (K : A → A → ℝ)
    (g : A → ℝ) (a : A) : ℝ := ∑ b, μ b * K a b * g b
end Channel
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xcn (hit retained : Bool) : ℝ :=
  if hit then xbr (1 / 2) retained else if retained then 0 else 1
noncomputable def xcb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ := xbz (fun i => xbr (q i)) x
noncomputable def xco {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → Bool) : ℝ := xbz (fun i => xcn (x i)) y
noncomputable def xcN (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
  ∏ p, if y p then p.val else 1
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
section
variable {C E A : Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def xcE (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
  ∑ e, if cell e = some a then v e else 0
end
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xbA {R : Type*} [Fintype R] (f : R → ℝ) : ℝ :=
  (∑ r, f r) / Fintype.card R
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xan (Q : Finset ℕ) : (Q → Bool) → ℝ :=
  xcb (fun p : Q => 1 / (p.val : ℝ))
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xdt {q : ℕ}
    (χ : DirichletCharacter ℂ q) (z Y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, (xbm z n : ℂ) * χ (n : ZMod q)
namespace PI
def xdN : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∀ C D : ℝ, 0 < C → 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧
      ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
        (q : ℝ) ≤ (Real.log Y) ^ C →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖xdt χ z Y‖ ≤ K * Y * (Real.log Y) ^ (-D)
end PI
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xcB {D : Type*} (B q : ℕ) (lower upper : D → ℝ)
    (n : ℕ) : Option (D × (ZMod q)ˣ) :=
  if hn : n.Coprime q then
    if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
      some (hi.choose, ZMod.unitOfCoprime n hn)
    else none
  else none
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaF (B : ℕ) : ℝ :=
  Real.log (xad B) * xaj B ^ (1 / 2 : ℝ)
noncomputable def xaZ (B n : ℕ) : ℝ :=
  xaF B * xcV (Nat.primesLE (xad B)) (1 / 2) n
noncomputable def xat (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  xaF B * xbh c (Nat.primesLE (xad B)) (1 / 2) H (B * s)
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xdA {α : Type*} [DecidableEq α]
    (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology NNReal
theorem xbW {u : ℕ → ℝ → ℝ} {k a δ : ℝ}
    (hδ : 0 < δ) (ha : a ≤ 0)
    (hu : TendstoUniformlyOn u (fun s => k * s ^ a) atTop (Set.Ici δ)) :
    ∀ᶠ B : ℕ in atTop, ∀ s ∈ Set.Ici δ, |u B s| ≤ |k| * δ ^ a + 1 := by
  have h := (Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
  filter_upwards [h] with B hB
  intro s hs
  have hs0 : 0 < s := hδ.trans_le hs
  have hdist := hB s hs
  rw [Real.dist_eq] at hdist
  have hpow := Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    |u B s| = |(u B s - k * s ^ a) + k * s ^ a| := by congr 1; ring
    _ ≤ |u B s - k * s ^ a| + |k * s ^ a| := abs_add_le _ _
    _ = |k * s ^ a - u B s| + |k| * s ^ a := by
      rw [abs_sub_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |k| * δ ^ a + 1 := by nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg k)]
theorem xcY
    (hM : PI.xai)
    (hMP : PI.xao)
    (c : ℕ → ℝ) {z δ : ℝ} (hc : c 0 = xal z)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) (hδ : 0 < δ) (H : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0, ∀ᶠ B : ℕ in atTop,
      (∀ s ∈ Set.Ici δ, |xaE c z H B s| ≤ M) ∧
      LipschitzOnWith L (xaE c z H B) (Set.Ici δ) := by
  let k := (4 : ℝ) ^ (-z) * (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)
  let M := |k| * δ ^ (z - 1) + 1
  let L : ℝ≥0 := ⟨|k * (z - 1)| * δ ^ (z - 2) + 1, by positivity⟩
  have hfun := xbW hδ (by linarith : z - 1 ≤ 0)
    (xda hM hMP c hc hz hzhalf hδ H)
  have hder := xbW hδ (by linarith : z - 2 ≤ 0)
    (xcX hM hMP c hc hz hzhalf hδ H)
  refine ⟨M, by dsimp [M]; positivity, L, ?_⟩
  filter_upwards [hfun, hder] with B hf hd
  refine ⟨hf, ?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xcu c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xbi c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end JD
end OAI

namespace OAI
namespace JD
noncomputable def xac (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
theorem xct (x : ℝ) :
    HasDerivAt xac (xac x * ((2 * Real.pi : ℝ) * Complex.I)) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one, id_eq] using! h
theorem xba : Continuous xac :=
  continuous_iff_continuousAt.mpr (fun x => (xct x).continuousAt)
end JD
end OAI

namespace OAI
namespace JD
theorem xbn (s t : ℝ) :
    xac (s + t) = xac s * xac t := by
  unfold xac
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open Classical in
theorem xdI {w : ℝ → ℝ} {a b X : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hX : 0 < X)
    (hws : ∀ t, t ≤ a ∨ b < t → w t = 0)
    (f : ℕ → ℂ) (hf : ∀ n : ℕ, w (n / X) = 0 → f n = 0) :
    ∑' n, f n = ∑ n ∈ Ioc ⌊a * X⌋₊ ⌊b * X⌋₊, f n := by
  apply tsum_eq_sum
  intro n hn
  apply hf n
  apply hws
  by_cases hna : n ≤ ⌊a * X⌋₊
  · left
    exact (div_le_iff₀ hX).mpr ((Nat.le_floor_iff (mul_nonneg ha hX.le)).mp hna)
  · right
    have hnb : ⌊b * X⌋₊ < n := by
      have hn' : ¬(⌊a * X⌋₊ < n ∧ n ≤ ⌊b * X⌋₊) := by simpa only [mem_Ioc] using hn
      omega
    exact (lt_div_iff₀ hX).mpr ((Nat.floor_lt (mul_nonneg (ha.trans hab) hX.le)).mp hnb)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbl (B : ℕ) (X θ : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, (xaZ B n : ℂ)*(w (n/X) : ℂ)*xac ((n : ℝ)*θ)
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped ComplexConjugate
theorem xcw (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, xac ((k : ℝ)*θ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk,xac]
  · have hc : (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he : (fun θ : ℝ => xac ((k : ℝ)*θ)) =
        (fun θ : ℝ => Complex.exp ((k : ℂ)*(2*(Real.pi : ℂ)*Complex.I)*θ)) := by
      funext θ
      unfold xac
      congr 1
      push_cast
      ring
    rw [he,integral_exp_mul_complex hc]
    simp [hk,Complex.exp_int_mul_two_pi_mul_I]
noncomputable def xaC (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, c n*xac ((n : ℝ)*θ)
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
theorem xcx (a b c j : ℕ) (u v w : ℂ) :
    (∫ θ in (0 : ℝ)..1,
      (u*xac ((a : ℝ)*θ)) * (v*xac ((b : ℝ)*(-θ))) *
        (w*xac ((c : ℝ)*(-(j : ℝ)*θ)))) =
      if a = b+j*c then u*v*w else 0 := by
  have he : (fun θ : ℝ =>
      (u*xac ((a : ℝ)*θ)) * (v*xac ((b : ℝ)*(-θ))) *
        (w*xac ((c : ℝ)*(-(j : ℝ)*θ)))) =
      (fun θ : ℝ => (u*v*w)*xac (((a : ℤ)-b-(j : ℤ)*c : ℤ)*θ)) := by
    funext θ
    have hp : xac (((a : ℤ)-b-(j : ℤ)*c : ℤ)*θ) =
        xac ((a : ℝ)*θ)*xac ((b : ℝ)*(-θ))*
          xac ((c : ℝ)*(-(j : ℝ)*θ)) := by
      rw [← xbn,← xbn]
      congr 1
      push_cast
      ring
    rw [hp]
    ring
  rw [he,intervalIntegral.integral_const_mul,xcw]
  have hz : (a : ℤ)-b-(j : ℤ)*c = 0 ↔ a = b+j*c := by
    rw [← Int.natCast_mul]
    omega
  by_cases h : a = b+j*c
  · simp [h]
  · simp [h,mt hz.mp h]
theorem xcp (A B C : Finset ℕ) (u v w : ℕ → ℂ) (j : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      xaC A u θ * xaC B v (-θ) *
        xaC C w (-(j : ℝ)*θ)) =
      ∑ c ∈ C, ∑ b ∈ B, ∑ a ∈ A, if a = b+j*c then u a*v b*w c else 0 := by
  have hc (a b c : ℕ) : Continuous (fun θ : ℝ =>
      (u a*xac ((a : ℝ)*θ))*(v b*xac ((b : ℝ)*(-θ)))*
        (w c*xac ((c : ℝ)*(-(j : ℝ)*θ)))) := by
    apply Continuous.mul
    · apply Continuous.mul
      · exact continuous_const.mul (xba.comp (continuous_const.mul continuous_id))
      · exact continuous_const.mul (xba.comp (continuous_const.mul continuous_neg))
    · exact continuous_const.mul (xba.comp
        (continuous_const.mul (continuous_const.mul continuous_id)))
  simp only [xaC,mul_sum,sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro c _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro b _
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl
        intro a _
        exact xcx a b c j (u a) (v b) (w c)
      · intro a _
        exact (hc a b c).intervalIntegrable 0 1
    · intro b _
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro a _
      exact hc a b c
  · intro c _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro b _
    apply continuous_finsetSum
    intro a _
    exact hc a b c
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function Finset
open scoped Topology
def xcF (N : ℕ) : Finset ℕ+ :=
  (range (N+1)).subtype (fun n => 0 < n)
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xds (P S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ A ∈ P.powerset, xdA S A*(if (∏ p ∈ A, p) = n then 1 else 0)
noncomputable def xbk (P : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, xcc P (fun p => 1/(p : ℝ)) S * g S *
    xds P S n
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaJ (B : ℕ) (z : ℝ) : ℝ :=
  Real.log (xad B) * xaj B ^ (1 - z)
theorem xcU {B : ℕ} (hB : 1 < B) (z : ℝ) :
    xaJ B z / (B : ℝ) = 1 / xaj B ^ z := by
  have hR := xaX hB
  have hmul := xbp hB
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have hrpow : xaj B ^ (1 - z) * xaj B ^ z = xaj B := by
    rw [← Real.rpow_add hR]
    simp
  unfold xaJ
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _ = Real.log (xad B) *
        (xaj B ^ (1 - z) * xaj B ^ z) := by ring
    _ = B := by rw [hrpow, mul_comm, hmul]
    _ = _ := by ring
theorem xcT
    (hM : PI.xai) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => xaJ B z /
      (xae (xaa B) z * B)) atTop (𝓝 ((4 : ℝ) ^ z)) := by
  have hlim := (xbq hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-z)).ne'
  have heq : (fun B => (xae (xaa B) z * xaj B ^ z)⁻¹) =ᶠ[atTop]
      (fun B => xaJ B z / (xae (xaa B) z * B)) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (xae (xaa B) z)]
    rw [div_mul_eq_div_div, xcU hB]
    ring
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xcj (B : ℕ) :
    xaF B = xaJ B (1 / 2) := by
  norm_num [xaF, xaJ]
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
noncomputable def xaN (B : ℕ) (a b X : ℝ)
    (g : Finset ℕ → ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℂ :=
  xaC (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
    (fun n => (xbk (xaa B) g n*w (n/X) : ℝ)) θ
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xbZ (B : ℕ) :
    0 < xae (xaa B) (1/2) := by
  unfold xae
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (xbo B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by norm_num; linarith))
theorem xaY (c : ℕ → ℝ) (H B : ℕ) {s : ℝ}
    (hB : 0 < B) (hs : 0 < s) :
    xat c H B s =
      (xaF B / (xae (xaa B) (1/2)*B))*
        xaE c (1/2) H B s := by
  rw [xcZ c (1/2) H B hB hs]
  unfold xat
  have hQ := (xbZ B).ne'
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xci
    (hM : PI.xai)
    (hMP : PI.xao)
    (c : ℕ → ℝ) (hc : c 0 = xal (1/2))
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ᶠ B : ℕ in atTop,
      (∀ s : ℝ, δ ≤ s → |xat c H B s| ≤ M) ∧
      (∀ s t : ℝ, δ ≤ s → δ ≤ t →
        |xat c H B s-xat c H B t| ≤ L*|s-t|) := by
  obtain ⟨M,hM0,L,hbound⟩ := xcY hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1/2) hδ H
  let J : ℝ := (4 : ℝ)^(1/2 : ℝ)+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hquot : ∀ᶠ B : ℕ in atTop,
      |xaF B/(xae (xaa B) (1/2)*B)| ≤ J := by
    have hh := (xcT hM
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).abs
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1/2 : ℝ)
    have he := hh.eventually (eventually_le_nhds (lt_add_one |(4 : ℝ)^(1/2 : ℝ)|))
    simpa only [← xcj,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L : ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  constructor
  · intro s hs
    rw [xaY c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [xaY c H B hB (hδ.trans_le hs),
      xaY c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh := hboundB.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _ ≤ J*((L : ℝ)*|s-t|) := mul_le_mul hquotB hh (abs_nonneg _) hJ
      _ = _ := by ring
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Filter
noncomputable def xdF (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ s : ℝ, (w s : ℂ)*xac (-ξ*s)
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable def xcr (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
    (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
  (1/(j : ℂ))*∑ q ∈ xcF (B^12), if (q : ℕ) ≤ Q then
    ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*
      ∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
    else 0 else 0
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xbH {A : Type*} [DecidableEq A]
    (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) (a : A) : ℝ :=
  xcE (xco x) (fun y => cell (xcN Q y)) a
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xab (m₁ B : ℕ) : ℕ :=
  m₁ * ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m₁⌉₊
noncomputable def xap (n : ℕ) : ℝ := (5 / 2 : ℝ) / n
noncomputable def xaT (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + (i.val : ℝ) * xap n
noncomputable def xbw (n : ℕ) (i : Fin n) : ℝ :=
  1 / 2 + ((i.val : ℝ) + 1) * xap n
theorem xbu {m₁ B : ℕ} (hm : 0 < m₁) (hB : 0 < B) :
    0 < xab m₁ B := by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)
theorem xbv {n : ℕ} (hn : 0 < n) : 0 < xap n :=
  div_pos (by norm_num) (by exact_mod_cast hn)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaK (P : Finset ℕ) (g : (P → Bool) → ℝ)
    (S : Finset ℕ) : ℝ := g (fun p => decide (p.val ∈ S))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xam (m B : ℕ) : ℕ :=
  ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m⌉₊
theorem xbt (m B : ℕ) : xab m B = m * xam m B := rfl
noncomputable def xbD (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  xaT (m * k) (finProdFinEquiv a)
noncomputable def xbF (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
  xbw (m * k) (finProdFinEquiv a)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xdG (q : ℕ) :
    (q.totient : ℝ) = q*∏ p ∈ q.primeFactors, (1-1/(p : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xbU (hMP : PI.xao) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ q : ℕ,
      0 < q → q ≤ B^15 → (q : ℝ) ≤ K*Real.log B*q.totient := by
  let κ := Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ : 0 < κ := half_pos (Real.exp_pos _)
  have hlim := hMP.comp ((tendsto_pow_atTop (by decide : (15 : ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have hsmall := hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 2] with B hproduct hB
  intro q hq hqB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hlog : 0 ≤ Real.log ((B : ℝ)^15) := Real.log_nonneg (one_le_pow₀ hB1)
  have hset : q.primeFactors ⊆ Nat.primesLE (B^15) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have hprod : (∏ p ∈ Nat.primesLE (B^15), (1-1/(p : ℝ))) ≤
      ∏ p ∈ q.primeFactors, (1-1/(p : ℝ)) := by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod' : κ ≤ Real.log ((B : ℝ)^15)*
      ∏ p ∈ Nat.primesLE (B^15), (1-1/(p : ℝ)) := by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xaR] using hproduct
  have hh := hprod'.trans (mul_le_mul_of_nonneg_left hprod hlog)
  have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hh'' : (q : ℝ)*κ ≤ (15*Real.log B)*q.totient := by
    refine hh'.trans_eq ?_
    rw [xdG,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _ ≤ ((15*Real.log B)*q.totient)/κ := (le_div_iff₀ hκ).mpr hh''
    _ = _ := by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xcv (n : ℕ) (l u : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => xaT n i ≤ u ∧ l ≤ xbw n i)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory
open scoped Topology
noncomputable def xbB (B j : ℕ) (a b T t : ℝ)
    (g h : (xaa B → Bool) → ℝ) (w₁ w₂ w₃ : ℝ → ℝ)
    (k : ℤ) (θ : ℝ) : ℂ :=
  xaN B a b (Real.exp ((k : ℝ)*t)) (xaK (xaa B) g) w₁ θ*
    xaN B a b (Real.exp ((k : ℝ)*t)) (xaK (xaa B) h) w₂ (-θ)*
    xbl B (Real.exp ((k : ℝ)*t)/T) (-(j : ℝ)*θ) w₃
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaO {A : Type*} [Fintype A]
    (μ : A → ℝ) (K : A → A → ℝ) (u v : A → ℝ) : ℝ :=
  ∑ a, μ a*u a*xbb μ K v a
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
def xdH (A : Type*) : A × (ZMod 1)ˣ ≃ A where
  toFun := Prod.fst
  invFun a := (a, 1)
  left_inv a := by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
noncomputable def xbG {A : Type*} [DecidableEq A]
    (B : ℕ) (lower upper : A → ℝ) (n : ℕ) : Option A :=
  (xcB B 1 lower upper n).map (xdH A)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology NNReal
noncomputable def xaP (m B : ℕ)
    (f : (xaa B → Bool) → ℝ) :
    Fin m × Fin (xam m B) → ℝ :=
  xby (xan (xaa B)) (fun _ => xap (xab m B))
    (xbH (xaa B)
      (xbG B (xbD m (xam m B))
        (xbF m (xam m B)))) f
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
noncomputable def xaM {D R : Type*} [Fintype R]
    (u : D × R → ℝ) (a : D × R) : ℝ := xbA (fun r => u (a.1,r))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xbC (m B : ℕ) (t L U : ℝ) (k : ℤ) :
    Finset (Fin (xab m B)) :=
  xcv (xab m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xbV
    (hMP : PI.xao) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 1/(q.totient : ℝ) ≤ (q : ℝ)^(-1+ε) := by
  obtain ⟨K,hK,hbound⟩ := xbU hMP
  have hlim := ((xbf 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with q hboundq hsmall hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hφ0 : (0 : ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hlogpower : K*Real.log q ≤ (q : ℝ)^ε := by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ : 1/(q.totient : ℝ) ≤ K*Real.log q/q := by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundq q (by omega)
      (Nat.le_self_pow (by norm_num : 15 ≠ 0) q)
  calc
    _ ≤ K*Real.log q/q := hφ
    _ ≤ (q : ℝ)^ε/(q : ℝ) := div_le_div_of_nonneg_right hlogpower hq0.le
    _ = (q : ℝ)^ε/(q : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hq0]; congr 1; ring
theorem xdD
    (hMP : PI.xao) :
    Summable (fun q : ℕ => 1/(q.totient : ℝ)^2) := by
  have hbound := xbV hMP (by norm_num : (0 : ℝ) < 1/4)
  have hmaj : Summable (fun q : ℕ => (q : ℝ)^(-3/2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [hbound,eventually_ge_atTop 1] with q hq hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(q.totient : ℝ)^2)]
  calc
    _ = (1/(q.totient : ℝ))^2 := by ring
    _ ≤ ((q : ℝ)^(-1+(1/4 : ℝ)))^2 := pow_le_pow_left₀ (by positivity) hq 2
    _ = _ := by rw [← Real.rpow_mul_natCast hq0.le]; norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xde (j q : ℕ) : ℝ :=
  if q.Coprime j then (μ q : ℝ)/(q.totient : ℝ)^2 else 0
noncomputable def singularSeries (j : ℕ) : ℝ :=
  (j : ℝ)/j.totient * ∑' q, xde j q
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xaw (Q : ℕ) : ℝ :=
  ∑' k : ℕ, 1/((k+Q).totient : ℝ)^2
theorem xbN (Q : ℕ) : 0 ≤ xaw Q :=
  tsum_nonneg (fun _ => by positivity)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
noncomputable def xau (m B : ℕ) :
    Fin m × Fin (xam m B) ≃ Fin (xab m B) := finProdFinEquiv
noncomputable def xaz (m B : ℕ)
    (u v : Fin (xab m B) → ℝ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ) : ℝ :=
  ∑ i, ∑ k, u i*v k*K i k
noncomputable def xaq (m B : ℕ)
    (g : (xaa B → Bool) → ℝ) (i : Fin (xab m B)) : ℝ :=
  xap (xab m B)*
    xaM (xaP m B g) ((xau m B).symm i)
theorem xcd (m B : ℕ)
    (u v : Fin (xab m B) → ℝ)
    (U V : Fin m × Fin (xam m B) → ℝ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ)
    (hu : ∀ a, u (xau m B a) = xap (xab m B)*U a)
    (hv : ∀ a, v (xau m B a) = xap (xab m B)*V a) :
    xaz m B u v K =
      xaO (fun _ => xap (xab m B))
        (fun a b => K (xau m B a) (xau m B b)) U V := by
  unfold xaz xaO xbb
  rw [← (xau m B).sum_comp]
  apply sum_congr rfl
  intro a _
  rw [← (xau m B).sum_comp]
  simp only [hu,hv,mul_sum]
  apply sum_congr rfl
  intro b _
  ring
theorem xch (m B : ℕ)
    (g h : (xaa B → Bool) → ℝ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ) :
    xaz m B (xaq m B g) (xaq m B h) K =
      xaO (fun _ => xap (xab m B))
        (fun a b => K (xau m B a) (xau m B b))
        (xaM (xaP m B g))
        (xaM (xaP m B h)) := by
  apply xcd
  · intro a
    simp only [xaq,Equiv.symm_apply_apply]
  · intro a
    simp only [xaq,Equiv.symm_apply_apply]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
noncomputable def xaI (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
    (V : ℤ → Fin (xab m B) → Fin (xab m B) → ℝ)
    (i j : Fin (xab m B)) : ℝ :=
  (B : ℝ)*∑ k ∈ S, if i ∈ xbC m B t L U k ∧
    j ∈ xbC m B t L U k then V k i j else 0
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xaH (m B : ℕ) (t β : ℝ) (d : ℤ → ℝ)
    (w₁ w₂ w : ℝ → ℝ) (k : ℤ) (i j : Fin (xab m B)) : ℝ :=
  let zi := Real.exp ((B : ℝ)*xaT (xab m B) i)/Real.exp ((k : ℝ)*t)
  let zj := Real.exp ((B : ℝ)*xaT (xab m B) j)/Real.exp ((k : ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap ArithmeticFunction.Moebius
noncomputable def xbc (B j Q : ℕ) [NeZero j]
    (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
    (g h : (xaa B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  (B : ℂ)*∑ k ∈ S,
    xcr B j (Real.exp ((k : ℝ)*t)/T) Q
      (fun θ => xaN B a b (Real.exp ((k : ℝ)*t)) (xaK (xaa B) g) w₁ θ*
        xaN B a b (Real.exp ((k : ℝ)*t)) (xaK (xaa B) h) w₂ (-θ))
      (fun ξ => (d k : ℂ)*xdF w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable def xaL (B j : ℕ) (a b T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (xaa B → Bool) → ℝ)
    (w₁ w₂ w : ℝ → ℝ) : ℂ :=
  (B : ℂ)*∑ k ∈ S, (r k : ℂ)*(∫ θ in (0 : ℝ)..1,
    xbB B j a b T t g h w₁ w₂ w k θ)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
def BoxBound : Prop :=
  ∀ {D : ℝ} (hD : 0 ≤ D)
    {a b t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ M₀ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M₁) (hwb₂ : ∀ x, |w₂ x| ≤ M₂)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hwb₀ : ∀ x, |w x| ≤ M₀)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      ∀ d : ℤ → ℝ, (∀ k ∈ S, |d k| ≤ D) →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let K := xaI m B t (Real.log a) (Real.log b) S
        (xaH m B t (T/j) d w₁ w₂ w)
      T*‖xbc B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (xaz m B (xaq m B g) (xaq m B h) K : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*xaw (Q+1)+δ*(T/j)*singularSeries j
def PeriodBound : Prop :=
  ∀ {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ R : ℝ}
    (hR : 0 ≤ R)
    (hM0 : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, |w₁ x| ≤ M) (hw₂ : ∀ x, |w₂ x| ≤ M)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0),
    ∃ c : ℕ → ℝ, c 0 = xal (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T : ℝ, 0 < T → η*T ≤ B → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      T*‖xaL B j a b T t S r g h w₁ w₂ w-
        xbc B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w‖ ≤ ε B
theorem xdL
    (hSD : BoxBound)
    (hSW : PeriodBound)
    (hM : PI.xai)
    (hMP : PI.xao)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = xal (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := xaI m B t (Real.log a) (Real.log b) S
        (xaH m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*‖xaL B j a b T t S r g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (xaz m B (xaq m B g) (xaq m B h) K : ℂ)‖ ≤
        ε B+C*(T/j)*((j : ℝ)/j.totient)*xaw (Q+1)+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,ε₁,hε₁,hperiod⟩ := hSW ha hab hl hlu ht hη w₁ w₂ w w' hR hMb hM₀ hD₀
    hwb₁ hwb₂ hw hw' hwb hwd hsupp
  obtain ⟨D,L,hD,_,hden⟩ := xci hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  obtain ⟨C,hC,ε₂,hε₂,hcoarse⟩ := hSD
    (mul_nonneg hR hD) ha hab ht hη w₁ w₂ w₁' w₂' w hMb hMb hD₁ hD₂ hM₀
    hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hwb hs₁ hs₂
  refine ⟨c,hc,hcpos,H,C,hC,fun B => ε₁ B+ε₂ B,by simpa using hε₁.add hε₂,?_⟩
  intro δ hδ
  obtain ⟨m,hm,hcoarseB⟩ := hcoarse δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hperiod,hcoarseB,hden,eventually_ge_atTop 1] with B hp hcB hd hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have hjB : j ≤ B := (Nat.le_mul_of_pos_right j hQ).trans hscale
  have hscale' : η*T ≤ (B : ℝ) := hlag.trans (by exact_mod_cast hjB)
  have hp' := hp T hT hscale' S hbox hlog r hr j Q hcut g h hg hh
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hrd : ∀ k ∈ S, |r k*xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)| ≤ R*D := by
    intro k hk
    rw [abs_mul]
    apply mul_le_mul (hr k hk) _ (abs_nonneg _) hR
    apply hd.1
    apply (le_div_iff₀ hBpos).mpr
    nlinarith [(hlog k hk).1]
  have hc' := hcB j Q hQ hscale T hT hlag S hbox
    (fun k => r k*xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)) hrd g h hg hh
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (xaL B j a b T t S r g h w₁ w₂ w)
    (xbc B j Q a b T t S
      (fun k => r k*xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
      g h w₁ w₂ w)
    (((singularSeries j : ℂ)/j)*
      (xaz m B (xaq m B g) (xaq m B h)
        (xaI m B t (Real.log a) (Real.log b) S
          (xaH m B t (T/j)
            (fun k => r k*xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
            w₁ w₂ w)) : ℂ))
  have he := (mul_le_mul_of_nonneg_left htri hT.le).trans_eq (mul_add _ _ _)
  exact (he.trans (add_le_add hp' hc')).trans_eq (by ring)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xdE
    (hMP : PI.xao) :
    Summable (fun q : ℕ => (q : ℝ)^(1/4 : ℝ)/(q.totient : ℝ)^2) := by
  have hbound := xbV hMP (by norm_num : (0 : ℝ) < 1/8)
  have hmaj : Summable (fun q : ℕ => (q : ℝ)^(-(3/2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [hbound,eventually_ge_atTop 1] with q hq hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^(1/4 : ℝ)/(q.totient : ℝ)^2)]
  calc
    _ = (q : ℝ)^(1/4 : ℝ)*(1/(q.totient : ℝ))^2 := by ring
    _ ≤ (q : ℝ)^(1/4 : ℝ)*((q : ℝ)^(-1+(1/8 : ℝ)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_add hq0]; norm_num
theorem xdf
    (hMP : PI.xao) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Q : ℕ, 0 < Q →
      xaw Q ≤ A*(Q : ℝ)^(-(1/4 : ℝ)) := by
  let f := fun q : ℕ => (q : ℝ)^(1/4 : ℝ)/(q.totient : ℝ)^2
  have hf : Summable f := xdE hMP
  refine ⟨∑' q, f q,tsum_nonneg (fun _ => by dsimp [f]; positivity),?_⟩
  intro Q hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have htail : Summable (fun k : ℕ => 1/((k+Q).totient : ℝ)^2) :=
    (xdD hMP).comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hftail : Summable (fun k : ℕ => f (k+Q)) :=
    hf.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hmul : (Q : ℝ)^(1/4 : ℝ)*xaw Q ≤ ∑' q, f q := by
    calc
      _ = ∑' k : ℕ, (Q : ℝ)^(1/4 : ℝ)*(1/((k+Q).totient : ℝ)^2) := by
        rw [tsum_mul_left]; rfl
      _ ≤ ∑' k : ℕ, f (k+Q) := by
        apply (htail.mul_left _).tsum_le_tsum _ hftail
        intro k
        dsimp [f]
        rw [div_eq_mul_inv,one_div]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow hQr.le (by exact_mod_cast (Nat.le_add_left Q k)) (by norm_num)
      _ ≤ ∑' q, f q := by
        have he := hf.sum_add_tsum_nat_add Q
        have hp : 0 ≤ ∑ q ∈ range Q, f q := sum_nonneg (fun _ _ => by dsimp [f]; positivity)
        linarith
  have hdiv : xaw Q ≤ (∑' q, f q) / (Q : ℝ)^(1/4 : ℝ) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hQr (1/4 : ℝ))).mpr
      ((_root_.mul_comm _ _).trans_le hmul)
  simpa only [Real.rpow_neg hQr.le,div_eq_mul_inv] using hdiv
theorem xdg
    (hMP : PI.xao) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j Q : ℕ, 0 < j → j ≤ B → (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ((j : ℝ)/j.totient)*xaw (Q+1) ≤ ε B := by
  obtain ⟨A,hA,hpower⟩ := xdf hMP
  obtain ⟨K,hK,htotient⟩ := xbU hMP
  refine ⟨fun B => K*A*(Real.log B/(B : ℝ)^(1/10 : ℝ)),?_,?_⟩
  · have hlim := ((xbf 1 (by norm_num : (0 : ℝ) < 1/10)).const_mul
      (K*A)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using hlim
  filter_upwards [htotient,eventually_ge_atTop 1] with B htot hB
  intro j Q hj hjB hQ
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hφ : (0 : ℝ) < j.totient := by exact_mod_cast Nat.totient_pos.mpr hj
  have hjpow : j ≤ B^15 := hjB.trans (le_self_pow₀ hB (by decide : 15 ≠ 0))
  have hratio : (j : ℝ)/j.totient ≤ K*Real.log B :=
    (div_le_iff₀ hφ).mpr (htot j hj hjpow)
  have hQ' : (B : ℝ)^(2/5 : ℝ) ≤ (Q+1 : ℕ) :=
    hQ.trans (by exact_mod_cast Nat.le_succ Q)
  have hdecay : ((Q+1 : ℕ) : ℝ)^(-(1/4 : ℝ)) ≤ (B : ℝ)^(-(1/10 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hBr (2/5 : ℝ)) hQ'
      (by norm_num : -(1/4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hBr.le] at hh
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ (K*Real.log B)*(A*((Q+1 : ℕ) : ℝ)^(-(1/4 : ℝ))) :=
      mul_le_mul hratio (hpower (Q+1) (by omega)) (xbN _)
        (mul_nonneg hK.le (Real.log_nonneg hB1))
    _ ≤ (K*Real.log B)*(A*(B : ℝ)^(-(1/10 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay hA)
        (mul_nonneg hK.le (Real.log_nonneg hB1))
    _ = _ := by rw [Real.rpow_neg hBr.le]; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
theorem xdM
    (hSD : BoxBound)
    (hSW : PeriodBound)
    (hM : PI.xai)
    (hMP : PI.xao)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = xal (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := xaI m B t (Real.log a) (Real.log b) S
        (xaH m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*‖xaL B j a b T t S r g h w₁ w₂ w-
        ((singularSeries j : ℂ)/j)*
          (xaz m B (xaq m B g) (xaq m B h) K : ℂ)‖ ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,C,hC,ε₁,hε₁,hcompare⟩ := xdL
    hSD hSW hM hMP ha hab hl hlu ht hη w₁ w₂ w₁' w₂' w w'
    hR hMb hD₁ hD₂ hM₀ hD₀ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂ hw hw' hwb hwd hsupp
  obtain ⟨ε₂,hε₂,htail⟩ := xdg hMP
  refine ⟨c,hc,hcpos,H,fun B => ε₁ B+(C/η)*ε₂ B,?_,?_⟩
  · simpa using hε₁.add (hε₂.const_mul (C/η))
  intro δ hδ
  obtain ⟨m,hm,hcompareB⟩ := hcompare δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hcompareB,htail] with B hcB htB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hjB : j ≤ B := (Nat.le_mul_of_pos_right j hQ).trans hscale
  have hratio : T/(j : ℝ) ≤ 1/η := by
    apply (div_le_div_iff₀ hjr hη).mpr
    simpa only [one_mul,mul_one,mul_comm] using hlag
  have ht' := htB j Q hj hjB hcut
  have hpos : 0 ≤ ((j : ℝ)/j.totient)*xaw (Q+1) :=
    mul_nonneg (by positivity) (xbN _)
  have herror : C*(T/j)*((j : ℝ)/j.totient)*xaw (Q+1) ≤ (C/η)*ε₂ B := by
    calc
      _ = C*(T/j)*(((j : ℝ)/j.totient)*xaw (Q+1)) := by ring
      _ ≤ C*(1/η)*(((j : ℝ)/j.totient)*xaw (Q+1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC) hpos
      _ ≤ C*(1/η)*ε₂ B := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by ring
  have hfinal := hcB j Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only at hfinal
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
noncomputable def xaW (B j : ℕ) (a b l u T t : ℝ)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (xaa B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ) : ℝ :=
  B*∑ k ∈ S, r k*
    ∑ c ∈ Ioc ⌊l*(Real.exp ((k : ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k : ℝ)*t)/T)⌋₊,
    ∑ n₂ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
    ∑ n₁ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
      if n₁ = n₂+j*c then
        (xbk (xaa B) (xaK (xaa B) g) n₁*
          w₁ (n₁/Real.exp ((k : ℝ)*t)))*
        (xbk (xaa B) (xaK (xaa B) h) n₂*
          w₂ (n₂/Real.exp ((k : ℝ)*t)))*
        (xaZ B c*w (c/(Real.exp ((k : ℝ)*t)/T)))
      else 0
theorem xdJ (B j : ℕ) {a b l u T t : ℝ}
    (hT : 0 < T) (hl : 0 < l) (hlu : l ≤ u)
    (S : Finset ℤ) (r : ℤ → ℝ) (g h : (xaa B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    xaL B j a b T t S r g h w₁ w₂ w =
      (xaW B j a b l u T t S r g h w₁ w₂ w : ℂ) := by
  classical
  have hcoeff (X : ℝ) (hX : 0 < X) (θ : ℝ) :
      xbl B X θ w =
        xaC (Ioc ⌊l*X⌋₊ ⌊u*X⌋₊)
          (fun c => (xaZ B c*w (c/X) : ℝ)) θ := by
    unfold xbl xaC
    rw [xdI hl.le hlu hX hsupp _
      (by intro n hn; simp [hn])]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  unfold xaL xaW
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  congr 1
  have hX : 0 < Real.exp ((k : ℝ)*t)/T := div_pos (Real.exp_pos _) hT
  simp only [xbB,xaN]
  simp_rw [hcoeff _ hX]
  rw [xcp]
  simp only [apply_ite,Complex.ofReal_mul,Complex.ofReal_zero]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbK (m B : ℕ) (x : xaa B → Bool)
    (a : Fin m × Fin (xam m B)) : ℝ :=
  xbH (xaa B)
    (xbG B (xbD m (xam m B))
      (xbF m (xam m B))) x a
noncomputable def xax (m B : ℕ) (d : Fin m)
    (x : xaa B → Bool) : ℝ :=
  (∑ r : Fin (xam m B), xbK m B x (d,r))/xap m
theorem xbs {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    0 < xam m B := by
  have h := xbu hm hB
  rw [xbt] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)
theorem xce {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    xap (xab m B)*(xam m B : ℝ) = xap m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk0 : (xam m B : ℝ) ≠ 0 := by
    exact_mod_cast (xbs hm hB).ne'
  unfold xap
  rw [xbt,Nat.cast_mul]
  field_simp
theorem xbE {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g : (xaa B → Bool) → ℝ)
    (a : Fin m × Fin (xam m B)) :
    xaM (xaP m B g) a =
      ∑ x, xan (xaa B) x*g x*xax m B a.1 x := by
  have hm0 := (xbv hm).ne'
  have hδ0 := (xbv (xbu hm hB)).ne'
  have hk0 : (xam m B : ℝ) ≠ 0 := by
    exact_mod_cast (xbs hm hB).ne'
  have he := xce hm hB
  unfold xaM xbA xaP xby xax
  simp only [Fintype.card_fin]
  change ((∑ r : Fin (xam m B),
      (∑ x, xan (xaa B) x*xbK m B x (a.1,r)*g x)/
        xap (xab m B))/(xam m B : ℝ)) = _
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r _
  rw [← he]
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbd {D R : Type*} [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) (d e : D) : ℝ :=
  δ^2*∑ r, ∑ s, K (d,r) (e,s)
theorem xcs {D R : Type*} [Fintype D] [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) (u v : D → ℝ) :
    xaO (fun _ => δ) K (fun a => u a.1) (fun a => v a.1) =
      ∑ d, ∑ e, xbd δ K d e*u d*v e := by
  simp only [xaO,xbb,Fintype.sum_prod_type,
    xbd,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring
noncomputable def xbg (m B : ℕ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ) :
    Fin m → Fin m → ℝ :=
  xbd (xap (xab m B))
    (fun a b => K (xau m B a) (xau m B b))
noncomputable def xaQ (m B : ℕ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ)
    (x y : xaa B → Bool) : ℝ :=
  ∑ d, ∑ e, xbg m B K d e*
    xax m B d x*xax m B e y
theorem xcg {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g h : (xaa B → Bool) → ℝ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ) :
    xaz m B (xaq m B g) (xaq m B h) K =
      ∑ d, ∑ e, xbg m B K d e*
        (∑ x, xan (xaa B) x*g x*xax m B d x)*
        (∑ y, xan (xaa B) y*h y*xax m B e y) := by
  rw [xch]
  rw [funext (fun a => xbE hm hB g a),
    funext (fun a => xbE hm hB h a)]
  exact xcs (D := Fin m) (R := Fin (xam m B))
    (xap (xab m B))
    (fun a b => K (xau m B a) (xau m B b))
    (fun d => ∑ x, xan (xaa B) x*g x*xax m B d x)
    (fun e => ∑ y, xan (xaa B) y*h y*xax m B e y)
theorem xdB {X Y D E : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype E]
    (f : X → Y → D → E → ℝ) :
    (∑ x, ∑ y, ∑ d, ∑ e, f x y d e) = ∑ d, ∑ e, ∑ x, ∑ y, f x y d e := by
  calc
    _ = ∑ x, ∑ d, ∑ y, ∑ e, f x y d e := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ d, ∑ x, ∑ y, ∑ e, f x y d e := sum_comm
    _ = ∑ d, ∑ x, ∑ e, ∑ y, f x y d e := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
theorem xcG (m B : ℕ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ)
    (g h : (xaa B → Bool) → ℝ) :
    (∑ x, ∑ y, xan (xaa B) x*xan (xaa B) y*
      g x*h y*xaQ m B K x y) =
      ∑ d, ∑ e, xbg m B K d e*
        (∑ x, xan (xaa B) x*g x*xax m B d x)*
        (∑ y, xan (xaa B) y*h y*xax m B e y) := by
  simp only [xaQ,mul_sum,sum_mul]
  rw [xdB]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
theorem xcf {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g h : (xaa B → Bool) → ℝ)
    (K : Fin (xab m B) → Fin (xab m B) → ℝ) :
    xaz m B (xaq m B g) (xaq m B h) K =
      ∑ x, ∑ y, xan (xaa B) x*xan (xaa B) y*
        g x*h y*xaQ m B K x y := by
  rw [xcg hm hB,xcG]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
theorem xdK
    (hSD : BoxBound)
    (hSW : PeriodBound)
    (hM : PI.xai)
    (hMP : PI.xao)
    {a b l u t η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η)
    (w₁ w₂ w₁' w₂' : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (w' : ℝ → ℝ)
    {M D₁ D₂ M₀ D₀ R : ℝ} (hR : 0 ≤ R) (hMb : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hM₀ : 0 ≤ M₀) (hD₀ : 0 ≤ D₀)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (hw₂ : ∀ x, HasDerivAt w₂ (w₂' x) x)
    (hwb₁ : ∀ x, |w₁ x| ≤ M) (hwb₂ : ∀ x, |w₂ x| ≤ M)
    (hwd₁ : ∀ x, |w₁' x| ≤ D₁) (hwd₂ : ∀ x, |w₂' x| ≤ D₂)
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x, |w x| ≤ M₀) (hwd : ∀ x, |w' x| ≤ D₀)
    (hsupp : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = xal (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := xaI m B t (Real.log a) (Real.log b) S
        (xaH m B t (T/j) (fun k => r k*d k) w₁ w₂ w)
      T*|xaW B j a b l u T t S r g h w₁ w₂ w-
        (singularSeries j/(j : ℝ))*
          (∑ x, ∑ y, xan (xaa B) x*xan (xaa B) y*
            g x*h y*xaQ m B K x y)| ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨c,hc,hcpos,H,ε,hε,hcompare⟩ := xdM
    hSD hSW hM hMP ha hab hl hlu ht hη w₁ w₂ w₁' w₂' w w'
    hR hMb hD₁ hD₂ hM₀ hD₀ hw₁ hw₂ hwb₁ hwb₂ hwd₁ hwd₂ hs₁ hs₂ hw hw' hwb hwd hsupp
  refine ⟨c,hc,hcpos,H,ε,hε,?_⟩
  intro δ hδ
  obtain ⟨m,hm,hcompareB⟩ := hcompare δ hδ
  refine ⟨m,hm,?_⟩
  filter_upwards [hcompareB,eventually_gt_atTop 0] with B hcB hB
  intro j _ Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only
  have he := hcB j Q hQ hscale hcut T hT hlag S hbox hlog r hr g h hg hh
  dsimp only at he
  rw [xdJ B j hT hl hlu S r g h w₁ w₂ w hsupp,
    xcf hm hB] at he
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped SchwartzMap
theorem xbj (w : 𝓢(ℝ,ℝ)) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ (∀ x, |w x| ≤ M) ∧
      (∀ x, |deriv w x| ≤ D) ∧ Continuous (deriv w) := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 w,
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ w),
    apply_nonneg _ _,apply_nonneg _ _,?_,?_,?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ w x
  · intro x
    simpa only [Real.norm_eq_abs,SchwartzMap.derivCLM_apply] using
      SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ w) x
  · exact (SchwartzMap.derivCLM ℝ ℝ w).continuous
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
theorem xdb
    (hSD : BoxBound)
    (hSW : PeriodBound)
    (hM : PI.xai)
    (hMP : PI.xao)
    {a b l u t η R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 0 < l) (hlu : l ≤ u)
    (ht : 0 < t) (hη : 0 < η) (hR : 0 ≤ R)
    (w₁ w₂ w : 𝓢(ℝ,ℝ))
    (hs₁ : ∀ x, x ≤ a ∨ b < x → w₁ x = 0)
    (hs₂ : ∀ x, x ≤ a ∨ b < x → w₂ x = 0)
    (hs₃ : ∀ x, x ≤ l ∨ u < x → w x = 0) :
    ∃ c : ℕ → ℝ, c 0 = xal (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ j : ℕ, [NeZero j] → ∀ Q : ℕ, 0 < Q → j*Q ≤ B →
      (B : ℝ)^(2/5 : ℝ) ≤ Q →
      ∀ T : ℝ, 0 < T → η*T ≤ j → ∀ S : Finset ℤ,
      (∀ k ∈ S, (k : ℝ)*t ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B)) →
      (∀ k ∈ S, Real.log (Real.exp ((k : ℝ)*t)/T) ∈
        Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B)) →
      ∀ r : ℤ → ℝ, (∀ k ∈ S, |r k| ≤ R) →
      ∀ g h : (xaa B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      let d := fun k : ℤ => r k*xat c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
      let K := xaI m B t (Real.log a) (Real.log b) S
        (xaH m B t (T/j) d w₁ w₂ w)
      T*|xaW B j a b l u T t S r g h w₁ w₂ w-
        (singularSeries j/(j : ℝ))*
          (∑ x, ∑ y, xan (xaa B) x*xan (xaa B) y*
            g x*h y*xaQ m B K x y)| ≤
        ε B+δ*(T/j)*singularSeries j := by
  obtain ⟨M₁,D₁,hM₁,hD₁,hv₁,hd₁,_⟩ := xbj w₁
  obtain ⟨M₂,D₂,hM₂,hD₂,hv₂,hd₂,_⟩ := xbj w₂
  obtain ⟨M₀,D₀,hM₀,hD₀,hv₀,hd₀,hc₀⟩ := xbj w
  exact xdK hSD hSW hM hMP
    ha hab hl hlu ht hη w₁ w₂ (deriv w₁) (deriv w₂) w (deriv w) hR
    (add_nonneg hM₁ hM₂) hD₁ hD₂ hM₀ hD₀ w₁.hasDerivAt w₂.hasDerivAt
    (fun x => (hv₁ x).trans (le_add_of_nonneg_right hM₂))
    (fun x => (hv₂ x).trans (le_add_of_nonneg_left hM₁)) hd₁ hd₂ hs₁ hs₂
    w.hasDerivAt hc₀ hv₀ hd₀ hs₃
end JD
end OAI

open OAI.JD OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
theorem OMA.solution : OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro hr hp hb hu
  rw [grid.choose_spec,box.choose_spec,st.choose_spec,series.choose_spec] at hb
  rw [grid.choose_spec,period.choose_spec,leading.choose_spec] at hu
  have hbox : BoxBound := by
    intro D hD a b t v ha hab ht hv x y z q w M N L K G
    exact hb D a b t v hD ha hab ht hv x y z q w M N L K G
  have hper : PeriodBound := by
    intro a b l u t v ha hab hl hlu ht hv x y w z M N L R
    exact hu a b l u t v ha hab hl hlu ht hv x y w z M N L R
  rw [grid.choose_spec,feature.choose_spec,series.choose_spec,leading.choose_spec]
  intro a b l u t v R
  exact xdb hbox hper hr hp
    (a := a) (b := b) (l := l) (u := u) (t := t) (η := v) (R := R)
