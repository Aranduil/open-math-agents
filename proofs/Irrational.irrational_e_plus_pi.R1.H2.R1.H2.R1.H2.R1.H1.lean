import OMAReductions.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1_H1

lemma floor_ne (x : ℝ) (a : ℤ) (hl : (a : ℝ) ≤ x)
    (hu : 601 * (x - a) < 599) :
    ⌊((600 : ℕ) + 1 : ℝ) * Int.fract x⌋ ≠ ((600 : ℕ) : ℤ) - 1 := by
  have ha : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨hl, by linarith⟩
  apply ne_of_lt
  rw [Int.floor_lt, Int.fract, ha]
  push_cast
  linarith

lemma machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h₁ := Real.arctan_add (x := 1 / 5) (y := 1 / 5) (by norm_num)
  have h₂ := Real.arctan_add (x := 5 / 12) (y := 5 / 12) (by norm_num)
  have h₃ := Real.arctan_add (x := 1) (y := 1 / 239) (by norm_num)
  norm_num [Real.arctan_one] at h₁ h₂ h₃
  linarith

def scale : ℕ := 10 ^ 1450

def term (q k : ℕ) : ℕ := scale / ((2 * k + 1) * q ^ (2 * k + 1))

def pairs (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pairs q k + (term q (2 * k) - term q (2 * k + 1))

def approxPi : ℕ := 16 * pairs 5 525 - 4 * pairs 239 155

def witness : ℕ := Nat.factorial 600 * approxPi / scale

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
lemma numerical : witness * scale + Nat.factorial 600 * 30000 ≤ Nat.factorial 600 * approxPi ∧
    601 * (Nat.factorial 600 * (approxPi + 30000)) < (601 * witness + 599) * scale ∧
    4 * pairs 239 155 ≤ 16 * pairs 5 525 ∧
    scale ≤ 5 ^ (4 * 525 + 1) ∧ scale ≤ 239 ^ (4 * 155 + 1) := by
  decide +kernel

open Filter
open scoped Topology

def den (q k : ℕ) : ℕ := (2 * k + 1) * q ^ (2 * k + 1)

noncomputable def actual (q k : ℕ) : ℝ := (scale : ℝ) / (den q k : ℝ)

noncomputable def altSum (q N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * actual q k

lemma scale_pos : 0 < scale := by
  unfold scale
  exact Nat.pow_pos (by norm_num)

lemma den_pos {q : ℕ} (hq : 1 < q) (k : ℕ) : 0 < den q k := by
  unfold den
  positivity

lemma den_mono {q : ℕ} (hq : 1 < q) : Monotone (den q) := by
  intro i j hij
  unfold den
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

lemma actual_anti {q : ℕ} (hq : 1 < q) : Antitone (actual q) := by
  intro i j hij
  unfold actual
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
  · exact_mod_cast den_pos hq i
  · exact_mod_cast den_mono hq hij

lemma term_anti {q : ℕ} (hq : 1 < q) : Antitone (term q) := by
  intro i j hij
  change scale / den q j ≤ scale / den q i
  apply (Nat.le_div_iff_mul_le (den_pos hq i)).2
  exact le_trans (Nat.mul_le_mul_left _ (den_mono hq hij))
    (Nat.div_mul_le_self scale (den q j))

lemma term_bounds {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (term q k : ℝ) ≤ actual q k ∧ actual q k < (term q k : ℝ) + 1 := by
  have hd : (0 : ℝ) < den q k := by exact_mod_cast den_pos hq k
  have h₁ : term q k * den q k ≤ scale := Nat.div_mul_le_self scale (den q k)
  have h₂ : scale < (term q k + 1) * den q k := by
    apply lt_of_not_ge
    intro h
    exact Nat.not_succ_le_self (term q k) ((Nat.le_div_iff_mul_le (den_pos hq k)).2 h)
  unfold actual
  constructor
  · apply (le_div_iff₀ hd).2
    exact_mod_cast h₁
  · apply (div_lt_iff₀ hd).2
    exact_mod_cast h₂

lemma alt_odd (q k : ℕ) :
    altSum q (2 * k + 1) = altSum q (2 * k) + actual q (2 * k) := by
  have he : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  unfold altSum
  rw [Finset.sum_range_succ, he, one_mul]

lemma alt_step (q k : ℕ) :
    altSum q (2 * (k + 1)) = altSum q (2 * k) + actual q (2 * k) -
      actual q (2 * k + 1) := by
  have he : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  unfold altSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, he]
  ring

lemma alt_limit {q : ℕ} (hq : 1 < q) :
    Tendsto (altSum q) atTop (𝓝 ((scale : ℝ) * Real.arctan (1 / (q : ℝ)))) := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : ‖(1 : ℝ) / q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).2 hqr
  have hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * actual q k)
      ((scale : ℝ) * Real.arctan (1 / (q : ℝ))) := by
    refine ((Real.hasSum_arctan hx).mul_left (scale : ℝ)).congr_fun (fun k => ?_)
    unfold actual den
    push_cast
    simp only [div_pow, one_pow, div_eq_mul_inv, one_mul, mul_inv]
    ring
  exact hs.tendsto_sum_nat

lemma alternating_bounds {q : ℕ} (hq : 1 < q) (m : ℕ) :
    altSum q (2 * m) ≤ (scale : ℝ) * Real.arctan (1 / (q : ℝ)) ∧
    (scale : ℝ) * Real.arctan (1 / (q : ℝ)) ≤ altSum q (2 * m + 1) := by
  have he : Monotone (fun k : ℕ => altSum q (2 * k)) := by
    apply monotone_nat_of_le_succ
    intro k
    change altSum q (2 * k) ≤ altSum q (2 * (k + 1))
    rw [alt_step]
    linarith [actual_anti hq (Nat.le_succ (2 * k))]
  have ho : Antitone (fun k : ℕ => altSum q (2 * k + 1)) := by
    apply antitone_nat_of_succ_le
    intro k
    change altSum q (2 * (k + 1) + 1) ≤ altSum q (2 * k + 1)
    rw [alt_odd, alt_odd, alt_step]
    have h := actual_anti hq (show 2 * k + 1 ≤ 2 * (k + 1) by omega)
    linarith
  have te : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun k hk => by omega⟩
  have to' : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun k hk => by omega⟩
  constructor
  · apply ge_of_tendsto ((alt_limit hq).comp te)
    exact eventually_atTop.2 ⟨m, fun k hk => he hk⟩
  · apply le_of_tendsto ((alt_limit hq).comp to')
    exact eventually_atTop.2 ⟨m, fun k hk => ho hk⟩

lemma pair_bounds {q : ℕ} (hq : 1 < q) (m : ℕ) :
    (pairs q m : ℝ) - m ≤ altSum q (2 * m) ∧
    altSum q (2 * m) ≤ (pairs q m : ℝ) + m := by
  induction m with
  | zero => simp [pairs, altSum]
  | succ m ih =>
    have ht := term_anti hq (Nat.le_succ (2 * m))
    obtain ⟨ha, hb⟩ := term_bounds hq (2 * m)
    obtain ⟨hc, hd⟩ := term_bounds hq (2 * m + 1)
    rw [alt_step, pairs, Nat.cast_add, Nat.cast_sub ht, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

lemma atan_bounds {q m : ℕ} (hq : 1 < q) (ht : scale ≤ q ^ (4 * m + 1)) :
    (pairs q m : ℝ) - m ≤ (scale : ℝ) * Real.arctan (1 / (q : ℝ)) ∧
    (scale : ℝ) * Real.arctan (1 / (q : ℝ)) ≤ (pairs q m : ℝ) + m + 1 := by
  have hd : scale ≤ den q (2 * m) := by
    unfold den
    rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
    exact ht.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hr : actual q (2 * m) ≤ 1 := by
    unfold actual
    apply (div_le_one (by exact_mod_cast den_pos hq (2 * m))).2
    exact_mod_cast hd
  obtain ⟨hl, hu⟩ := alternating_bounds hq m
  obtain ⟨pl, pu⟩ := pair_bounds hq m
  rw [alt_odd] at hu
  exact ⟨pl.trans hl, by linarith⟩

lemma scaled_pi : (approxPi : ℝ) - 30000 ≤ (scale : ℝ) * Real.pi ∧
    (scale : ℝ) * Real.pi ≤ (approxPi : ℝ) + 30000 := by
  obtain ⟨_, _, hp, h₅, h₂₃₉⟩ := numerical
  obtain ⟨l₅, u₅⟩ := atan_bounds (q := 5) (m := 525) (by norm_num) h₅
  obtain ⟨l₂₃₉, u₂₃₉⟩ := atan_bounds (q := 239) (m := 155) (by norm_num) h₂₃₉
  unfold approxPi
  rw [Nat.cast_sub hp, machin]
  push_cast at *
  constructor <;> nlinarith only [l₅, u₅, l₂₃₉, u₂₃₉]

lemma combine (s f p a x : ℝ) (hs : 0 < s) (hf : 0 ≤ f)
    (hl : a * s + f * 30000 ≤ f * p)
    (hu : 601 * (f * (p + 30000)) < (601 * a + 599) * s)
    (h₁ : p - 30000 ≤ s * x) (h₂ : s * x ≤ p + 30000) :
    a ≤ f * x ∧ 601 * (f * x - a) < 599 := by
  constructor
  · apply le_of_mul_le_mul_right _ hs
    nlinarith only [hl, mul_le_mul_of_nonneg_left h₁ hf]
  · apply lt_of_mul_lt_mul_right _ hs.le
    nlinarith only [hu, mul_le_mul_of_nonneg_left h₂ hf]

lemma pi_certificate : ∃ a : ℤ, (a : ℝ) ≤ ((600 : ℕ).factorial : ℝ) * Real.pi ∧
    601 * (((600 : ℕ).factorial : ℝ) * Real.pi - a) < 599 := by
  obtain ⟨hl, hu, _⟩ := numerical
  refine ⟨(witness : ℤ), ?_⟩
  rw [Int.cast_natCast]
  apply combine (scale : ℝ) _ (approxPi : ℝ) _ _
  · exact_mod_cast scale_pos
  · positivity
  · exact_mod_cast hl
  · exact_mod_cast hu
  · exact scaled_pi.1
  · exact scaled_pi.2

end OMA.P_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1_H2_R1_H2_R1.H1
  intro B _ hB
  obtain ⟨a, hl, hu⟩ := pi_certificate
  exact ⟨600, hB, floor_ne _ a hl hu⟩