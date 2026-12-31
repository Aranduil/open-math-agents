import OMAReductions.R_Erdos312_erdos_312_R3
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @Qwert-ly

/-!
# Reduction of `Erdos312.erdos_312.R3.H2` to semiprime and higher-composite expander families

Splits the composite reciprocal-sum target into two structured finite-cutoff classes (`H1` for
semiprimes, `H2` for composites with at least three prime factors counted with multiplicity),
enforcing a simultaneous submultiset expansion inequality via submodular score maximization.
-/

namespace OMA.R_Erdos312_erdos_312_R3_H2_R1

open scoped Classical

-- One charge for each denominator, one for each cofactor obtained by
-- removing a prime, and one for each divisor. All are charged only once
-- per kind, regardless of how many incident denominators survive.

/-- Semiprimes, including squares of primes. -/
def H1 : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ) (C : Multiset ℕ),
    let m := fun X : Multiset ℕ => (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    let w := fun P : ℕ → Prop => ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹
    let q := fun X : Multiset ℕ =>
      w (fun d => d ∈ X) + w (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
      w (fun d => ∃ n ∈ X, d ∣ n)
    let L := 1 + (harmonic N : ℝ)
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
    (∀ n ∈ C, ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) →
    (∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) →
    (∀ B ≤ C, m C * (q C - q B) ≤ 6 * L * (m C - m B)) →
    A * L < m C →
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < m S ∧ m S ≤ 1

/-- Composites which are not products of two primes. -/
def H2 : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ) (C : Multiset ℕ),
    let m := fun X : Multiset ℕ => (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
    let w := fun P : ℕ → Prop => ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹
    let q := fun X : Multiset ℕ =>
      w (fun d => d ∈ X) + w (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
      w (fun d => ∃ n ∈ X, d ∣ n)
    let L := 1 + (harmonic N : ℝ)
    (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
    (∀ n ∈ C, ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r) →
    (∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) →
    (∀ B ≤ C, m C * (q C - q B) ≤ 6 * L * (m C - m B)) →
    A * L < m C →
    ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < m S ∧ m S ≤ 1

section Helpers

private noncomputable def mass (X : Multiset ℕ) : ℝ :=
  (X.map (fun n : ℕ => (n : ℝ)⁻¹)).sum

private noncomputable def budget (N : ℕ) : ℝ := 1 + (harmonic N : ℝ)

private noncomputable def weight (N : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 N).filter P, (d : ℝ)⁻¹

private noncomputable def cost (N : ℕ) (X : Multiset ℕ) : ℝ :=
  weight N (fun d => d ∈ X) + weight N (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X) +
  weight N (fun d => ∃ n ∈ X, d ∣ n)

private def semi (n : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ n = p * r

private lemma mass_add (X Y : Multiset ℕ) : mass (X + Y) = mass X + mass Y := by
  simp [mass]

private lemma mass_mono {X Y : Multiset ℕ} (h : X ≤ Y) : mass X ≤ mass Y := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  apply le_add_of_nonneg_right
  unfold mass
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨n, _, rfl⟩ := Multiset.mem_map.mp ha
  positivity

private lemma harmonic_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma budget_ge (N : ℕ) : 1 ≤ budget N := by
  rw [budget, harmonic_sum]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma weight_bounds (N : ℕ) (P : ℕ → Prop) :
    0 ≤ weight N P ∧ weight N P ≤ budget N := by
  rw [budget, harmonic_sum]
  unfold weight
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity,
    le_trans ?_ (le_add_of_nonneg_left zero_le_one)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)

private lemma cost_bounds (N : ℕ) (X : Multiset ℕ) :
    0 ≤ cost N X ∧ cost N X ≤ 3 * budget N := by
  obtain ⟨h₁, h₁'⟩ := weight_bounds N (fun d => d ∈ X)
  obtain ⟨h₂, h₂'⟩ := weight_bounds N (fun d => ∃ p : ℕ, Nat.Prime p ∧ d * p ∈ X)
  obtain ⟨h₃, h₃'⟩ := weight_bounds N (fun d => ∃ n ∈ X, d ∣ n)
  unfold cost
  constructor <;> linarith

/-- Simultaneous expansion for every submultiset, retaining at least half the mass.
The penalty uses the input mass, so the maximization is over a fixed functional. -/
private lemma extract (N : ℕ) (X : Multiset ℕ) (hx : 0 < mass X) :
    ∃ C ≤ X, mass X ≤ 2 * mass C ∧
      ∀ B ≤ C, mass C * (cost N C - cost N B) ≤ 6 * budget N * (mass C - mass B) := by
  let score := fun Y => 6 * budget N * mass Y - mass X * cost N Y
  let F := X.powerset.toFinset
  have memF : ∀ Y, Y ∈ F ↔ Y ≤ X := by
    intro Y
    simp only [F, Multiset.mem_toFinset, Multiset.mem_powerset]
  obtain ⟨C, hc, hmax⟩ := Finset.exists_max_image F score ⟨X, (memF X).mpr le_rfl⟩
  have hcx := (memF C).mp hc
  have hl : 0 < budget N := zero_lt_one.trans_le (budget_ge N)
  refine ⟨C, hcx, ?_, ?_⟩
  · have h := hmax X ((memF X).mpr le_rfl)
    unfold score at h
    refine le_of_mul_le_mul_left ?_ (show 0 < 3 * budget N by positivity)
    calc
      3 * budget N * mass X =
          6 * budget N * mass X - mass X * (3 * budget N) := by ring
      _ ≤ 6 * budget N * mass X - mass X * cost N X :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (cost_bounds N X).2 hx.le) _
      _ ≤ 6 * budget N * mass C - mass X * cost N C := h
      _ ≤ 6 * budget N * mass C := sub_le_self _ (mul_nonneg hx.le (cost_bounds N C).1)
      _ = 3 * budget N * (2 * mass C) := by ring
  · intro B hb
    have h := hmax B ((memF B).mpr (hb.trans hcx))
    unfold score at h
    by_cases hu : 0 ≤ cost N C - cost N B
    · refine (mul_le_mul_of_nonneg_right (mass_mono hcx) hu).trans ?_
      rw [mul_sub, mul_sub]
      linarith only [h]
    · have hcpos : 0 ≤ mass C := by
        have hz : mass 0 = 0 := by simp [mass]
        rw [← hz]
        exact mass_mono (Multiset.zero_le _)
      exact (mul_nonpos_of_nonneg_of_nonpos hcpos (lt_of_not_ge hu).le).trans
        (mul_nonneg (by positivity) (sub_nonneg.mpr (mass_mono hb)))

private lemma heavy (D : Multiset ℕ) :
    ∃ X ≤ D, mass D ≤ 2 * mass X ∧
      ((∀ n ∈ X, semi n) ∨ (∀ n ∈ X, ¬ semi n)) := by
  let U := D.filter semi
  let V := D.filter (fun n => ¬ semi n)
  have hs : mass U + mass V = mass D := by
    rw [← mass_add]
    unfold U V
    rw [Multiset.filter_add_not]
  by_cases hu : mass D ≤ 2 * mass U
  · exact ⟨U, Multiset.filter_le _ _, hu, Or.inl fun _ h => (Multiset.mem_filter.mp h).2⟩
  · exact ⟨V, Multiset.filter_le _ _, by linarith,
      Or.inr fun _ h => (Multiset.mem_filter.mp h).2⟩

/-- The entire integer-cutoff problem follows with loss four in the threshold. -/
private lemma integer_bound (h₁ : H1) (h₂ : H2) :
    ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ) (D : Multiset ℕ),
      (∀ n ∈ D, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
      (∀ n ∈ D, ∀ p : ℕ, Nat.Prime p → p ∣ n → D.count n < p) →
      4 * A * budget N < mass D →
      ∃ S ≤ D, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
  obtain ⟨a, ha, ua⟩ := h₁
  obtain ⟨b, hb, ub⟩ := h₂
  let A := max a b
  have haA : a ≤ A := le_max_left _ _
  have hbA : b ≤ A := le_max_right _ _
  have hA : 1 < A := ha.trans_le haA
  refine ⟨A, hA, ?_⟩
  intro N D hd hp ht
  have hl : 0 < budget N := zero_lt_one.trans_le (budget_ge N)
  have hA0 : 0 < A := zero_lt_one.trans hA
  obtain ⟨X, hxd, hx, hkind⟩ := heavy D
  have hx0 : 0 < mass X := by
    have h0 : 0 < 4 * A * budget N := by positivity
    linarith
  obtain ⟨C, hcx, hc, hexp⟩ := extract N X hx0
  have hcd := hcx.trans hxd
  have hmem : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N :=
    fun n hn => hd n (Multiset.mem_of_le hcd hn)
  have hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p :=
    fun n hn p hpr hdiv => (Multiset.count_le_of_le n hcd).trans_lt
      (hp n (Multiset.mem_of_le hcd hn) p hpr hdiv)
  have hm : A * budget N < mass C := by
    rw [mul_assoc 4 A] at ht
    linarith only [ht, hx, hc]
  have hit : ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
    rcases hkind with hu | hv
    · exact ua N C hmem (fun n hn => hu n (Multiset.mem_of_le hcx hn)) hcnt hexp
        ((mul_le_mul_of_nonneg_right haA hl.le).trans_lt hm)
    · exact ub N C hmem (fun n hn => hv n (Multiset.mem_of_le hcx hn)) hcnt hexp
        ((mul_le_mul_of_nonneg_right hbA hl.le).trans_lt hm)
  obtain ⟨S, hs, hw⟩ := hit
  exact ⟨S, hs.trans hcd, hw⟩

/-- A nonempty input with denominators at least two forces t > 1/2. -/
private lemma scale_bound (t : ℝ) (D : Multiset ℕ)
    (hd : ∀ n ∈ D, 2 ≤ n ∧ ¬ Nat.Prime n ∧ (n : ℝ) < Real.exp t)
    (hm : 0 < mass D) : budget ⌊Real.exp t⌋₊ ≤ 5 * t := by
  have h2 : (2 : ℝ) < Real.exp t := by
    by_contra h
    have hz : D = 0 := by
      clear hm
      induction D using Multiset.induction_on with
      | empty => rfl
      | cons n D _ =>
        have hn := hd n (by simp)
        exact (h (lt_of_le_of_lt (by exact_mod_cast hn.1) hn.2.2)).elim
    simp [hz, mass] at hm
  have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2.le
  rw [← one_div (2 : ℝ)] at hi
  have he := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at he
  have hL := harmonic_floor_le_one_add_log (Real.exp t) (by linarith)
  rw [Real.log_exp] at hL
  unfold budget
  linarith

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R3.H2 := by
  intro h₁ h₂
  obtain ⟨A, hA, u⟩ := integer_bound h₁ h₂
  have ha : 0 < A := zero_lt_one.trans hA
  let c := (20 * A)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro K hk D hd hp hm
  let t := c * K
  let N := ⌊Real.exp t⌋₊
  have hd' : ∀ n ∈ D, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N := by
    intro n hn
    obtain ⟨h, h', h''⟩ := hd n hn
    exact ⟨h, h', Nat.le_floor h''.le⟩
  have hL : budget N ≤ 5 * t := scale_bound t D hd ((zero_lt_one.trans hk).trans hm)
  have ht : 4 * A * budget N < mass D := by
    calc
      _ ≤ 4 * A * (5 * t) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (20 * A) * ((20 * A)⁻¹ * K) := by unfold t c; ring
      _ = K := mul_inv_cancel_left₀ (by positivity : 20 * A ≠ 0) K
      _ < mass D := hm
  obtain ⟨S, hs, hlo, hhi⟩ := u N D hd' hp ht
  have hi : ((N : ℝ) + 1)⁻¹ ≤ Real.exp (-(c * K)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (Nat.lt_floor_add_one (Real.exp t)).le
  exact ⟨S, hs, (sub_le_sub_left hi 1).trans_lt hlo, hhi⟩

-- Necessity. No structural assumption about the input is needed in this direction.
private lemma unrestricted (h : OMA.R_Erdos312_erdos_312_R3.H2) :
    ∃ A : ℝ, 1 < A ∧ ∀ (N : ℕ) (C : Multiset ℕ),
      (∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ n ≤ N) →
      (∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) →
      A * budget N < mass C →
      ∃ S ≤ C, 1 - ((N : ℝ) + 1)⁻¹ < mass S ∧ mass S ≤ 1 := by
  obtain ⟨c, hc, u⟩ := h
  let A := 2 + c⁻¹
  have hi := inv_pos.mpr hc
  have hA : 1 < A := by unfold A; linarith
  refine ⟨A, hA, ?_⟩
  intro N C hd hp hm
  let K := A * budget N
  have hl := budget_ge N
  have hk : 1 < K := hA.trans_le (le_mul_of_one_le_right (by linarith) hl)
  have hca : 1 ≤ c * A := by
    unfold A
    rw [mul_add, mul_inv_cancel₀ hc.ne']
    linarith
  have hlog : Real.log ((N : ℝ) + 1) ≤ c * K := by
    calc
      _ ≤ (harmonic N : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using log_add_one_le_harmonic N
      _ ≤ budget N := le_add_of_nonneg_left zero_le_one
      _ ≤ c * A * budget N := le_mul_of_one_le_left (by linarith) hca
      _ = c * K := mul_assoc _ _ _
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have hcut := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at hcut
  have hd' : ∀ n ∈ C, 2 ≤ n ∧ ¬ Nat.Prime n ∧ (n : ℝ) < Real.exp (c * K) := by
    intro n hn
    obtain ⟨h₁, h₂, h₃⟩ := hd n hn
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast h₃
    exact ⟨h₁, h₂, lt_of_lt_of_le (by linarith) hcut⟩
  obtain ⟨S, hs, hlo, hhi⟩ := u K hk C hd' hp hm
  rw [Real.exp_neg] at hlo
  exact ⟨S, hs, (sub_le_sub_left (inv_anti₀ hpos hcut) 1).trans_lt hlo, hhi⟩

private lemma necessary (h : OMA.R_Erdos312_erdos_312_R3.H2) : H1 ∧ H2 := by
  obtain ⟨A, hA, u⟩ := unrestricted h
  constructor
  · exact ⟨A, hA, fun N C hd _ hp _ hm => u N C hd hp hm⟩
  · exact ⟨A, hA, fun N C hd _ hp _ hm => u N C hd hp hm⟩

end Helpers

end OMA.R_Erdos312_erdos_312_R3_H2_R1
