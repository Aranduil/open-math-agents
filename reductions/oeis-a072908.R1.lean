import OMAStatements.S_oeis_a072908
import Mathlib

-- Reduction oeis-a072908.R1 of A072908: Decimal expansion of the solution of equation log(2)-X*2^(-r)-exp(-X*r/(2^r-1)) = 0 for r = 4 . Solution is 9.96955802...
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split of the target by the two directions and by the value of alpha:
--   * H1: the lower (satisfiable) side for 0 <= alpha < dubois (second-moment territory);
--   * H2: the upper (unsatisfiable) side in the genuinely hard window dubois < alpha < 11;
--   * the upper side for alpha >= 11 is PROVED here by the first moment method
--     (the expected number of satisfying assignments is 2^n (15/16)^m and tends to 0);
--   * the lower side for alpha < 0 is PROVED here (floor(alpha n) = 0, so the probability is 1).

namespace OMA.R_oeis_a072908_R1

open OMA.S_oeis_a072908 Filter Topology
open Classical

private lemma probSat_zero (n : ℕ) : probSat n 0 = 1 := by
  unfold probSat Satisfiable
  simp

/-! ## The count of satisfied / falsified clauses -/

private lemma card_false_clauses (n : ℕ) (s : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 4 → Fin n × Bool => ∀ j : Fin 4, s (c j).1 ≠ (c j).2)).card
      = n ^ 4 := by
  have himg : Finset.univ.filter (fun c : Fin 4 → Fin n × Bool => ∀ j : Fin 4, s (c j).1 ≠ (c j).2)
      = (Finset.univ : Finset (Fin 4 → Fin n)).image (fun v j => (v j, !(s (v j)))) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      refine ⟨fun j => (c j).1, ?_⟩
      funext j
      refine Prod.ext rfl ?_
      have h := hc j
      rw [Bool.not_eq]
      exact h
    · rintro ⟨v, rfl⟩ j
      simp
  rw [himg, Finset.card_image_of_injective _
    (fun v w h => by funext j; exact congrArg (fun x => (x j).1) h)]
  simp [Fintype.card_fin]

private lemma card_satisfied_clauses (n : ℕ) (s : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 4 → Fin n × Bool => ∃ j : Fin 4, s (c j).1 = (c j).2)).card
      = 15 * n ^ 4 := by
  have hfalse := card_false_clauses n s
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4 → Fin n × Bool)))
    (p := fun c => ∃ j : Fin 4, s (c j).1 = (c j).2)
  have hiff : (Finset.univ.filter (fun c : Fin 4 → Fin n × Bool =>
        ¬ ∃ j : Fin 4, s (c j).1 = (c j).2))
      = Finset.univ.filter (fun c : Fin 4 → Fin n × Bool => ∀ j : Fin 4, s (c j).1 ≠ (c j).2) := by
    apply Finset.filter_congr
    intro c _
    simp
  rw [hiff, hfalse] at hsum
  have hcard : (Finset.univ : Finset (Fin 4 → Fin n × Bool)).card = 16 * n ^ 4 := by
    simp [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [hcard] at hsum
  omega

private lemma card_fiber (n m : ℕ) (s : Fin n → Bool) :
    (Finset.univ.filter (fun F : Fin m → Fin 4 → Fin n × Bool =>
      ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card = (15 * n ^ 4) ^ m := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi
    (β := fun _ => (Fin 4 → Fin n × Bool)) (p := fun _ c => ∃ j, s (c j).1 = (c j).2))]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_subtype, card_satisfied_clauses]
  simp [Fintype.card_fin]

/-! ## First moment bound -/

private lemma probSat_le {n m : ℕ} (hn : 0 < n) : probSat n m ≤ 2 ^ n * (15 / 16 : ℝ) ^ m := by
  unfold probSat
  have hcard : Fintype.card (Fin m → Fin 4 → Fin n × Bool) = (2 * n) ^ (4 * m) := by
    rw [Fintype.card_fun, Fintype.card_fun]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    rw [mul_comm n 2, pow_mul]
  have hcardR : (Fintype.card (Fin m → Fin 4 → Fin n × Bool) : ℝ) = (2 * (n : ℝ)) ^ (4 * m) := by
    rw [hcard]
    push_cast
    ring
  have hsum_eq : ∑ F : Fin m → Fin 4 → Fin n × Bool,
      (Finset.univ.filter (fun s : Fin n → Bool => ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card
      = 2 ^ n * (15 * n ^ 4) ^ m := by
    calc ∑ F : Fin m → Fin 4 → Fin n × Bool,
          (Finset.univ.filter (fun s : Fin n → Bool => ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card
        = ∑ F : Fin m → Fin 4 → Fin n × Bool, ∑ s : Fin n → Bool,
            (if ∀ i, ∃ j, s (F i j).1 = (F i j).2 then (1 : ℕ) else 0) := by
            simp only [Finset.card_filter]
      _ = ∑ s : Fin n → Bool, ∑ F : Fin m → Fin 4 → Fin n × Bool,
            (if ∀ i, ∃ j, s (F i j).1 = (F i j).2 then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ s : Fin n → Bool,
            (Finset.univ.filter (fun F : Fin m → Fin 4 → Fin n × Bool =>
              ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card := by
            simp only [Finset.card_filter]
      _ = ∑ _s : Fin n → Bool, (15 * n ^ 4) ^ m := by simp only [card_fiber]
      _ = 2 ^ n * (15 * n ^ 4) ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            simp
  have hsumR : ∑ F : Fin m → Fin 4 → Fin n × Bool,
      ((Finset.univ.filter (fun s : Fin n → Bool => ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card : ℝ)
      = 2 ^ n * (15 * (n : ℝ) ^ 4) ^ m := by
    rw [← Nat.cast_sum, hsum_eq]
    push_cast
    ring
  have hSATcard : ((Finset.univ.filter (fun F : Fin m → Fin 4 → Fin n × Bool =>
        Satisfiable F)).card : ℝ) ≤
      ∑ F : Fin m → Fin 4 → Fin n × Bool,
        ((Finset.univ.filter (fun s : Fin n → Bool =>
          ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro F _
    split_ifs with hF
    · have hpos : 0 < (Finset.univ.filter (fun s : Fin n → Bool =>
          ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card := by
        obtain ⟨s, hs⟩ := hF
        exact Finset.card_pos.mpr ⟨s, by simp [hs]⟩
      exact_mod_cast hpos
    · simp
  have hkey : (2 ^ n * (15 * (n : ℝ) ^ 4) ^ m) / (2 * (n : ℝ)) ^ (4 * m)
      = 2 ^ n * (15 / 16 : ℝ) ^ m := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : (2 * (n : ℝ)) ^ (4 * m) = 16 ^ m * (n : ℝ) ^ (4 * m) := by
      have h4 : (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 := by ring
      rw [pow_mul, h4, mul_pow, ← pow_mul]
    have e2 : (15 * (n : ℝ) ^ 4) ^ m = 15 ^ m * (n : ℝ) ^ (4 * m) := by
      rw [mul_pow, ← pow_mul]
    rw [e1, e2, div_pow]
    field_simp
  calc ((Finset.univ.filter (fun F : Fin m → Fin 4 → Fin n × Bool => Satisfiable F)).card : ℝ) /
        (Fintype.card (Fin m → Fin 4 → Fin n × Bool) : ℝ)
      ≤ (∑ F : Fin m → Fin 4 → Fin n × Bool,
          ((Finset.univ.filter (fun s : Fin n → Bool =>
            ∀ i, ∃ j, s (F i j).1 = (F i j).2)).card : ℝ)) /
          (Fintype.card (Fin m → Fin 4 → Fin n × Bool) : ℝ) := by
        gcongr
    _ = (2 ^ n * (15 * (n : ℝ) ^ 4) ^ m) / (2 * (n : ℝ)) ^ (4 * m) := by rw [hsumR, hcardR]
    _ = 2 ^ n * (15 / 16 : ℝ) ^ m := hkey

private lemma const_lt_one {α : ℝ} (hα : 11 ≤ α) : 2 * (15 / 16 : ℝ) ^ α < 1 := by
  have hle : (15 / 16 : ℝ) ^ α ≤ (15 / 16 : ℝ) ^ (11 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    exact_mod_cast hα
  rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at hle
  have hnum : (2 : ℝ) * (15 / 16) ^ 11 < 1 := by norm_num
  linarith

/-- The upper side of the threshold for `alpha >= 11`, by the first moment method: the expected
number of satisfying assignments is `2^n * (15/16)^m`, which tends to `0`. -/
private lemma first_moment_upper {α : ℝ} (hα : 11 ≤ α) :
    Tendsto (fun n : ℕ => probSat n ⌊α * n⌋₊) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 16 / 15 * (2 * (15 / 16 : ℝ) ^ α) ^ n) atTop (𝓝 0) := by
    have hb : (0 : ℝ) < (15 / 16 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hcpy := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2 * (15 / 16 : ℝ) ^ α by positivity) (const_lt_one hα)
    simpa using hcpy.const_mul (16 / 15 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => by unfold probSat; positivity) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    simp only [Nat.cast_zero, mul_zero]
    rw [Nat.floor_of_nonpos le_rfl, probSat_zero]
    norm_num
  have hfloor : (⌊α * n⌋₊ : ℝ) > α * n - 1 := by
    have hs : ((⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) + 1 = ((⌊α * (n : ℝ)⌋₊.succ : ℕ) : ℝ) := by
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    have h := Nat.lt_succ_floor (α * (n : ℝ))
    rw [← hs] at h
    linarith
  have hdec : (15 / 16 : ℝ) ^ ((⌊α * n⌋₊ : ℕ) : ℝ) ≤ (15 / 16 : ℝ) ^ (α * n - 1) := by
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    linarith
  calc probSat n ⌊α * n⌋₊
      ≤ 2 ^ n * (15 / 16 : ℝ) ^ (⌊α * n⌋₊) := probSat_le hn0
    _ = 2 ^ n * (15 / 16 : ℝ) ^ ((⌊α * n⌋₊ : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ 2 ^ n * (15 / 16 : ℝ) ^ (α * n - 1) := by gcongr
    _ = 16 / 15 * (2 * (15 / 16 : ℝ) ^ α) ^ n := by
        have hbase : (0 : ℝ) < 15 / 16 := by norm_num
        have hbne : ((15 / 16 : ℝ) ^ α) ≠ 0 :=
          (Real.rpow_pos_of_pos hbase α).ne'
        have hexp : α * (n : ℝ) - 1 = α * (n : ℝ) + (-1) := by ring
        rw [hexp, Real.rpow_add hbase, Real.rpow_mul hbase.le]
        rw [Real.rpow_natCast, Real.rpow_neg hbase.le, Real.rpow_one]
        rw [mul_pow]
        field_simp

/-! ## The reduction -/

/-- Lower (satisfiable) side of the threshold for `0 <= alpha < dubois` (second moment). -/
def H1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < dubois →
    Tendsto (fun n : ℕ => probSat n ⌊α * n⌋₊) atTop (𝓝 1)

/-- Upper (unsatisfiable) side of the threshold in the hard window `dubois < alpha < 11`. -/
def H2 : Prop :=
  ∀ α : ℝ, dubois < α → α < 11 →
    Tendsto (fun n : ℕ => probSat n ⌊α * n⌋₊) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072908.main := by
  intro h1 h2 α
  constructor
  · intro hlt
    by_cases hneg : α < 0
    · have hfun : (fun n : ℕ => probSat n ⌊α * n⌋₊) = fun _ => (1 : ℝ) := by
        funext n
        rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg n))]
        exact probSat_zero n
      rw [hfun]
      exact tendsto_const_nhds
    · exact h1 α (le_of_not_gt hneg) hlt
  · intro hgt
    by_cases h11 : α < 11
    · exact h2 α hgt h11
    · exact first_moment_upper (le_of_not_gt h11)

end OMA.R_oeis_a072908_R1
