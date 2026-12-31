import OMAReductions.R_oeis_a109783_R1_H1_R1

-- Reduction oeis-a109783.R1.H1.R1.H2.R1 of step oeis-a109783.R1.H1.R1.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A109783. The prefix truncation uses the idea in R1.

namespace OMA.R_oeis_a109783_R1_H1_R1_H2_R1

open OMA.S_oeis_a109783 Filter Finset
open scoped Topology

/-- A surviving branch at depth K costs a definite cumulative
positive deviation from the nominal branching rates b/j. -/
def H1 : Prop := ∀ (b : ℝ) (K : ℕ) (A : ℕ → ℝ), 0 < b → 0 < K →
    A 0 = 1 → (∀ i ≤ K, 1 ≤ A i) →
    (K : ℝ) * Real.log (K / b) ≤ (K : ℝ) +
      ∑ i ∈ range K, max 0 (((i:ℝ)+1) * A (i+1) / (b * A i) - 1)

/-- A one-sided mean bound on the finite prefix tree through 3b.
A dead level contributes zero, with the usual division convention. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    let A : ℕ → ℝ := fun j => if j = 0 then 1 else
      ((Ico (b^(j-1)) (b^j)).filter (fun m =>
        ∀ n ∈ Icc 1 j, n ∣ m / b^(j-n))).card
    (∑ i ∈ range (3*b), max 0 (((i:ℝ)+1) * A (i+1) / ((b:ℝ) * A i) - 1)) ≤ ε * b

theorem cost : H1 := by
  intro b K A hb hK one alive
  let D := fun i : ℕ => max 0 (((i:ℝ)+1) * A (i+1) / (b * A i) - 1)
  have bound (n : ℕ) (hn : n ≤ K) :
      A n * (n.factorial : ℝ) ≤ b^n * Real.exp (∑ i ∈ range n, D i) := by
    induction n with
    | zero => simp [one]
    | succ n ih =>
      have p : 0 < A n := lt_of_lt_of_le zero_lt_one (alive n (by omega))
      have h : ((n:ℝ)+1) * A (n+1) ≤ Real.exp (D n) * (b * A n) := by
        apply (div_le_iff₀ (mul_pos hb p)).mp
        have e : ((n:ℝ)+1) * A (n+1) / (b * A n) - 1 ≤ D n := le_max_right _ _
        linarith only [e, Real.add_one_le_exp (D n)]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sum_range_succ,
        Real.exp_add, pow_succ]
      calc
        _ = (((n:ℝ)+1) * A (n+1)) * n.factorial := by ring
        _ ≤ (Real.exp (D n) * (b * A n)) * n.factorial :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = (Real.exp (D n) * b) * (A n * n.factorial) := by ring
        _ ≤ (Real.exp (D n) * b) * (b^n * Real.exp (∑ i ∈ range n, D i)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = _ := by ring
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hf : 0 < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have top : (K.factorial : ℝ) ≤ b^K * Real.exp (∑ i ∈ range K, D i) :=
    (le_mul_of_one_le_left hf.le (alive K le_rfl)).trans (bound K le_rfl)
  have e := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (K : ℝ) hk.le K)
  rw [← Real.exp_le_exp, Real.exp_nat_mul, Real.exp_log (div_pos hk hb), div_pow,
    Real.exp_add]
  apply (div_le_iff₀ (pow_pos hb K)).mpr
  calc
    _ ≤ Real.exp K * (K.factorial : ℝ) := e
    _ ≤ Real.exp K * (b^K * Real.exp (∑ i ∈ range K, D i)) :=
      mul_le_mul_of_nonneg_left top (Real.exp_pos _).le
    _ = _ := by dsimp [D]; ring

theorem truncate_length {b k j : ℕ} (hb : 0 < b) (hk : k ∈ lens b)
    (hj : 0 < j) (hle : j ≤ k) : j ∈ lens b := by
  obtain ⟨_,m,lo,hi,ok⟩ := hk
  have hp := pow_pos hb (k-j)
  refine ⟨hj,m / b^(k-j),?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hp).2
    rwa [← pow_add, show j - 1 + (k-j) = k-1 by omega]
  · apply (Nat.div_lt_iff_lt_mul hp).2
    rwa [← pow_add, show j + (k-j) = k by omega]
  · intro n hn hn'
    rw [Nat.div_div_eq_div_mul, ← pow_add, show k-j+(j-n) = k-n by omega]
    exact ok n hn (hn'.trans hle)

theorem main : H1 → H2 → OMA.R_oeis_a109783_R1_H1_R1.H2 := by
  intro entropy control c _ hc
  let d := min c 3
  have hd : Real.exp 1 < d := lt_min hc Real.exp_one_lt_three
  have h1 : 1 < d := by linarith [Real.exp_one_gt_two]
  have ld : 1 < Real.log d := (Real.lt_log_iff_exp_lt (by linarith : 0 < d)).mpr hd
  let ε := (Real.log d - 1) / 2
  have ep : 0 < ε := by unfold ε; linarith
  filter_upwards [control ε ep, eventually_ge_atTop 1] with b hb hb1
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  let K := ⌈d * (b:ℝ)⌉₊
  have lower : d * (b:ℝ) ≤ K := Nat.le_ceil _
  have kb : (b:ℝ) ≤ K := (le_mul_of_one_le_left pb.le h1.le).trans lower
  have pk : 0 < (K:ℝ) := pb.trans_le kb
  have bound : K ≤ 3*b := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) pb.le
  intro existsK
  have ok : K ∈ lens b := truncate_length (by omega) existsK (by exact_mod_cast pk)
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) pb.le))
  let A : ℕ → ℝ := fun j => if j = 0 then 1 else
    ((Ico (b^(j-1)) (b^j)).filter (fun m =>
      ∀ n ∈ Icc 1 j, n ∣ m / b^(j-n))).card
  let D := fun i : ℕ => max 0 (((i:ℝ)+1) * A (i+1) / ((b:ℝ) * A i) - 1)
  change (∑ i ∈ range (3*b), D i) ≤ ε * b at hb
  have pos (j : ℕ) (hj : j ≤ K) : 1 ≤ A j := by
    by_cases z : j = 0
    · simp [z,A]
    obtain ⟨_,m,lo,hi,okm⟩ := truncate_length (by omega) ok (by omega) hj
    have member : m ∈ (Ico (b^(j-1)) (b^j)).filter (fun u =>
        ∀ n ∈ Icc 1 j, n ∣ u / b^(j-n)) := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,fun n hn => ?_⟩
      exact okm n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
    simp only [A, if_neg z]
    exact_mod_cast (show 1 ≤ _ from card_pos.mpr ⟨m,member⟩)
  have h := entropy b K A pb (by exact_mod_cast pk) (by simp [A]) pos
  have small : (∑ i ∈ range K, D i) ≤ ε * b :=
    (sum_le_sum_of_subset_of_nonneg (range_mono bound)
      (fun i _ _ => show 0 ≤ D i from le_max_left _ _)).trans hb
  have x : (K:ℝ) * Real.log d ≤ (K:ℝ) + ε * b := calc
    _ ≤ (K:ℝ) * Real.log (K / (b:ℝ)) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) ((le_div_iff₀ pb).mpr lower)) pk.le
    _ ≤ _ := h.trans (add_le_add_right small _)
  have e := mul_le_mul_of_nonneg_right kb ep.le
  have g := mul_pos ep pb
  dsimp [ε] at e g x
  nlinarith only [e,g,x]

end OMA.R_oeis_a109783_R1_H1_R1_H2_R1
