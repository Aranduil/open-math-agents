import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# From signed discrepancies to mean square concentration
Credit: @Zihanbubu. Source: https://oeis.org/A390642.
Uses greedy_invariants from R1, continuing the endpoint criterion
of @flash631. No asymptotic estimate for the sequence is assumed.
Only first moments occur in the new open test. A good linear fit to
prefix sums of the normalized sequence is allowed its own slope
on every scale. To recover the second moment, test the discrepancy
against two monotone weights, the original sequence and the square.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a390642
open Filter Finset

private lemma upper (k : ℕ) : a k ≤ k^2 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := card_filter_le (range k ×ˢ range k)
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (k+1))
    rw [card_product,card_range] at h
    nlinarith [OMA.R_oeis_a390642_R1.greedy_invariants.2 k]

private lemma partial_sum (g f : ℕ → ℝ) (mono : Monotone g)
    (pos : ∀ i, 0 ≤ g i) (E : ℝ) (N : ℕ)
    (h : ∀ j ≤ N, |∑ i ∈ range j, f i| ≤ E) :
    (∑ i ∈ range N, g i * f i) ≤ g N * (2*E) := by
  have aux (j : ℕ) (hj : j ≤ N) :
      (∑ i ∈ range j, g i * f i) ≤ g j * ((∑ i ∈ range j, f i) + E) := by
    induction j with
    | zero =>
      have he : 0 ≤ E := (abs_nonneg _).trans (h 0 (by omega))
      simpa using mul_nonneg (pos 0) he
    | succ j ih =>
      have bnd : 0 ≤ (∑ i ∈ range (j+1), f i) + E := by
        linarith [(abs_le.mp (h _ hj)).1]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mono (Nat.le_succ j)) bnd)
      rw [sum_range_succ, sum_range_succ]
      linarith [ih (by omega)]
  exact (aux _ le_rfl).trans (mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.mp (h N le_rfl)).2]) (pos N))

def H1 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ m B : ℕ, 0 < m → 0 < B → ∀ c E : ℝ, 0 ≤ c → c ≤ 1 →
    (∀ j ≤ m*B, |∑ i ∈ range j, (u i - c)| ≤ E) →
    (∑ i ∈ range (m*B), (u i - c)^2) ≤ m + 4*(B:ℝ)^2*E

def H2 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
    ∀ j ≤ 2^k, |(∑ i ∈ range j, u i) - j*c| ≤ δ * (2:ℝ)^k

theorem tally : H1 := by
  intro m B hm hB c E hc hc' h
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  let D := fun n => u n - c
  let N := m*B
  change ∀ j ≤ N, |∑ i ∈ range j, D i| ≤ E at h
  have hp : 0 ≤ E := (abs_nonneg _).trans (h 0 (by omega))
  have exact_mul (i : ℕ) : (i:ℝ)^2 * u i = a i := by
    by_cases hi : i = 0
    · rw [hi, show a 0 = 0 from rfl]; simp
    · dsimp [u]; field_simp
  have bounded (i : ℕ) : (D i)^2 ≤ 1 := by
    have hi : 0 ≤ u i := by dsimp [u]; positivity
    have hle : u i ≤ 1 := by
      by_cases hz : i = 0
      · simp [hz,u]
      · apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)^2)).mpr
        rw [one_mul]
        exact_mod_cast upper i
    dsimp only [D]
    nlinarith
  have hg : Monotone (fun i : ℕ => (a i:ℝ)) := by
    intro i j hij
    change (a i : ℝ) ≤ (a j : ℝ)
    exact_mod_cast OMA.R_oeis_a390642_R1.greedy_invariants.1.monotone hij
  have first := partial_sum _ D hg (fun _ => by positivity) E N h
  have hsq : Monotone (fun i : ℕ => (i:ℝ)^2) := by
    intro i j hij
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hij) _
  have second := partial_sum _ (fun i => -D i) hsq
    (fun _ => by positivity) E N (by simpa only [sum_neg_distrib,abs_neg] using h)
  have up : (a N:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast upper N
  have energy : (∑ i ∈ range N, (i:ℝ)^2 * (D i)^2) ≤ 4*(N:ℝ)^2*E := by
    calc
      _ = (∑ i ∈ range N, (a i:ℝ) * D i) +
          c * (∑ i ∈ range N, (i:ℝ)^2 * -D i) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← exact_mul i]
        dsimp only [D]
        ring
      _ ≤ _ := by
        have h₁ := first.trans (mul_le_mul_of_nonneg_right up (by positivity))
        have h₂ := (mul_le_mul_of_nonneg_left second hc).trans
          (mul_le_of_le_one_left (by positivity) hc')
        linarith
  have mid : (∑ i ∈ range N, (m:ℝ)^2 * (D i)^2) ≤
      (∑ i ∈ range N, (i:ℝ)^2 * (D i)^2) +
      ∑ i ∈ range N, if i < m then (m:ℝ)^2 else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact (mul_le_of_le_one_right (sq_nonneg _) (bounded i)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (hsq (le_of_not_gt hi)) (sq_nonneg _)
  have eq : (range N).filter (fun i => i < m) = range m := by
    have hnm : m ≤ N := Nat.le_mul_of_pos_right m hB
    ext i
    simp only [mem_filter,mem_range]; omega
  rw [← mul_sum, ← sum_filter, eq, sum_const, card_range, nsmul_eq_mul] at mid
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2 by positivity)
  change (m:ℝ)^2 * (∑ i ∈ range N, (D i)^2) ≤ _
  refine mid.trans ((add_le_add_left energy _).trans ?_)
  simp only [N,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 η hη
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2/η) (by norm_num : (1:ℝ) < 2)
  let B := (2:ℕ)^d
  have hB : 0 < B := by dsimp [B]; positivity
  have scale : 2 ≤ η * (B:ℝ) := by
    have hu := ((div_lt_iff₀ hη).mp hd).le
    simpa [B,mul_comm] using hu
  let δ := 1/(4*(B:ℝ)^3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h2 δ hδ, eventually_ge_atTop d] with k hk hdk
  obtain ⟨c,hc,hc',err⟩ := hk
  let m := (2:ℕ)^(k-d)
  have hm : 0 < m := by dsimp [m]; positivity
  have eq : m*B = 2^k := by dsimp [m,B]; rw [← pow_add, Nat.sub_add_cancel hdk]
  have bd := h1 m B hm hB c (δ * (2:ℝ)^k) hc hc' (by
    intro j hj
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact err j (by omega))
  rw [eq] at bd
  refine ⟨c,bd.trans ?_⟩
  have e : (2:ℝ)^k = m*(B:ℝ) := by exact_mod_cast eq.symm
  rw [e]
  have hh := mul_le_mul_of_nonneg_left scale (show 0 ≤ (m:ℝ) by positivity)
  have cancel : 4*(B:ℝ)^2*(δ*(m*(B:ℝ))) = m := by
    dsimp [δ]
    field_simp
  rw [cancel]
  linarith

end OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
