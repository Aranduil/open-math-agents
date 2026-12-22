import OMAReductions.R_OeisA69004_conjecture2_variants_without_upper_bound_R1_H1_R1
import Mathlib

open Finset

private def ok69004 (n s : ℕ) : Bool :=
  (n % 2 != s % 2) && (n.gcd s == 1) &&
    ([5, 13, 17, 29, 37, 41] : List ℕ).all (fun p =>
      (n ^ 2 + s ^ 2 < p * p) || ((n ^ 2 + s ^ 2) % p != 0))

theorem OMA.solution :
    OMA.R_OeisA69004_conjecture2_variants_without_upper_bound_R1_H1_R1.H1 := by
  have hprimes : ∀ p ∈ range 42, p.Prime → p % 4 = 1 →
      p ∈ ([5, 13, 17, 29, 37, 41] : List ℕ) := by
    decide +kernel
  have hcheck : ∀ n ∈ Icc (2 : ℕ) 30,
      n.primeCounting ≤ 5 * ((Ico (1 : ℕ) n).filter (fun s => ok69004 n s = true)).card := by
    decide +kernel
  intro n h1 h30
  refine (hcheck n (mem_Icc.mpr ⟨h1, h30⟩)).trans ?_
  gcongr 5 * ?_
  refine le_trans ?_ (le_of_eq (congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm))
  refine Finset.card_le_card (fun s hs => ?_)
  rw [Finset.mem_filter] at hs ⊢
  rcases hs with ⟨hs_ico, hok⟩
  simp only [ok69004, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hok
  refine ⟨hs_ico, hok.1.1, hok.1.2, fun p hp_mem hp_pr hp_mod hdvd => ?_⟩
  have hp_le : p ≤ (n ^ 2 + s ^ 2).sqrt := Nat.le_of_lt_succ (mem_range.mp hp_mem)
  have hp_sq : p * p ≤ n ^ 2 + s ^ 2 := Nat.le_sqrt.mp hp_le
  have hs_lt : s < n := (mem_Ico.mp hs_ico).2
  have hp42 : p < 42 := by nlinarith
  have hlist := hok.2 p (hprimes p (mem_range.mpr hp42) hp_pr hp_mod)
  rcases hlist with hlt | hrem
  · omega
  · exact hrem (Nat.mod_eq_zero_of_dvd hdvd)
