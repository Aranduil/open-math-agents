import OMAStatements.S_oeis_a228212
import Mathlib

open Finset
open OMA.S_oeis_a228212

theorem r {n x y} (hn : 3 < n) (h : secondDiff n x = secondDiff n y) (k) : ∀ hk, (y ⟨k, hk⟩ - x ⟨k, hk⟩ : ℤ) = y 0 - x 0 := by
  have : (y 1 - x 1 : ℤ) = y 0 - x 0 := by
    have t (k : Fin 4) := congrFun h ⟨k, by lia⟩
    have := t 0
    have := t 1
    have := t 2
    have := t 3
    simp [secondDiff] at *
    omega
  induction k using Nat.strong_induction_on with
  | _ k f =>
    intro
    obtain _ | _ | k := k
    · rfl
    · exact this
    grind [secondDiff, congrFun h ⟨k, by lia⟩]

theorem OMA.solution : type_of% @OMA.S_oeis_a228212.main := by
  intro n hn
  trans #(Fintype.piFinset fun _ : Fin (n + 2) => ({0}ᶜ : Finset (Fin 3)))ᶜ
  · symm
    apply card_nbij (secondDiff n)
    · intro; simp
    · intro x hx y hy h
      have s k : (y k - x k : ℤ) = y 0 - x 0 := r hn h k k.2
      simp at hx hy
      grind
    · intro d
      simp
      rintro x rfl
      obtain ⟨i, hi⟩ := Finite.exists_min x
      use fun k => x k - x i, ⟨i, by simp⟩
      funext j
      simp [secondDiff, Fin.coe_sub_iff_le.2, hi]
      ring
  simp [card_compl, add_comm]
