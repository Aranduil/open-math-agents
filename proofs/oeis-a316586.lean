import OMAStatements.S_oeis_a316586
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

open OMA.S_oeis_a316586 Matrix
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_oeis_a316586.main := fun p hp => by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod p),
      (1 + N) ^ p = 1 ↔ N 1 1 = -N 0 0 ∧ N 0 0 ^ 2 + N 0 1 * N 1 0 = 0 := fun N => by
    rw [add_pow_char_of_commute (p := p) (Commute.one_left N), one_pow, add_eq_left]
    constructor
    · intro h
      have ht := (isNilpotent_trace_of_isNilpotent ⟨p, h⟩).eq_zero
      have hd : N.det = 0 := eq_zero_of_pow_eq_zero (by rw [← det_pow, h, det_zero])
      rw [trace_fin_two] at ht; rw [det_fin_two] at hd
      exact ⟨by linear_combination ht, by linear_combination -hd + N 0 0 * ht⟩
    · rintro ⟨hd, hq⟩
      refine pow_eq_zero_of_le hp.two_le ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, mul_apply, hd] <;> grind
  let toN (x : {x : SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1}) : Matrix (Fin 2) (Fin 2) (ZMod p) := x.1.1 - 1
  have htoN : ∀ x, toN x 1 1 = -toN x 0 0 ∧ toN x 0 0 ^ 2 + toN x 0 1 * toN x 1 0 = 0 := fun ⟨x, hx⟩ => by
    rw [← key]; simpa [toN] using (show (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p = 1 by exact_mod_cast congrArg Subtype.val hx)
  let mkX (N : Matrix (Fin 2) (Fin 2) (ZMod p)) (hN : N 1 1 = -N 0 0 ∧ N 0 0 ^ 2 + N 0 1 * N 1 0 = 0) :
      {x : SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} :=
    ⟨⟨1 + N, by simp [det_fin_two, hN.1]; linear_combination -hN.2⟩, Subtype.ext ((key N).2 hN)⟩
  have heq : {x : SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} ≃ ZMod p × ZMod p :=
    { toFun := fun x => if toN x 0 1 = 0 then (0, toN x 1 0) else (toN x 0 1, toN x 0 0)
      invFun := fun ⟨u, v⟩ => if hu : u = 0 then mkX !![0, 0; v, 0] (by simp) else mkX !![v, u; -(v ^ 2) / u, -v] (by simp [mul_div_cancel₀ _ hu])
      left_inv := fun x => by
        obtain ⟨hd, hq⟩ := htoN x; dsimp only
        by_cases hb : toN x 0 1 = 0
        · rw [if_pos hb, dif_pos rfl]
          have ha : toN x 0 0 = 0 := eq_zero_of_pow_eq_zero (by rwa [hb, zero_mul, add_zero] at hq)
          apply Subtype.ext; apply Subtype.ext; change 1 + _ = x.1.1
          rw [show !![0, 0; toN x 1 0, 0] = toN x by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hd]]
          exact add_sub_cancel 1 _
        · rw [if_neg hb, dif_neg hb]
          have hc : toN x 1 0 = -(toN x 0 0 ^ 2) / toN x 0 1 := eq_div_of_mul_eq hb (by linear_combination hq)
          apply Subtype.ext; apply Subtype.ext; change 1 + _ = x.1.1
          rw [show !![toN x 0 0, toN x 0 1; -(toN x 0 0 ^ 2) / toN x 0 1, -toN x 0 0] = toN x by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hd]]
          exact add_sub_cancel 1 _
      right_inv := fun ⟨u, v⟩ => by
        have hN : ∀ M hM, toN (mkX M hM) = M := fun _ _ => by dsimp [toN, mkX]; simp
        dsimp only; by_cases hu : u = 0 <;> simp [hu, hN] }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card p, sq]
