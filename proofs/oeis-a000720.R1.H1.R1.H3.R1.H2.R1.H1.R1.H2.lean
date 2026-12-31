import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: @Andyi955 (statement)
-- Source: https://oeis.org/A000720
-- Credit: @EmadY (initial reduction), @mushfique-dgist (180000 threshold)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/21387
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/185128
-- Credit: @walterreade (bounded interval)
-- Source: https://lefttosolve.com/r/169106
-- Credit: GPT-6 (overlapping sieve windows, adapted from the 424–450 argument)
-- Source: https://lefttosolve.com/p/oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1

namespace Sieve720

-- Only a prime larger than the cutoff needs to be counted. The weight
-- 1 / gcd is one for a survivor and zero for a number struck out.
private def count (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => Nat.add (count b d) (Nat.div 1 (Nat.gcd (Nat.add b d.succ) (Nat.factorial 373)))

private theorem bound (b : ℕ) (hb : 373 ≤ b) (d : ℕ) :
    Nat.primeCounting (b+d) ≤ Nat.primeCounting b + count b d := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    have step : Nat.primeCounting (b+d+1) =
        Nat.primeCounting (b+d) + (if Nat.Prime (b+d+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (b+d+1)
    rw [← Nat.add_assoc, step, count]
    change _ ≤ Nat.primeCounting b + (count b d + 1 / (Nat.gcd (b+d+1) (Nat.factorial 373)))
    rw [← Nat.add_assoc]
    apply Nat.add_le_add ih
    split_ifs with hp
    · have h : Nat.gcd (b+d+1) (Nat.factorial 373) = 1 :=
        hp.coprime_factorial_of_lt (by omega)
      rw [h, Nat.div_one]
    · exact Nat.zero_le _

private def start (j : ℕ) : ℕ := 179400 + 200*j

private def fits (j : ℕ) : Bool := Nat.ble (count (start j) 800) 87

private def Bound (a b : ℕ) := ∀ j : ℕ, a ≤ j → j < b → fits j = true

private theorem part (a b : ℕ) (h : (List.range' a (b-a)).all fits = true) : Bound a b := by
  intro j ha hb
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr (by omega))

private theorem glue {a b c : ℕ} (h : Bound a b) (g : Bound b c) : Bound a c := by
  intro j ha hc
  rcases lt_or_ge j b with h' | h'
  · exact h j ha h'
  · exact g j h' hc

set_option maxRecDepth 8192 in
private theorem checked : Bound 0 904 := by
  have b0 := part 0 17 (by decide +kernel)
  have b17 := part 17 34 (by decide +kernel)
  have b34 := part 34 51 (by decide +kernel)
  have b51 := part 51 68 (by decide +kernel)
  have b68 := part 68 85 (by decide +kernel)
  have b85 := part 85 102 (by decide +kernel)
  have b102 := part 102 119 (by decide +kernel)
  have b119 := part 119 136 (by decide +kernel)
  have b136 := part 136 153 (by decide +kernel)
  have b153 := part 153 170 (by decide +kernel)
  have b170 := part 170 187 (by decide +kernel)
  have b187 := part 187 204 (by decide +kernel)
  have b204 := part 204 221 (by decide +kernel)
  have b221 := part 221 238 (by decide +kernel)
  have b238 := part 238 255 (by decide +kernel)
  have b255 := part 255 272 (by decide +kernel)
  have b272 := part 272 289 (by decide +kernel)
  have b289 := part 289 306 (by decide +kernel)
  have b306 := part 306 323 (by decide +kernel)
  have b323 := part 323 340 (by decide +kernel)
  have b340 := part 340 357 (by decide +kernel)
  have b357 := part 357 374 (by decide +kernel)
  have b374 := part 374 391 (by decide +kernel)
  have b391 := part 391 408 (by decide +kernel)
  have b408 := part 408 425 (by decide +kernel)
  have b425 := part 425 442 (by decide +kernel)
  have b442 := part 442 459 (by decide +kernel)
  have b459 := part 459 476 (by decide +kernel)
  have b476 := part 476 493 (by decide +kernel)
  have b493 := part 493 510 (by decide +kernel)
  have b510 := part 510 527 (by decide +kernel)
  have b527 := part 527 544 (by decide +kernel)
  have b544 := part 544 561 (by decide +kernel)
  have b561 := part 561 578 (by decide +kernel)
  have b578 := part 578 595 (by decide +kernel)
  have b595 := part 595 612 (by decide +kernel)
  have b612 := part 612 629 (by decide +kernel)
  have b629 := part 629 646 (by decide +kernel)
  have b646 := part 646 663 (by decide +kernel)
  have b663 := part 663 680 (by decide +kernel)
  have b680 := part 680 697 (by decide +kernel)
  have b697 := part 697 714 (by decide +kernel)
  have b714 := part 714 731 (by decide +kernel)
  have b731 := part 731 748 (by decide +kernel)
  have b748 := part 748 765 (by decide +kernel)
  have b765 := part 765 782 (by decide +kernel)
  have b782 := part 782 799 (by decide +kernel)
  have b799 := part 799 816 (by decide +kernel)
  have b816 := part 816 833 (by decide +kernel)
  have b833 := part 833 850 (by decide +kernel)
  have b850 := part 850 867 (by decide +kernel)
  have b867 := part 867 884 (by decide +kernel)
  have b884 := part 884 901 (by decide +kernel)
  have b901 := part 901 904 (by decide +kernel)
  exact glue (glue (glue (glue (glue b0 (glue b17 b34)) (glue b51 (glue b68 b85))) (glue (glue b102 (glue b119 b136)) (glue (glue b153 b170) (glue b187 b204)))) (glue (glue (glue b221 (glue b238 b255)) (glue (glue b272 b289) (glue b306 b323))) (glue (glue b340 (glue b357 b374)) (glue (glue b391 b408) (glue b425 b442))))) (glue (glue (glue (glue b459 (glue b476 b493)) (glue b510 (glue b527 b544))) (glue (glue b561 (glue b578 b595)) (glue (glue b612 b629) (glue b646 b663)))) (glue (glue (glue b680 (glue b697 b714)) (glue (glue b731 b748) (glue b765 b782))) (glue (glue b799 (glue b816 b833)) (glue (glue b850 b867) (glue b884 b901)))))

set_option maxRecDepth 8192 in
private theorem small : 87 ≤ Nat.primeCounting 451 := by
  decide +kernel

-- Start 800-wide windows every 200 places. Rounding y down loses
-- fewer than 200 places, leaving room for every x up to 600.
theorem solve (x y : ℕ) (hl : 450 < x) (hu : x ≤ 600) (hy : y ≤ x^2)
    (hs : 180000 < x+y) : Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 360000 := hy.trans (Nat.pow_le_pow_left hu 2)
  let j := (y-179400)/200
  have hj : j < 904 := by dsimp [j]; omega
  have hb : start j ≤ y := by unfold start; dsimp [j]; omega
  have he : x+y ≤ start j + 800 := by unfold start; dsimp [j]; omega
  have h₁ := Nat.le_of_ble_eq_true (checked j (Nat.zero_le _) hj)
  have h₂ := (Nat.monotone_primeCounting he).trans
    (bound (start j) (by unfold start; omega) 800)
  have h₃ := Nat.monotone_primeCounting hb
  have h₄ := small.trans (Nat.monotone_primeCounting hl)
  omega

end Sieve720

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro x y hl hu _ _ hy hs _ _ _ _ _
  exact Sieve720.solve x y hl hu hy hs
