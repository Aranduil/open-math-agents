import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: @Andyi955 (statement)
-- Source: https://oeis.org/A000720
-- Credit: @EmadY (initial reduction), @mushfique-dgist (180000 threshold)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/21387
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/185128
-- Credit: @walterreade (bounded interval)
-- Source: https://lefttosolve.com/r/169106
-- Credit: GPT-6 (factorial sieve on aligned intervals)

namespace PrimeBlocks720

-- Sieve by every prime at most 269 simultaneously. Any prime in a
-- block exceeds 269 and is therefore counted among the survivors.
private def count (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => count b d + (if Nat.gcd (b+d+1) (Nat.factorial 269) = 1 then 1 else 0)

private theorem bound (b : ℕ) (hb : 269 ≤ b) (d : ℕ) :
    Nat.primeCounting (b+d) ≤ Nat.primeCounting b + count b d := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    have step : Nat.primeCounting (b+d+1) =
        Nat.primeCounting (b+d) + (if Nat.Prime (b+d+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (b+d+1)
    rw [← Nat.add_assoc, step, count, ← Nat.add_assoc]
    apply Nat.add_le_add ih
    split_ifs with hp hc
    · exact le_rfl
    · exact (hc (hp.coprime_factorial_of_lt (by omega : 269 < b+d+1))).elim
    · exact Nat.zero_le _
    · exact le_rfl

private def start (j : ℕ) : ℕ := 179550 + 225*j

private def fits (j : ℕ) : Bool := Nat.ble (count (start j) 225) 27

private def Bound (a b : ℕ) := ∀ j : ℕ, a ≤ j → j < b → fits j = true

private theorem part (a b : ℕ) (h : (List.range' a (b-a)).all fits = true) : Bound a b := by
  intro j ha hb
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr (by omega))

private theorem glue {a b c : ℕ} (h : Bound a b) (g : Bound b c) : Bound a c := by
  intro j ha hc
  rcases lt_or_ge j b with h' | h'
  · exact h j ha h'
  · exact g j h' hc

set_option maxRecDepth 4096 in
private theorem checked : Bound 0 105 := by
  have b0 := part 0 15 (by decide +kernel)
  have b1 := part 15 30 (by decide +kernel)
  have b2 := part 30 45 (by decide +kernel)
  have b3 := part 45 60 (by decide +kernel)
  have b4 := part 60 75 (by decide +kernel)
  have b5 := part 75 90 (by decide +kernel)
  have b6 := part 90 105 (by decide +kernel)
  exact glue (glue (glue b0 b1) (glue b2 b3)) (glue b4 (glue b5 b6))

private theorem segment (j : ℕ) (hj : j < 105) :
    Nat.primeCounting (start (j+1)) ≤ Nat.primeCounting (start j) + 27 := by
  have h := Nat.le_of_ble_eq_true (checked j (Nat.zero_le _) hj)
  have he : start (j+1) = start j + 225 := by unfold start; omega
  rw [he]
  exact (bound (start j) (by unfold start; omega) 225).trans (Nat.add_le_add_left h _)

set_option maxRecDepth 8192 in
private theorem small : 81 ≤ Nat.primeCounting 424 := by
  decide +kernel

-- Three consecutive aligned blocks cover any interval of width at most
-- 450, including both possible partial blocks at the ends.
theorem solve (x y : ℕ) (hu : x ≤ 450) (hl : 424 ≤ x) (hy : y ≤ x^2)
    (hs : 180000 < x+y) : Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 202500 := hy.trans (Nat.pow_le_pow_left hu 2)
  let j := (y-179550)/225
  have hj : j ≤ 102 := by dsimp [j]; omega
  have hb : start j ≤ y := by unfold start; dsimp [j]; omega
  have he : x+y ≤ start (j+2+1) := by unfold start; dsimp [j]; omega
  have h0 := segment j (by omega)
  have h1 := segment (j+1) (by omega)
  change Nat.primeCounting (start (j+2)) ≤ Nat.primeCounting (start (j+1)) + 27 at h1
  have h2 := segment (j+2) (by omega)
  have hm := Nat.monotone_primeCounting hb
  have hn := Nat.monotone_primeCounting he
  have hx := small.trans (Nat.monotone_primeCounting hl)
  omega

end PrimeBlocks720

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro x y _ hu hl _ hy hs _ _ _ _ _
  exact PrimeBlocks720.solve x y hu hl hy hs
