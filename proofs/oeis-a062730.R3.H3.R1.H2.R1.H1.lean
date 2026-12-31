import OMAReductions.R_oeis_a062730_R3_H3_R1_H2_R1

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/oeis-a062730.R3.H2.R1.H2.R1.H1.lean#L3-L545
-- Classifier and kernel certificates adapted to this interval.
-- Credit: @yi908478-oss
-- Source: https://oeis.org/A062730
-- Related two-pointer scans in R2 by @ordinarybob and @vavo (#401755 and #401776).
-- R3 by @yuka30240, earlier finite branches by @billylubanski and @ErwinTxp.

/-!
# Classifying the triples, including the rows that contain progressions

For rows 301 through 600 we keep a fixed middle column, an outward
moving pair of endpoints, and just three current coefficients. Exact
multiplicative updates suffice. In particular no list of rows is needed.
When a sum matches, we check both column gaps and the middle position
and continue scanning for other matches, even on square-offset rows.
The target follows from the first equality of the classification.
-/

namespace PascalWitness

private def hit (r i j k : ℕ) : Bool :=
  decide (j-i = k-j ∧ j-i ≤ 2 ∧ (r-2*j)^2 = r + 2*(j-i))

private def seek (r j T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, i, k, x, z =>
    if r/2 < k ∨ T ≤ z then true else
    if T < x+z then
      if i = 0 then true else
        seek r j T fuel (i-1) k (x*i/(r+1-i)) z
    else
      (decide (x+z < T) || hit r i j k) &&
        seek r j T fuel i (k+1) x (z*(r-k)/(k+1))

private def walk (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps+1, j, x, y =>
    let z := y * (r-j)/(j+1)
    seek r j (2*y) r (j-1) (j+1) x z && walk r steps (j+1) y z

private def test (r : ℕ) : Bool :=
  walk r (r/2-1) 1 1 r

private theorem step_up (r a : ℕ) :
    r.choose a * (r-a) / (a+1) = r.choose (a+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private theorem step_down (r a : ℕ) (ha : 0 < a) (har : a ≤ r) :
    r.choose a * a / (r+1-a) = r.choose (a-1) := by
  obtain _|a := a
  · omega
  rw [Nat.choose_succ_right_eq, show r+1-(a+1) = r-a by omega,
    Nat.mul_div_cancel _ (by omega)]
  rfl

private theorem inc {r i j : ℕ} (h : i < j) (hu : j ≤ r/2) :
    r.choose i < r.choose j := by
  have one (a : ℕ) (ha : a < r/2) : r.choose a < r.choose (a+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := a+1)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · exact eq ▸ one j (by omega)
    exact (ih (by omega) (by omega)).trans (one j (by omega))

private theorem weak {r i j : ℕ} (h : i ≤ j) (hu : j ≤ r/2) :
    r.choose i ≤ r.choose j := by
  rcases h.eq_or_lt with e | l
  · exact e ▸ le_rfl
  · exact (inc l hu).le

private theorem seek_sound (r j T fuel i k a b : ℕ)
    (ha : a ≤ i) (hi : i ≤ r/2) (hk : k ≤ b) (hb : b ≤ r/2)
    (he : T = r.choose a + r.choose b)
    (hs : seek r j T fuel i k (r.choose i) (r.choose k) = true) :
    hit r a j b = true := by
  induction fuel generalizing i k with
  | zero => simp [seek] at hs
  | succ fuel ih =>
    rw [seek] at hs
    have pos : 0 < r.choose a := Nat.choose_pos (by omega)
    have mon := weak hk hb
    rw [if_neg (show ¬(r/2 < k ∨ T ≤ r.choose k) by omega)] at hs
    split at hs
    · have hai : a < i := by
        by_contra! h
        have := weak h (show a ≤ r/2 by omega)
        omega
      rw [if_neg (show i ≠ 0 by omega), step_down r i (by omega) (by omega)] at hs
      exact ih (i-1) k (by omega) (by omega) hk hs
    · rw [Bool.and_eq_true, step_up] at hs
      by_cases hkb : k = b
      · subst k
        have hia : i = a := by
          by_contra! h
          have := inc (show a < i by omega) hi
          omega
        subst i
        have hgt : ¬ r.choose a + r.choose b < T := by omega
        simpa only [hgt, decide_false, Bool.false_or] using hs.1
      exact ih i (k+1) ha hi (by omega) hs.2

private theorem walk_sound (r n c i j k : ℕ)
    (hij : i < j) (hjk : j < k) (hk : k ≤ r/2)
    (he : 2*r.choose j = r.choose i + r.choose k)
    (hc : 1 ≤ c) (hlo : c ≤ j) (hhi : j < c+n)
    (hs : walk r n c (r.choose (c-1)) (r.choose c) = true) :
    hit r i j k = true := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    rw [walk] at hs
    rw [step_up, Bool.and_eq_true] at hs
    by_cases h : c = j
    · subst c
      exact seek_sound r j _ _ (j-1) (j+1) i k (by omega) (by omega) (by omega) hk he hs.1
    exact ih (c+1) (by omega) (by omega) (by omega) hs.2

private theorem test_sound (r i j k : ℕ) (ht : test r = true)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (he : 2*r.choose j = r.choose i + r.choose k) :
    j-i = k-j ∧ j-i ≤ 2 ∧ (r-2*j)^2 = r + 2*(j-i) := by
  have h : hit r i j k = true := by
    apply walk_sound r (r/2-1) 1 i j k hij hjk (by omega) he (by omega) (by omega) (by omega)
    simpa only [test, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right] using ht
  exact of_decide_eq_true h

private def run : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, r => test r && run n (r+1)

private def good (a b : ℕ) : Prop := ∀ r, a ≤ r → r < b → test r = true

private theorem sound (n a : ℕ) (h : run n a = true) : good a (a+n) := by
  induction n generalizing a with
  | zero => intro r hl hu; omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    intro r hl hu
    rcases hl.eq_or_lt with e | l
    · exact e ▸ h.1
    exact ih (a+1) h.2 r (by omega) (by omega)

private theorem join {a b c : ℕ} (l : good a b) (r : good b c) : good a c := by
  intro i hl hu
  rcases lt_or_ge i b with lt | ge
  · exact l i hl lt
  · exact r i ge hu

set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part301 : good 301 309 := sound 8 301 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part309 : good 309 317 := sound 8 309 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part317 : good 317 325 := sound 8 317 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part325 : good 325 333 := sound 8 325 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part333 : good 333 341 := sound 8 333 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part341 : good 341 349 := sound 8 341 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part349 : good 349 357 := sound 8 349 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part357 : good 357 365 := sound 8 357 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part365 : good 365 373 := sound 8 365 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part373 : good 373 381 := sound 8 373 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part381 : good 381 389 := sound 8 381 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part389 : good 389 397 := sound 8 389 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part397 : good 397 405 := sound 8 397 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part405 : good 405 413 := sound 8 405 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part413 : good 413 421 := sound 8 413 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part421 : good 421 429 := sound 8 421 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part429 : good 429 437 := sound 8 429 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part437 : good 437 445 := sound 8 437 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part445 : good 445 453 := sound 8 445 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part453 : good 453 461 := sound 8 453 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part461 : good 461 469 := sound 8 461 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part469 : good 469 477 := sound 8 469 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part477 : good 477 485 := sound 8 477 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part485 : good 485 493 := sound 8 485 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part493 : good 493 501 := sound 8 493 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part501 : good 501 509 := sound 8 501 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part509 : good 509 517 := sound 8 509 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part517 : good 517 525 := sound 8 517 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part525 : good 525 533 := sound 8 525 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part533 : good 533 541 := sound 8 533 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part541 : good 541 549 := sound 8 541 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part549 : good 549 557 := sound 8 549 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part557 : good 557 565 := sound 8 557 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part565 : good 565 573 := sound 8 565 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part573 : good 573 581 := sound 8 573 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part581 : good 581 589 := sound 8 581 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part589 : good 589 597 := sound 8 589 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part597 : good 597 601 := sound 4 597 (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem complete : good 301 601 :=
  (join (join (join (join (join part301 part309) (join part317 part325))
    (join (join part333 part341)
    (join part349 (join part357 part365))))
    (join (join (join part373 part381)
    (join part389 (join part397 part405)))
    (join (join part413 part421)
    (join part429 (join part437 part445)))))
    (join (join (join (join part453 part461) (join part469 part477))
    (join (join part485 part493)
    (join part501 (join part509 part517))))
    (join (join (join part525 part533)
    (join part541 (join part549 part557)))
    (join (join part565 part573)
    (join part581 (join part589 part597))))))

theorem classify (r i j k : ℕ) (hl : 300 < r) (hu : r ≤ 600)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (he : 2*r.choose j = r.choose i + r.choose k) :
    j-i = k-j ∧ j-i ≤ 2 ∧ (r-2*j)^2 = r + 2*(j-i) :=
  test_sound r i j k (complete r hl (by omega)) hij hjk hk he

end PascalWitness

theorem OMA.solution : OMA.R_oeis_a062730_R3_H3_R1_H2_R1.H1 := by
  intro r i j k hl hu _ hij hjk hk _ hgap _ _ _ _ _ _ he
  have e := (PascalWitness.classify r i j k hl hu hij hjk hk he).1
  exact (Nat.ne_of_lt hgap e.symm).elim
