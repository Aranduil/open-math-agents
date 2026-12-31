import OMAReductions.R_oeis_a062730_R3_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Source: https://oeis.org/A062730
-- Related two-pointer scans in R2 by @ordinarybob and @vavo (#401755 and #401776).
-- R3 by @yuka30240, earlier finite branches by @billylubanski and @ErwinTxp.

/-!
# Classifying the triples, including the rows that contain progressions

For rows 301 through 1200 we keep a fixed middle column, an outward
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
private theorem part597 : good 597 605 := sound 8 597 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part605 : good 605 613 := sound 8 605 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part613 : good 613 621 := sound 8 613 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part621 : good 621 629 := sound 8 621 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part629 : good 629 637 := sound 8 629 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part637 : good 637 645 := sound 8 637 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part645 : good 645 653 := sound 8 645 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part653 : good 653 661 := sound 8 653 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part661 : good 661 669 := sound 8 661 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part669 : good 669 677 := sound 8 669 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part677 : good 677 685 := sound 8 677 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part685 : good 685 693 := sound 8 685 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part693 : good 693 701 := sound 8 693 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part701 : good 701 709 := sound 8 701 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part709 : good 709 717 := sound 8 709 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part717 : good 717 725 := sound 8 717 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part725 : good 725 733 := sound 8 725 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part733 : good 733 741 := sound 8 733 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part741 : good 741 749 := sound 8 741 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part749 : good 749 757 := sound 8 749 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part757 : good 757 765 := sound 8 757 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part765 : good 765 773 := sound 8 765 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part773 : good 773 781 := sound 8 773 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part781 : good 781 789 := sound 8 781 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part789 : good 789 797 := sound 8 789 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part797 : good 797 805 := sound 8 797 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part805 : good 805 813 := sound 8 805 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part813 : good 813 821 := sound 8 813 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part821 : good 821 829 := sound 8 821 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part829 : good 829 837 := sound 8 829 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part837 : good 837 845 := sound 8 837 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part845 : good 845 853 := sound 8 845 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part853 : good 853 861 := sound 8 853 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part861 : good 861 869 := sound 8 861 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part869 : good 869 877 := sound 8 869 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part877 : good 877 885 := sound 8 877 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part885 : good 885 893 := sound 8 885 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part893 : good 893 901 := sound 8 893 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part901 : good 901 909 := sound 8 901 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part909 : good 909 917 := sound 8 909 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part917 : good 917 925 := sound 8 917 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part925 : good 925 933 := sound 8 925 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part933 : good 933 941 := sound 8 933 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part941 : good 941 949 := sound 8 941 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part949 : good 949 957 := sound 8 949 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part957 : good 957 965 := sound 8 957 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part965 : good 965 973 := sound 8 965 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part973 : good 973 981 := sound 8 973 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part981 : good 981 989 := sound 8 981 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part989 : good 989 997 := sound 8 989 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part997 : good 997 1005 := sound 8 997 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1005 : good 1005 1013 := sound 8 1005 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1013 : good 1013 1021 := sound 8 1013 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1021 : good 1021 1029 := sound 8 1021 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1029 : good 1029 1037 := sound 8 1029 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1037 : good 1037 1045 := sound 8 1037 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1045 : good 1045 1053 := sound 8 1045 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1053 : good 1053 1061 := sound 8 1053 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1061 : good 1061 1069 := sound 8 1061 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1069 : good 1069 1077 := sound 8 1069 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1077 : good 1077 1085 := sound 8 1077 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1085 : good 1085 1093 := sound 8 1085 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1093 : good 1093 1101 := sound 8 1093 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1101 : good 1101 1109 := sound 8 1101 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1109 : good 1109 1117 := sound 8 1109 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1117 : good 1117 1125 := sound 8 1117 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1125 : good 1125 1133 := sound 8 1125 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1133 : good 1133 1141 := sound 8 1133 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1141 : good 1141 1149 := sound 8 1141 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1149 : good 1149 1157 := sound 8 1149 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1157 : good 1157 1165 := sound 8 1157 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1165 : good 1165 1173 := sound 8 1165 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1173 : good 1173 1181 := sound 8 1173 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1181 : good 1181 1189 := sound 8 1181 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1189 : good 1189 1197 := sound 8 1189 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1197 : good 1197 1201 := sound 4 1197 (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem complete : good 301 1201 :=
  join (join (join (join (join (join part301 (join part309 part317))
    (join (join part325 part333)
    (join part341 part349)))
    (join (join part357 (join part365 part373))
    (join (join part381 part389)
    (join part397 part405)))) (join (join (join part413 (join part421 part429))
    (join (join part437 part445)
    (join part453 part461)))
    (join (join part469 (join part477 part485))
    (join (join part493 part501)
    (join part509 part517))))) (join (join (join (join part525 (join part533 part541))
    (join (join part549 part557)
    (join part565 part573)))
    (join (join part581 (join part589 part597))
    (join (join part605 part613)
    (join part621 part629)))) (join (join (join part637 (join part645 part653))
    (join (join part661 part669)
    (join part677 part685)))
    (join (join part693 (join part701 part709))
    (join (join part717 part725)
    (join part733 part741)))))) (join (join (join (join (join part749 (join part757 part765))
    (join (join part773 part781)
    (join part789 part797)))
    (join (join part805 (join part813 part821))
    (join (join part829 part837)
    (join part845 part853)))) (join (join (join part861 (join part869 part877))
    (join (join part885 part893)
    (join part901 part909)))
    (join (join part917 (join part925 part933))
    (join (join part941 part949)
    (join part957 part965))))) (join (join (join (join part973 (join part981 part989))
    (join (join part997 part1005)
    (join part1013 part1021)))
    (join (join part1029 (join part1037 part1045))
    (join (join part1053 part1061)
    (join part1069 part1077)))) (join (join (join part1085 (join part1093 part1101))
    (join (join part1109 part1117)
    (join part1125 part1133)))
    (join (join (join part1141 part1149)
    (join part1157 part1165))
    (join (join part1173 part1181)
    (join part1189 part1197))))))

theorem classify (r i j k : ℕ) (hl : 300 < r) (hu : r ≤ 1200)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (he : 2*r.choose j = r.choose i + r.choose k) :
    j-i = k-j ∧ j-i ≤ 2 ∧ (r-2*j)^2 = r + 2*(j-i) :=
  test_sound r i j k (complete r hl (by omega)) hij hjk hk he

end PascalWitness

theorem OMA.solution : OMA.R_oeis_a062730_R3_H2_R1_H2_R1.H1 := by
  intro r i j k hl hu _ hij hjk hk hgap _ _ _ _ _ _ _ _ _ he
  have h := PascalWitness.classify r i j k hl (by omega) hij hjk hk he
  omega
