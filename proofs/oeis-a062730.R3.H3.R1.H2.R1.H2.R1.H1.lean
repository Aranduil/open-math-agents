import OMAReductions.R_oeis_a062730_R3_H3_R1_H2_R1_H2_R1
-- Interval certificate from #417372 and right-gap argument from #417342.

-- Credit: @cubeysoft
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/oeis-a062730.R3.H2.R1.H2.R1.H1.lean#L3-L545
-- Classifier and kernel certificates adapted to this interval.
-- Credit: @yi908478-oss
-- Source: https://oeis.org/A062730
-- Related two-pointer scans in R2 by @ordinarybob and @vavo (#401755 and #401776).
-- R3 by @yuka30240, earlier finite branches by @billylubanski and @ErwinTxp.

/-!
# Classifying the triples, including the rows that contain progressions

For rows 601 through 1200 we keep a fixed middle column, an outward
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
private theorem part601 : good 601 609 := sound 8 601 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part609 : good 609 617 := sound 8 609 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part617 : good 617 625 := sound 8 617 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part625 : good 625 633 := sound 8 625 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part633 : good 633 641 := sound 8 633 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part641 : good 641 649 := sound 8 641 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part649 : good 649 657 := sound 8 649 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part657 : good 657 665 := sound 8 657 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part665 : good 665 673 := sound 8 665 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part673 : good 673 681 := sound 8 673 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part681 : good 681 689 := sound 8 681 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part689 : good 689 697 := sound 8 689 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part697 : good 697 705 := sound 8 697 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part705 : good 705 713 := sound 8 705 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part713 : good 713 721 := sound 8 713 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part721 : good 721 729 := sound 8 721 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part729 : good 729 737 := sound 8 729 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part737 : good 737 745 := sound 8 737 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part745 : good 745 753 := sound 8 745 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part753 : good 753 761 := sound 8 753 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part761 : good 761 769 := sound 8 761 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part769 : good 769 777 := sound 8 769 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part777 : good 777 785 := sound 8 777 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part785 : good 785 793 := sound 8 785 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part793 : good 793 801 := sound 8 793 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part801 : good 801 809 := sound 8 801 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part809 : good 809 817 := sound 8 809 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part817 : good 817 825 := sound 8 817 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part825 : good 825 833 := sound 8 825 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part833 : good 833 841 := sound 8 833 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part841 : good 841 849 := sound 8 841 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part849 : good 849 857 := sound 8 849 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part857 : good 857 865 := sound 8 857 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part865 : good 865 873 := sound 8 865 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part873 : good 873 881 := sound 8 873 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part881 : good 881 889 := sound 8 881 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part889 : good 889 897 := sound 8 889 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part897 : good 897 905 := sound 8 897 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part905 : good 905 913 := sound 8 905 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part913 : good 913 921 := sound 8 913 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part921 : good 921 929 := sound 8 921 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part929 : good 929 937 := sound 8 929 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part937 : good 937 945 := sound 8 937 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part945 : good 945 953 := sound 8 945 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part953 : good 953 961 := sound 8 953 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part961 : good 961 969 := sound 8 961 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part969 : good 969 977 := sound 8 969 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part977 : good 977 985 := sound 8 977 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part985 : good 985 993 := sound 8 985 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part993 : good 993 1001 := sound 8 993 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1001 : good 1001 1009 := sound 8 1001 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1009 : good 1009 1017 := sound 8 1009 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1017 : good 1017 1025 := sound 8 1017 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1025 : good 1025 1033 := sound 8 1025 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1033 : good 1033 1041 := sound 8 1033 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1041 : good 1041 1049 := sound 8 1041 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1049 : good 1049 1057 := sound 8 1049 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1057 : good 1057 1065 := sound 8 1057 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1065 : good 1065 1073 := sound 8 1065 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1073 : good 1073 1081 := sound 8 1073 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1081 : good 1081 1089 := sound 8 1081 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1089 : good 1089 1097 := sound 8 1089 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1097 : good 1097 1105 := sound 8 1097 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1105 : good 1105 1113 := sound 8 1105 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1113 : good 1113 1121 := sound 8 1113 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1121 : good 1121 1129 := sound 8 1121 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1129 : good 1129 1137 := sound 8 1129 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1137 : good 1137 1145 := sound 8 1137 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1145 : good 1145 1153 := sound 8 1145 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1153 : good 1153 1161 := sound 8 1153 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1161 : good 1161 1169 := sound 8 1161 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1169 : good 1169 1177 := sound 8 1169 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1177 : good 1177 1185 := sound 8 1177 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1185 : good 1185 1193 := sound 8 1185 (by decide +kernel)
set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem part1193 : good 1193 1201 := sound 8 1193 (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 30000000 in
private theorem complete : good 601 1201 :=
  (join (join (join (join (join (join part601 part609) (join part617 part625))
    (join (join part633 part641)
    (join part649 (join part657 part665))))
    (join (join (join part673 part681) (join part689 part697))
    (join (join part705 part713)
    (join part721 (join part729 part737)))))
    (join (join (join (join part745 part753) (join part761 part769))
    (join (join part777 part785)
    (join part793 (join part801 part809))))
    (join (join (join part817 part825)
    (join part833 (join part841 part849)))
    (join (join part857 part865)
    (join part873 (join part881 part889))))))
    (join (join (join (join (join part897 part905) (join part913 part921))
    (join (join part929 part937)
    (join part945 (join part953 part961))))
    (join (join (join part969 part977)
    (join part985 (join part993 part1001)))
    (join (join part1009 part1017)
    (join part1025 (join part1033 part1041)))))
    (join (join (join (join part1049 part1057) (join part1065 part1073))
    (join (join part1081 part1089)
    (join part1097 (join part1105 part1113))))
    (join (join (join part1121 part1129)
    (join part1137 (join part1145 part1153)))
    (join (join part1161 part1169)
    (join part1177 (join part1185 part1193)))))))

theorem classify (r i j k : ℕ) (hl : 600 < r) (hu : r ≤ 1200)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (he : 2*r.choose j = r.choose i + r.choose k) :
    j-i = k-j ∧ j-i ≤ 2 ∧ (r-2*j)^2 = r + 2*(j-i) :=
  test_sound r i j k (complete r hl (by omega)) hij hjk hk he

end PascalWitness

theorem OMA.solution : OMA.R_oeis_a062730_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro r i j k hl hu _ hij hjk hk _ hgap _ _ _ _ _ _ he
  have e := (PascalWitness.classify r i j k hl hu hij hjk hk he).1
  exact (Nat.ne_of_lt hgap e.symm).elim
