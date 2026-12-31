import OMAReductions.R_oeis_a179785_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A179785 and https://oeis.org/A179784 by Artur Jasinski.
-- Finite-range reduction by @thatoneguy006, following @MBimrose's notes.
-- We include squares, always using the largest square *strictly* below x^7.
-- We also cover the beginning of the infinite tail.

open OMA.S_oeis_a179785

-- Newton's method only proposes a witness. Each check establishes two
-- inequalities on integers, so a rounding error could only make it fail.
private def descend (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | j+1, r => descend n j ((r+n/r)/2)

private def tryGap (x m : ℕ) : Bool :=
  let n := x^7
  let r := descend n 6 (2^(n.log2/2+1))
  let s := if r*r < n then r else r-1
  decide (s*s+m ≤ n) && decide (n ≤ (s+1)*(s+1))

private def scan (a m : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => tryGap (a+j) m && scan a m j

private def Covers (a b m : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x → x < b → m ≤ x^7 - (Nat.sqrt (x^7-1))^2

private lemma checked (x m : ℕ) (lo : 2 ≤ x) (h : tryGap x m = true) :
    m ≤ x^7 - (Nat.sqrt (x^7-1))^2 := by
  let n := x^7
  let r := descend n 6 (2^(n.log2/2+1))
  let s := if r*r < n then r else r-1
  have hh : s*s+m ≤ n ∧ n ≤ (s+1)*(s+1) := by
    simpa only [tryGap,Bool.and_eq_true,decide_eq_true_eq] using h
  have hn : 0 < n := by unfold n; positivity
  have upper : Nat.sqrt (n-1) ≤ s := by
    by_contra! hgt
    have le := Nat.le_sqrt'.mp (show s+1 ≤ Nat.sqrt (n-1) from hgt)
    rw [sq] at le
    omega
  have hsq := Nat.pow_le_pow_left upper 2
  rw [sq s] at hsq
  change m ≤ n - (Nat.sqrt (n-1))^2
  omega

private lemma certify (a b m : ℕ) (ha : 2 ≤ a) (h : scan a m (b-a) = true) :
    Covers a b m := by
  have all (j i : ℕ) (hi : i < j) (ok : scan a m j = true) : tryGap (a+i) m = true := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [scan, Bool.and_eq_true] at ok
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · exact ok.1
      · exact ih lt ok.2
  intro x hx hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
  exact checked _ _ (by omega) (all (b-a) i (by omega) h)

private lemma glue {a b c m : ℕ} (h : Covers a b m) (g : Covers b c m) : Covers a c m := by
  intro x lo hi
  rcases lt_or_ge x b with lt|ge
  · exact h x lo lt
  · exact g x ge hi

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg2 : Covers 2 3 7 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg3 : Covers 3 6 71 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg6 : Covers 6 8 95 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg8 : Covers 8 10 448 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg10 : Covers 10 14 1756 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg14 : Covers 14 18 2215 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg18 : Covers 18 20 3983 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg20 : Covers 20 28 6271 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg28 : Covers 28 30 15231 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg30 : Covers 30 39 26775 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg39 : Covers 39 55 26870 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg55 : Covers 55 59 57475 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg59 : Covers 59 88 102703 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg88 : Covers 88 239 221916 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg239 : Covers 239 255 257963 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg255 : Covers 255 257 9053750 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg257 : Covers 257 374 9297464 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg374 : Covers 374 387 9321703 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg387 : Covers 387 477 27188154 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg477 : Covers 477 1136 48787589 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg1136 : Covers 1136 1221 62396287 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg1221 : Covers 1221 2821 83146412 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg2821 : Covers 2821 4421 83146412 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg4421 : Covers 4421 6021 83146412 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg6021 : Covers 6021 7621 83146412 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg7621 : Covers 7621 9104 83146412 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg9104 : Covers 9104 10704 152244535 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg10704 : Covers 10704 10959 152244535 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg10959 : Covers 10959 12559 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg12559 : Covers 12559 14159 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg14159 : Covers 14159 15759 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg15759 : Covers 15759 17359 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg17359 : Covers 17359 18959 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg18959 : Covers 18959 20559 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg20559 : Covers 20559 22159 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg22159 : Covers 22159 23759 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg23759 : Covers 23759 25359 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg25359 : Covers 25359 26959 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg26959 : Covers 26959 28559 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg28559 : Covers 28559 30159 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg30159 : Covers 30159 31759 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg31759 : Covers 31759 33359 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg33359 : Covers 33359 34959 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg34959 : Covers 34959 35962 44475611670 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg35962 : Covers 35962 37562 74378479183 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg37562 : Covers 37562 39162 74378479183 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg39162 : Covers 39162 40762 74378479183 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg40762 : Covers 40762 42362 74378479183 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg42362 : Covers 42362 43783 74378479183 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg43783 : Covers 43783 45383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg45383 : Covers 45383 46983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg46983 : Covers 46983 48583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg48583 : Covers 48583 50183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg50183 : Covers 50183 51783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg51783 : Covers 51783 53383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg53383 : Covers 53383 54983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg54983 : Covers 54983 56583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg56583 : Covers 56583 58183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg58183 : Covers 58183 59783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg59783 : Covers 59783 61383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg61383 : Covers 61383 62983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg62983 : Covers 62983 64583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg64583 : Covers 64583 66183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg66183 : Covers 66183 67783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg67783 : Covers 67783 69383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg69383 : Covers 69383 70983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg70983 : Covers 70983 72583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg72583 : Covers 72583 74183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg74183 : Covers 74183 75783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg75783 : Covers 75783 77383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg77383 : Covers 77383 78983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg78983 : Covers 78983 80583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg80583 : Covers 80583 82183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg82183 : Covers 82183 83783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg83783 : Covers 83783 85383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg85383 : Covers 85383 86983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg86983 : Covers 86983 88583 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg88583 : Covers 88583 90183 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg90183 : Covers 90183 91783 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg91783 : Covers 91783 93383 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg93383 : Covers 93383 94983 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg94983 : Covers 94983 96569 179884971502 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg96569 : Covers 96569 98169 929051699593 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg98169 : Covers 98169 99769 929051699593 :=
  certify _ _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private lemma seg99769 : Covers 99769 100001 929051699593 :=
  certify _ _ _ (by decide) (by decide +kernel)

private def Packed (bound : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: ps => Covers p.1 ((ps.headD (bound,0)).1) p.2 ∧
      (∀ q ∈ ps, p.2 ≤ q.2) ∧ Packed bound ps

private lemma all_records : Packed 100001 records := by
  exact ⟨seg2, by decide,
    seg3, by decide,
    seg6, by decide,
    seg8, by decide,
    seg10, by decide,
    seg14, by decide,
    seg18, by decide,
    seg20, by decide,
    seg28, by decide,
    seg30, by decide,
    seg39, by decide,
    seg55, by decide,
    seg59, by decide,
    seg88, by decide,
    seg239, by decide,
    seg255, by decide,
    seg257, by decide,
    seg374, by decide,
    seg387, by decide,
    seg477, by decide,
    seg1136, by decide,
    (glue (glue seg1221 seg2821) (glue seg4421 (glue seg6021 seg7621))), by decide,
    (glue seg9104 seg10704), by decide,
    (glue (glue (glue (glue seg10959 seg12559) (glue seg14159 seg15759)) (glue (glue seg17359 seg18959) (glue seg20559 seg22159))) (glue (glue (glue seg23759 seg25359) (glue seg26959 seg28559)) (glue (glue seg30159 seg31759) (glue seg33359 seg34959)))), by decide,
    (glue (glue seg35962 seg37562) (glue seg39162 (glue seg40762 seg42362))), by decide,
    (glue (glue (glue (glue (glue seg43783 seg45383) (glue seg46983 seg48583)) (glue (glue seg50183 seg51783) (glue seg53383 seg54983))) (glue (glue (glue seg56583 seg58183) (glue seg59783 seg61383)) (glue (glue seg62983 seg64583) (glue seg66183 seg67783)))) (glue (glue (glue (glue seg69383 seg70983) (glue seg72583 seg74183)) (glue (glue seg75783 seg77383) (glue seg78983 seg80583))) (glue (glue (glue seg82183 seg83783) (glue seg85383 seg86983)) (glue (glue seg88583 seg90183) (glue seg91783 (glue seg93383 seg94983)))))), by decide,
    (glue seg96569 (glue seg98169 seg99769)), by decide, trivial⟩

private lemma use_records (x B : ℕ) (ps : List (ℕ × ℕ)) (ht : x < B)
    (ok : Packed B ps) (p : ℕ × ℕ) (mem : p ∈ ps) (le : p.1 ≤ x) :
    p.2 ≤ x^7 - (Nat.sqrt (x^7-1))^2 := by
  induction ps generalizing p with
  | nil => simp at mem
  | cons q qs ih =>
    rw [Packed] at ok
    rcases List.mem_cons.mp mem with rfl|sub
    · rcases qs with _ | ⟨z,zs⟩
      · exact ok.1 _ le ht
      · rcases lt_or_ge x z.1 with h|h
        · exact ok.1 _ le h
        · exact (ok.2.1 z List.mem_cons_self).trans (ih ok.2.2 z List.mem_cons_self h)
    · exact ih ok.2.2 p sub le

theorem finite_gap {x : ℕ} (ht : x < 100001) :
    (records.toFinset.filter (fun p => p.1 ≤ x)).sup Prod.snd ≤
      x ^ 7 - (Nat.sqrt (x ^ 7 - 1)) ^ 2 := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hp
  exact use_records x 100001 records ht all_records p (List.mem_toFinset.mp mem) le

theorem OMA.solution : OMA.R_oeis_a179785_R1.H1 := by
  intro x _ lt _
  exact finite_gap (by omega)
