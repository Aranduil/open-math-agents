import OMAReductions.R_oeis_a275489_R1_H2_R1_H2_R1

/-!
A certificate for all 602 odd moduli from 3 through 1205.

The extension, averaging and interval argument below adapt KoaOkano's proof
for at most 301 moduli (oeis-a275489.R1.H2.R1.H1, PR #359054).

Instead of reserving one child per small prime digit, choose how many children
to retain separately at each digit. At 49, for instance, keep two of seven.
This lets us exclude five expensive constraints outright at that stage.
At 17 and 19 retain four each, then beyond the first twelve digits handle
every newly completed modulus by exclusion. Only 51 constraints need
positive conditional weight before completion. Their initial weights sum
to 1711/1920 of the budget.

The mask only selects constraints. The kernel checks the local inequalities
for *every* modulus, including all the unselected ones, and checks that the
last period is divisible by all 602 moduli.
-/

namespace OddCover602
open Finset

private abbrev budget : ℕ := 1474560
private abbrev m (i : ℕ) := 2*i+3

-- At period D the price of a selected modulus a is divided by the product
-- of the numbers retained at the still missing digits of a.
private def factor (D a t k : ℕ) : ℕ :=
  if t ∣ a ∧ ¬ t ∣ D then k else 1

private def denom (D a : ℕ) : ℕ :=
  factor D a 3 2 * factor D a 9 2 * factor D a 27 2 * factor D a 81 2 *
  factor D a 5 4 * factor D a 25 3 * factor D a 7 5 * factor D a 49 2 *
  factor D a 11 6 * factor D a 13 8 * factor D a 17 4 * factor D a 19 4

private def mask : ℕ :=
  0x2000010000008000402200000800400084000010000400090000002002001002010c0020000108040010200040000400200200800040021008018000048001204200440008000040210040

private def weight (D i : ℕ) : ℕ :=
  if m i ∣ D then budget
  else if (mask >>> i) % 2 = 1 then budget / denom D (m i)
  else 0

private def keep (D p : ℕ) : ℕ :=
  if p = 3 ∧ ¬ 81 ∣ D then 2
  else if p = 5 ∧ ¬ 5 ∣ D then 4
  else if p = 5 ∧ ¬ 25 ∣ D then 3
  else if p = 7 ∧ ¬ 7 ∣ D then 5
  else if p = 7 ∧ ¬ 49 ∣ D then 2
  else if p = 11 ∧ ¬ 11 ∣ D then 6
  else if p = 13 ∧ ¬ 13 ∣ D then 8
  else if (p = 17 ∨ p = 19) ∧ ¬ p ∣ D then 4
  else 1

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

-- A large jump requires avoiding the child where this constraint hits.
private def charge (D p i : ℕ) : ℕ :=
  if keep D p * weight D i < weight (D*p) i then 1 else 0

private abbrev Valid (D p : ℕ) : Prop :=
  (2 ≤ p ∧ p.minFac = p) ∧
  total (charge D p) 602 + keep D p ≤ p ∧
  ∀ i : Fin 602, weight D i.val < weight (D*p) i.val →
    ¬ Nat.gcd (D*p) (m i.val) ∣ D

private def verify (D : ℕ) : List ℕ → Bool
  | [] => decide (∀ i : Fin 602, m i.val ∣ D)
  | p::ps => decide (Valid D p) && verify (D*p) ps


-- Check consecutive blocks separately to bound kernel memory use.
private def prefixOk (D : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => decide (Valid D p) && prefixOk (D*p) ps

private lemma joined (D : ℕ) (xs ys : List ℕ) (h : prefixOk D xs = true)
    (t : verify (D*xs.prod) ys = true) : verify D (xs ++ ys) = true := by
  induction xs generalizing D with
  | nil => simpa using t
  | cons p ps ih =>
    rw [List.prod_cons,← mul_assoc] at t
    rw [prefixOk,Bool.and_eq_true] at h
    rw [List.cons_append,verify,Bool.and_eq_true]
    exact ⟨h.1,ih (D*p) h.2 t⟩

private def d0 : ℕ := 1
private def part0 : List ℕ := [3,3,3,3,5,5,7,7,11,13,17,19,23,29,31]
private def d1 : ℕ := d0 * part0.prod
private def part1 : List ℕ := [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]
private def d2 : ℕ := d1 * part1.prod
private def part2 : List ℕ := [103,107,109,113,11,5,127,131,137,139,149,151,157,163,167]
private def d3 : ℕ := d2 * part2.prod
private def part3 : List ℕ := [13,173,179,181,191,193,197,199,211,223,227,229,233,239,241]
private def d4 : ℕ := d3 * part3.prod
private def part4 : List ℕ := [3,251,257,263,269,271,277,281,283,17,293,307,311,313,317]
private def d5 : ℕ := d4 * part4.prod
private def part5 : List ℕ := [331,337,7,347,349,353,359,19,367,373,379,383,389,397,401]
private def d6 : ℕ := d5 * part5.prod
private def part6 : List ℕ := [409,419,421,431,433,439,443,449,457,461,463,467,479,487,491]
private def d7 : ℕ := d6 * part6.prod
private def part7 : List ℕ := [499,503,509,521,523,23,541,547,557,563,569,571,577,587,593]
private def d8 : ℕ := d7 * part7.prod
private def part8 : List ℕ := [599,601,607,613,617,619,5,631,641,643,647,653,659,661,673]
private def d9 : ℕ := d8 * part8.prod
private def part9 : List ℕ := [677,683,691,701,709,719,727,3,733,739,743,751,757,761,769]
private def d10 : ℕ := d9 * part9.prod
private def part10 : List ℕ := [773,787,797,809,811,821,823,827,829,839,29,853,857,859,863]
private def d11 : ℕ := d10 * part10.prod
private def part11 : List ℕ := [877,881,883,887,907,911,919,929,937,941,947,953,31,967,971]
private def d12 : ℕ := d11 * part11.prod
private def part12 : List ℕ := [977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063]
private def d13 : ℕ := d12 * part12.prod
private def part13 : List ℕ := [1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181]
private def d14 : ℕ := d13 * part13.prod
private def part14 : List ℕ := [1187,1193,1201]
private def d15 : ℕ := d14 * part14.prod

private def schedule : List ℕ :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ []

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem initial : total (weight 1) 602 < budget := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass0 : prefixOk d0 part0 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass1 : prefixOk d1 part1 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass2 : prefixOk d2 part2 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass3 : prefixOk d3 part3 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass4 : prefixOk d4 part4 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass5 : prefixOk d5 part5 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass6 : prefixOk d6 part6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass7 : prefixOk d7 part7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass8 : prefixOk d8 part8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass9 : prefixOk d9 part9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass10 : prefixOk d10 part10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass11 : prefixOk d11 part11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass12 : prefixOk d12 part12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass13 : prefixOk d13 part13 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pass14 : prefixOk d14 part14 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma doneAll : verify d15 [] = true := by decide +kernel

private theorem checked : verify 1 schedule = true :=
  joined d0 part0 _ pass0 <|
  joined d1 part1 _ pass1 <|
  joined d2 part2 _ pass2 <|
  joined d3 part3 _ pass3 <|
  joined d4 part4 _ pass4 <|
  joined d5 part5 _ pass5 <|
  joined d6 part6 _ pass6 <|
  joined d7 part7 _ pass7 <|
  joined d8 part8 _ pass8 <|
  joined d9 part9 _ pass9 <|
  joined d10 part10 _ pass10 <|
  joined d11 part11 _ pass11 <|
  joined d12 part12 _ pass12 <|
  joined d13 part13 _ pass13 <|
  joined d14 part14 _ pass14 <|
  doneAll

private abbrev hit (r : ℕ → ℤ) (D : ℕ) (x : ℤ) (i : ℕ) : Prop :=
  ((D.gcd (m i) : ℕ) : ℤ) ∣ x - r i

private def fee (r : ℕ → ℤ) (D : ℕ) (x : ℤ) (i : ℕ) : ℕ :=
  if hit r D x i then weight D i else 0

private def child (D : ℕ) (x : ℤ) (j : ℕ) : ℤ := x + (D:ℤ) * j

private theorem inherited {r : ℕ → ℤ} {D p i j : ℕ} {x : ℤ}
    (h : hit r (D*p) (child D x j) i) : hit r D x i := by
  have h₁ : D.gcd (m i) ∣ (D*p).gcd (m i) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) p) (Nat.gcd_dvd_right _ _)
  have h₂ := dvd_trans (Int.natCast_dvd_natCast.mpr h₁) h
  have h₃ := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left D (m i))) (j:ℤ)
  unfold hit
  rw [show x-r i = child D x j - r i - (D:ℤ)*j by unfold child; ring]
  exact dvd_sub h₂ h₃

-- A modulus whose weight increases sees the new digit. Two distinct
-- hits would force the new gcd to divide D itself by coprimality.
private theorem thin {r : ℕ → ℤ} {D p i : ℕ} {x : ℤ} {S : Finset ℕ}
    (hp : p.Prime) (hs : S ⊆ range p) (hv : ¬ (D*p).gcd (m i) ∣ D) :
    (S.filter (fun j => hit r (D*p) (child D x j) i)).card ≤ 1 := by
  let g := (D*p).gcd (m i)
  have sep (a b : ℕ) (ha : a < p) (hab : b < a)
      (xa : hit r (D*p) (child D x a) i)
      (xb : hit r (D*p) (child D x b) i) : False := by
    have hg : g ∣ D*(a-b) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_sub hab.le]
      rw [show (D:ℤ) * (a-b) =
          (child D x a - r i) - (child D x b - r i) by unfold child; ring]
      exact dvd_sub xa xb
    have co := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (show 0 < a-b by omega) (by omega))
    have hh := Nat.dvd_gcd (show g ∣ D*p from Nat.gcd_dvd_left _ _) hg
    rw [Nat.gcd_mul_left,co.gcd_eq_one,mul_one] at hh
    exact hv hh
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  rcases lt_trichotomy a b with h|h|h
  · exact (sep b a (mem_range.mp (hs h₃)) h h₄ h₂).elim
  · exact h
  · exact (sep a b (mem_range.mp (hs h₁)) h h₂ h₄).elim

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
private theorem extend (r : ℕ → ℤ) (D p : ℕ) (x : ℤ)
    (h : Valid D p) (hx : (∑ i ∈ range 602, fee r D x i) < budget) :
    ∃ j < p, (∑ i ∈ range 602, fee r (D*p) (child D x j) i) < budget := by
  obtain ⟨pr,hc,hv⟩ := h
  have hp := Nat.prime_def_minFac.mpr pr
  have hk : 1 ≤ keep D p := by
    unfold keep
    split_ifs <;> decide
  rw [total_eq] at hc
  let bad (i : ℕ) := if keep D p * weight D i < weight (D*p) i then
    (range p).filter fun j => hit r (D*p) (child D x j) i else ∅
  let B := (range 602).biUnion bad
  let S := range p \ B
  have count : B.card ≤ ∑ i ∈ range 602, charge D p i := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro i hi
    dsimp only [bad, charge]
    split
    · rename_i he
      have inc := lt_of_le_of_lt (Nat.le_mul_of_pos_left (weight D i) hk) he
      exact thin hp (Finset.Subset.refl _) (hv ⟨i,mem_range.mp hi⟩ inc)
    · simp
  have sub : S ⊆ range p := sdiff_subset
  have many : keep D p ≤ S.card := by
    have hB : B ⊆ range p := by
      intro j hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      dsimp only [bad] at hi
      split at hi
      · exact (mem_filter.mp hi).1
      · simp at hi
    dsimp only [S]
    rw [card_sdiff_of_subset hB,card_range]
    omega
  have avg (i : ℕ) (hi : i ∈ range 602) :
      (∑ j ∈ S, fee r (D*p) (child D x j) i) ≤ S.card * fee r D x i := by
    by_cases ih : hit r D x i
    swap
    · have no (j : ℕ) : ¬hit r (D*p) (child D x j) i := fun hj => ih (inherited hj)
      simp only [fee,if_neg (no _),if_neg ih,sum_const_zero,mul_zero,le_refl]
    let F := S.filter fun j => hit r (D*p) (child D x j) i
    simp only [fee,if_pos ih]
    rw [← sum_filter,sum_const,smul_eq_mul]
    change F.card * weight (D*p) i ≤ S.card * weight D i
    by_cases inc : weight D i < weight (D*p) i
    swap
    · exact Nat.mul_le_mul (card_filter_le _ _) (le_of_not_gt inc)
    by_cases he : keep D p * weight D i < weight (D*p) i
    · have zero : F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hs,hj'⟩ := mem_filter.mp hj
        refine (mem_sdiff.mp hs).2 (mem_biUnion.mpr ⟨i,hi,?_⟩)
        dsimp only [bad]
        rw [if_pos he]
        exact mem_filter.mpr ⟨sub hs,hj'⟩
      simp [zero]
    · have one : F.card ≤ 1 := thin hp sub (hv ⟨i,mem_range.mp hi⟩ inc)
      exact (Nat.mul_le_mul_right _ one).trans (by
        rw [one_mul]
        exact (le_of_not_gt he).trans (Nat.mul_le_mul_right _ many))
  by_contra! no
  have contra : S.card * budget ≤ S.card * (∑ i ∈ range 602, fee r D x i) := by
    calc
      _ = ∑ _j ∈ S, budget := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ j ∈ S, ∑ i ∈ range 602, fee r (D*p) (child D x j) i :=
        sum_le_sum fun j hj => no j (mem_range.mp (sub hj))
      _ ≤ _ := by
        rw [sum_comm,Finset.mul_sum]
        exact sum_le_sum avg
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < S.card))) contra

-- Stay in the interval starting at s. After the last digit every
-- modulus divides the period, so any hit would cost the entire budget.
private theorem walk (r : ℕ → ℤ) (s : ℤ) (ps : List ℕ) (D : ℕ) (x : ℤ)
    (hc : verify D ps = true) (hl : s ≤ x) (hu : x < s+D)
    (hx : (∑ i ∈ range 602, fee r D x i) < budget) :
    ∃ y : ℤ, s ≤ y ∧ y < s + ((D*ps.prod : ℕ) : ℤ) ∧
      ∀ i < 602, ¬ (m i : ℤ) ∣ y - r i := by
  induction ps generalizing D x with
  | nil =>
    have hm : ∀ i : Fin 602, m i.val ∣ D := by simpa only [verify,decide_eq_true_eq] using hc
    refine ⟨x,hl,by simpa using hu,?_⟩
    intro i hi ha
    have hd : m i ∣ D := hm ⟨i,hi⟩
    have hit' : hit r D x i :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) ha
    have big : fee r D x i = budget := by
      rw [fee, if_pos hit']
      simp only [weight,if_pos hd]
    have le : fee r D x i ≤ ∑ k ∈ range 602, fee r D x k :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  | cons p ps ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨j,hj,he⟩ := extend r D p x hc.1 hx
    have lo : s ≤ child D x j := by
      unfold child
      exact hl.trans (le_add_of_nonneg_right (by positivity))
    have up : child D x j < s + ((D*p : ℕ) : ℤ) := by
      have hj' : (j : ℤ)+1 ≤ p := by omega
      unfold child
      push_cast
      linarith only [hu, mul_le_mul_of_nonneg_left hj' (Int.natCast_nonneg D)]
    rw [List.prod_cons,← mul_assoc]
    exact ih (D*p) _ hc.2 lo up he

theorem bound (ps : List ℕ) (hps : verify 1 ps = true) : ∀ n : ℕ, n ≤ 602 → BddAbove (OMA.S_oeis_a275489.runLengths n) := by
  intro n hn
  refine ⟨ps.prod, ?_⟩
  rintro L ⟨r,s,cover⟩
  by_contra! large
  let a : ℕ → ℤ := fun i => if h : i < n then r ⟨i,h⟩ else 0
  have hx : (∑ i ∈ range 602, fee a 1 s i) < budget := by
    apply lt_of_le_of_lt _ initial
    rw [total_eq]
    apply sum_le_sum
    intro i _
    unfold fee
    split <;> simp
  obtain ⟨y,lo,up,avoid⟩ := walk a s ps 1 s hps le_rfl (by simp) hx
  rw [one_mul] at up
  obtain ⟨i,hitI⟩ := cover y (mem_Ico.mpr ⟨lo,by omega⟩)
  apply avoid i.val (by omega)
  have e : a i.val = r i := by simp [a,i.isLt]
  rw [e]
  simpa [m] using hitI.symm.dvd

theorem result : ∀ n : ℕ, n ≤ 602 → BddAbove (OMA.S_oeis_a275489.runLengths n) := bound schedule checked

end OddCover602

theorem OMA.solution : OMA.R_oeis_a275489_R1_H2_R1_H2_R1.H1 :=
  fun n _ hn => OddCover602.result n hn
