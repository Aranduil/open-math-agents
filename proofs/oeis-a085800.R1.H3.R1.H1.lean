import OMAReductions.R_oeis_a085800_R1_H3_R1

-- Step oeis-a085800.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a085800.R1.H3.R1
-- Credit: @Falcury
-- H1 := ∀ k : ℕ, 6 ≤ k →   let m := k*(k+1)/2   let R := (Finset.univ : Finset (Nat.Partition m)).filter     (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)   let D := R.filter (fun u =>     let r := u.parts.toFinset.sup id     r+2 < 2*k ∧ r-2 ∈ u.parts)   2*(D.card+1) ≤ R.card

-- Source: https://oeis.org/A085800
-- The encoding of D by removal of two parts is suggested by the parent
-- reduction (@MonMothma1ABY). We use the odd-part recurrence with a
-- weighted estimate at the upper boundary, and a checked table for k < 30.
open Finset
namespace OddGap
-- P k n counts partitions into odd parts up to 2k-1, extended by zero below zero.

def box (k : ℕ) (n : ℤ) : Finset (Multiset ℕ) :=
  if 0 ≤ n then
    ((univ : Finset (Nat.Partition n.toNat)).filter
      (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)).image Nat.Partition.parts
  else ∅

theorem mem {k : ℕ} {n : ℤ} {s : Multiset ℕ} :
    s ∈ box k n ↔ (s.sum : ℤ) = n ∧ ∀ r ∈ s, Odd r ∧ r < 2*k := by
  unfold box
  split
  · constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact ⟨by rw [p.parts_sum]; omega, (mem_filter.mp hp).2⟩
    · rintro ⟨hs,ho⟩
      have pos : ∀ {i}, i ∈ s → 0 < i := by
        intro i hi
        obtain ⟨a,ha⟩ := (ho i hi).1
        omega
      refine mem_image.mpr ⟨⟨s,pos,by omega⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,ho⟩
  · simp only [notMem_empty, false_iff]
    omega

def P (k : ℕ) (n : ℤ) : ℤ := (box k n).card

lemma pos (k : ℕ) (n : ℤ) : 0 ≤ P k n := Int.natCast_nonneg _
lemma neg (k : ℕ) {n : ℤ} (h : n < 0) : P k n = 0 := by
  simp [P,box,not_le.mpr h]

lemma zero (n : ℤ) : P 0 n = if n = 0 then 1 else 0 := by
  have he : box 0 n = if n = 0 then {0} else ∅ := by
    ext s
    rw [mem]
    have hn : (∀ r ∈ s, Odd r ∧ r < 2*0) ↔ s = 0 := by
      constructor
      · intro h
        by_contra ht
        obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero ht
        have := (h i hi).2
        omega
      · rintro rfl; simp
    rw [hn]
    split <;> simp_all; aesop
  unfold P
  rw [he]
  split <;> simp

lemma count_cons (B : Finset (Multiset ℕ)) (r : ℕ) :
    (B.image (fun s => r ::ₘ s)).card = B.card :=
  card_image_of_injective _ (fun _ _ h => by simpa using h)

lemma recP (k : ℕ) (n : ℤ) :
    P (k+1) n = P k n + P (k+1) (n-(2*k+1)) := by
  let r := 2*k+1
  let V := (box (k+1) (n-(2*k+1))).image (fun s => r ::ₘ s)
  have he : box (k+1) n = box k n ∪ V := by
    ext s
    rw [mem_union,mem,mem]
    constructor
    · rintro ⟨es,hs⟩
      by_cases h : r ∈ s
      · right
        refine mem_image.mpr ⟨s.erase r, mem.mpr ⟨?_,?_⟩, Multiset.cons_erase h⟩
        · have e := congrArg Multiset.sum (Multiset.cons_erase h)
          rw [Multiset.sum_cons] at e
          unfold r at *
          omega
        · exact fun i hi => hs i (Multiset.mem_of_mem_erase hi)
      · left
        refine ⟨es,fun i hi => ⟨(hs i hi).1,?_⟩⟩
        obtain ⟨⟨a,ha⟩,hb⟩ := hs i hi
        have hn : i ≠ 2*k+1 := fun e => h (by unfold r; rw [← e]; exact hi)
        omega
    · rintro (⟨es,hs⟩|hs)
      · exact ⟨es,fun i hi => ⟨(hs i hi).1,by have := (hs i hi).2; omega⟩⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨et,it⟩ := mem.mp ht
      refine ⟨by rw [Multiset.sum_cons]; unfold r; omega,?_⟩
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|h
      · exact ⟨⟨k,rfl⟩,by unfold r; omega⟩
      exact it i h
  have hd : Disjoint (box k n) V := by
    refine disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    have := ((mem.mp hs).2 r (Multiset.mem_cons_self _ _)).2
    unfold r at this
    omega
  unfold P
  rw [he,card_union_of_disjoint hd,show V.card = _ from count_cons _ _, Nat.cast_add]

lemma mono {k : ℕ} (hk : 0 < k) {n m : ℤ} (h : n ≤ m) : P k n ≤ P k m := by
  induction m, h using Int.leInduction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply le_trans ih
    have H := count_cons (box k m) 1
    unfold P
    rw [← H]
    gcongr
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨e,g⟩ := mem.mp ht
    apply mem.mpr
    rw [Multiset.sum_cons]
    refine ⟨by omega,?_⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|u
    · exact ⟨⟨0,rfl⟩, by omega⟩
    exact g i u

lemma level (k : ℕ) (n : ℤ) : P k n ≤ P (k+1) n := by
  rw [recP]
  exact le_add_of_nonneg_right (pos _ _)

def B (j : ℕ) (n : ℤ) := if j = 0 then 0 else P (j+1) (n-4*j)
def C (k : ℕ) (n : ℤ) := ∑ j ∈ range k, B j n

lemma Cstep (k : ℕ) (n : ℤ) : C (k+1) n = C k n + B k n := sum_range_succ _ _

-- Count at most three copies of each part, charging its size each time.

def col (k : ℕ) (n d : ℤ) := d * (P k (n-d) + P k (n-2*d) + P k (n-3*d))
def wt (k l : ℕ) (n : ℤ) := ∑ i ∈ range l, col k n (2*i+1)

lemma wrec (k : ℕ) (n : ℤ) :
    wt (k+1) k n = wt k k n + wt (k+1) k (n-(2*k+1)) := by
  unfold wt
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold col
  rw [recP k (n-_), recP k (n-2*(2*i+1)), recP k (n-3*(2*i+1))]
  simp only [sub_right_comm n _ (2*(k:ℤ)+1)]
  ring

lemma down (k : ℕ) (n d : ℤ) (hd : 0 ≤ d) :
    col k n d ≤ col k (n-d) d + d * P k (n-d) := by
  unfold col
  rw [show n-d-d = n-2*d by ring, show n-d-2*d = n-3*d by ring]
  linarith [mul_nonneg hd (pos k (n-d-3*d))]

lemma upper (k : ℕ) (n : ℤ) : wt k k n ≤ n * P k n := by
  induction k generalizing n with
  | zero => simp [wt,zero]; split <;> simp_all
  | succ k ih =>
    induction n using WellFounded.induction (measure (fun z : ℤ => z.toNat)).wf with
    | h n hn =>
      by_cases h : n ≤ 0
      · have hz : wt (k+1) (k+1) n = 0 := by
          apply sum_eq_zero
          intro i _
          unfold col
          rw [neg _ (by omega),neg _ (by omega),neg _ (by omega)]
          ring
        rw [hz]
        rcases h.eq_or_lt with rfl|e
        · simp
        · rw [neg _ e]; simp
      let d : ℤ := 2*k+1
      have hd : 0 < d := by unfold d; omega
      have ha := hn (n-d) (show (n-d).toNat < n.toNat by omega)
      have ex (x : ℤ) : wt (k+1) (k+1) x = wt (k+1) k x + col (k+1) x d :=
        sum_range_succ _ _
      rw [ex] at ha
      rw [ex, wrec, recP k n]
      change wt k k n + wt (k+1) k (n-d) + col (k+1) n d ≤ n * (P k n + P (k+1) (n-d))
      linarith [down (k+1) n d hd.le, ih n]

lemma layer {k l t : ℕ} (hk : k > 0) (hl : l ≤ k)
    (n j : ℤ) (hj : 0 < j) (ht : j*l ≤ (t:ℤ)) :
    (l:ℤ)^2 * P k (n-(2*t-1)) ≤
      ∑ i ∈ range k, (2*(i:ℤ)+1)*P k (n-j*(2*i+1)) := by
  have sq (u : ℕ) : ∑ i ∈ range u, (2*(i:ℤ)+1) = (u:ℤ)^2 := by
    induction u with
    | zero => simp
    | succ u ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [← sq, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (fun i _ _ => mul_nonneg (by positivity) (pos k _)))
  refine sum_le_sum ?_
  intro i hi
  have hi' := mem_range.mp hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mono hk
  nlinarith [mul_nonneg hj.le (show 0 ≤ (l:ℤ)-i-1 by omega)]

lemma weightBound (t : ℕ) (n : ℤ) :
    ((t:ℤ)^2 + (↑(t/2:ℕ):ℤ)^2 + (↑(t/3:ℕ):ℤ)^2) * P (t+5) (n-(2*t-1))
      ≤ n * P (t+5) n := by
  apply le_trans _ (upper _ _)
  have a := layer (k:=t+5) (t:=t) (l:=t) (by omega) (by omega) n 1 (by decide) (by omega)
  have b := layer (k:=t+5) (t:=t) (l:=t/2) (by omega) (by omega) n 2 (by decide) (by omega)
  have c := layer (k:=t+5) (t:=t) (l:=t/3) (by omega) (by omega) n 3 (by decide) (by omega)
  unfold wt col
  simp only [mul_add, sum_add_distrib, add_mul, one_mul] at a b c ⊢
  exact add_le_add (add_le_add a b) c

lemma large (t : ℕ) (ht : 25 ≤ t) (m : ℤ)
    (hm : 2*m = ((t:ℤ)+5)*(t+6)) :
    B (t+2) m + B (t+3) m ≤ P (t+5) (m-(2*t+9)) := by
  let n : ℤ := m-(2*t+9)
  have hn : 0 < n := by dsimp [n]; nlinarith
  have hs : 2*n ≤ (t:ℤ)^2 + (↑(t/2:ℕ):ℤ)^2 + (↑(t/3:ℕ):ℤ)^2 := by
    dsimp [n]
    have hh : (25:ℤ) ≤ t := by omega
    have h2 := pow_le_pow_left₀ (show 0 ≤ (t:ℤ)-1 by omega)
      (show (t:ℤ)-1 ≤ 2*↑(t/2:ℕ) by omega) 2
    have h3 := pow_le_pow_left₀ (show 0 ≤ (t:ℤ)-2 by omega)
      (show (t:ℤ)-2 ≤ 3*↑(t/3:ℕ) by omega) 2
    push_cast at h2 h3
    nlinarith [sq_nonneg ((t:ℤ)-25)]
  have hw := (mul_le_mul_of_nonneg_right hs (pos _ _)).trans (weightBound t n)
  have he : 2 * P (t+5) (n-(2*t-1)) ≤ P (t+5) n := by
    apply le_of_mul_le_mul_left _ hn
    linarith
  have a : B (t+2) m ≤ P (t+5) (n-(2*t-1)) := by
    rw [B, if_neg (by omega)]
    apply le_trans (level (t+3) _)
    apply le_trans (level (t+4) _)
    apply mono (by omega)
    dsimp [n]; omega
  have b : B (t+3) m ≤ P (t+5) (n-(2*t-1)) := by
    rw [B, if_neg (by omega)]
    apply le_trans (level (t+4) _)
    apply mono (by omega)
    dsimp [n]; omega
  exact (add_le_add a b).trans (by rw [← two_mul]; exact he)

-- The gap at each interior maximum pays for a pair four units lower.

lemma singles (n : ℤ) (hn : 0 ≤ n) : P 1 n = 1 := by
  induction n, hn using Int.leInduction with
  | base => rw [recP 0, zero, neg _ (by norm_num)]; norm_num
  | succ n h ih =>
    rw [recP 0,zero, if_neg (by omega),show n+1-(2*(0:ℕ)+1:ℤ) = n by simp, ih, zero_add]

lemma threes (n : ℤ) : P 2 n = if n < 0 then 0 else n / 3 + 1 := by
  induction n using WellFounded.induction (measure (fun z : ℤ => z.toNat)).wf with
  | h n ih =>
    by_cases hn : n < 0
    · rw [if_pos hn,neg _ hn]
    by_cases hz : n = 0
    · subst n; rw [recP 1, singles 0 le_rfl, neg _ (by norm_num)]; norm_num
    rw [recP 1, singles n (by omega), show n-(2*↑(1:ℕ)+1)=n-3 by norm_num, ih (n-3) (show (n-3).toNat < n.toNat by omega)]
    split_ifs <;> omega

lemma many (n : ℤ) (hn : 100 ≤ n) :
    2 * P 2 (n-4) + 2 ≤ P 3 (n-18) := by
  have a (x : ℤ) : P 3 x = P 2 x + P 3 (x-5) := recP 2 x
  rw [a (n-18),a (n-18-5),a (n-18-5-5),a (n-18-5-5-5)]
  simp only [threes]
  have := pos 3 (n-18-5-5-5-5)
  split_ifs <;> omega

lemma gap (k : ℕ) (n : ℤ) :
    P k n + P (k+2) (n-(2*k+1)) ≤ P (k+2) n := by
  rw [recP (k+1) n, recP k n, recP (k+1) (n-(2*k+1))]
  have e : P (k+2) (n-(2*k+1)-(2*↑(k+1:ℕ)+1)) ≤ P (k+2) (n-(2*↑(k+1:ℕ)+1)) :=
    mono (by omega) (by omega)
  linarith

lemma first (n : ℤ) (hn : 100 ≤ n) :
    2 + 2 * C 3 n + B 3 n + B 4 n ≤ P 5 n := by
  have a : P 3 (n-8) ≤ P 2 (n-4) + P 3 (n-9) := by
    rw [recP 2 (n-8)]
    exact add_le_add (mono (by decide) (by omega)) (mono (by decide) (by omega))
  have e : P 5 n ≥ P 4 n + P 5 (n-9) := (recP 4 n).symm.le
  have ex : P 4 n = P 3 n + P 4 (n-7) := recP 3 n
  have f : P 3 n = P 2 n + P 3 (n-5) := recP 2 n
  have g : P 3 (n-8) ≤ P 3 (n-5) := mono (by decide) (by omega)
  have h : P 2 (n-4) ≤ P 2 n := mono (by decide) (by omega)
  have i : P 4 (n-12) ≤ P 4 (n-7) := mono (by decide) (by omega)
  have spare : P 5 (n-9) ≥ P 5 (n-16) + P 3 (n-9) + P 3 (n-18) := by
    have d : P 5 (n-9) = P 4 (n-9) + P 5 (n-18) := by
      rw [recP 4 (n-9)]; congr 2; omega
    have f1 : P 4 (n-9) = P 3 (n-9) + P 4 (n-16) := by
      rw [recP 3 (n-9)]; congr 2; omega
    have f2 : P 5 (n-16) = P 4 (n-16) + P 5 (n-25) := by
      rw [recP 4 (n-16)]; congr 2; omega
    have f3 := gap 3 (n-18)
    rw [show n-18-(2*↑(3:ℕ)+1)=n-25 by omega] at f3
    linarith
  norm_num [C, sum_range_succ, B]
  linarith [many n hn]

lemma interior (t : ℕ) (n : ℤ) (hn : 100 ≤ n) :
    2 + 2*C (t+3) n + B (t+3) n + B (t+4) n ≤ P (t+5) n := by
  induction t with
  | zero => exact first n hn
  | succ t ih =>
    have step : B (t+3) n + B (t+5) n ≤ P (t+6) (n-(2*↑(t+5:ℕ)+1)) := by
      unfold B
      rw [if_neg (by omega),if_neg (by omega)]
      apply le_trans _ (gap (t+4) (n-(2*↑(t+5:ℕ)+1)))
      exact add_le_add (mono (by omega) (by omega)) (mono (by omega) (by omega))
    change 2 + 2*C (t+4) n + B (t+4) n + B (t+5) n ≤ P (t+6) n
    rw [Cstep (t+3),recP (t+5)]
    linarith

lemma high (t : ℕ) (ht : 25 ≤ t) (m : ℤ) (hm : 2*m = ((t:ℤ)+5)*(t+6)) :
    2*(C (t+4) m+1) ≤ P (t+5) m := by
  have hn : 100 ≤ m := by
    have hh : (25:ℤ) ≤ t := by omega
    nlinarith
  have hi : 2 + 2*C (t+2) m + B (t+2) m + B (t+3) m ≤ P (t+4) m := by
    simpa only [show t-1+3=t+2 by omega, show t-1+4=t+3 by omega,
      show t-1+5=t+4 by omega] using interior (t-1) m hn
  rw [recP (t+4), Cstep (t+3), Cstep (t+2),show 2*↑(t+4:ℕ)+1 = (2*(t:ℤ)+9) by omega]
  linarith [large t ht m hm]

-- Row entries run backwards from m to zero. Adding part 2k+1 is a list shift.

def put (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: xs =>
    let ys := put d xs
    (a + ys.getD d 0) :: ys

def row (m : ℕ) : ℕ → List ℕ
  | 0 => List.replicate m 0 ++ [1]
  | k+1 => put (2*k) (row m k)

def tot (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tot m j + if j = 0 then 0 else (row m (j+1)).getD (4*j) 0

def test (k : ℕ) : Bool :=
  let m := k*(k+1)/2
  decide (2*(tot m (k-1)+1) ≤ (row m k).getD 0 0)

lemma plen (d : ℕ) (xs : List ℕ) : (put d xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [put, ih]

lemma rlen (m k : ℕ) : (row m k).length = m+1 := by
  induction k with
  | zero => simp [row]
  | succ k ih => rw [row,plen,ih]

lemma put_at (d : ℕ) (xs : List ℕ) (i : ℕ) :
    (put d xs).getD i 0 = xs.getD i 0 + (put d xs).getD (i+d+1) 0 := by
  induction xs generalizing i with
  | nil => simp [put, List.getD]
  | cons a xs ih =>
    cases i with
    | zero => simp [put, List.getD]
    | succ i =>
      rw [show i+1+d+1 = i+d+1+1 by omega]
      simpa [put,List.getD] using ih i

lemma start_row (m i : ℕ) : ((row m 0).getD i 0 : ℤ) = P 0 (m-i:ℤ) := by
  rw [row,zero]
  rcases lt_trichotomy i m with h|rfl|h
  · rw [if_neg (by omega)]
    simp [List.getD, List.getElem?_append, h]
  · simp [List.getD]
  · rw [if_neg (by omega)]
    simp [List.getD, List.getElem?_eq_none (show (List.replicate m 0 ++ [1]).length ≤ i by simp; omega)]

lemma entries (m k i : ℕ) :
    ((row m k).getD i 0 : ℤ) = P k (m-i:ℤ) := by
  induction k generalizing i with
  | zero => exact start_row m i
  | succ k ih =>
    induction i using WellFounded.induction (measure (fun i => m+1-i)).wf with
    | h i hii =>
      by_cases h : m < i
      · rw [neg _ (by omega)]
        simp [List.getD, List.getElem?_eq_none (show (row m (k+1)).length ≤ i by rw [rlen]; omega)]
      have e := hii (i+2*k+1) (show m + 1 - (i + 2*k + 1) < m + 1 - i by omega)
      rw [row] at e ⊢
      rw [put_at, Nat.cast_add, ih, e, recP k ((m:ℤ)-i)]
      congr 2
      omega

lemma subtotal (m j : ℕ) : (tot m j : ℤ) = C j m := by
  induction j with
  | zero => simp [tot,C]
  | succ j ih =>
    rw [tot, Nat.cast_add, ih, Cstep, B]
    split
    · simp
    · rw [entries]; push_cast; rfl

lemma low_aux {k : ℕ} (ht : test k = true) :
    2*(C (k-1) ↑(k*(k+1)/2)+1) ≤ P k ↑(k*(k+1)/2) := by
  unfold test at ht
  simp only [decide_eq_true_eq] at ht
  have h := (Int.ofNat_le.mpr ht)
  change ((2*(tot (k*(k+1)/2) (k-1)+1):ℕ):ℤ) ≤ _ at h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, subtotal, entries,
    Nat.cast_zero,sub_zero] at h
  exact h

-- The remaining 24 triangular indices.

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
lemma finite_tests (k : ℕ) (hk : 6 ≤ k) (h : k < 30) : test k = true := by
  interval_cases k <;> decide +kernel

-- Delete the maximum and its neighbor, recording the maximum separately.

def group (j : ℕ) (n : ℤ) : Finset (Multiset ℕ) :=
  if j = 0 then ∅ else
    (box (j+1) (n-4*j)).image (fun s => (2*j+1) ::ₘ (2*j-1) ::ₘ s)

lemma gc (j : ℕ) (n : ℤ) : ((group j n).card:ℤ) ≤ B j n := by
  unfold group B
  split
  · simp
  · exact Int.ofNat_le.mpr card_image_le

lemma hit {k m : ℕ} {u : Nat.Partition m}
    (hu : ∀ i ∈ u.parts, Odd i ∧ i < 2*k)
    (ht : let r := u.parts.toFinset.sup id
          r+2 < 2*k ∧ r-2 ∈ u.parts) :
    u.parts ∈ (range (k-1)).biUnion (fun j => group j m) := by
  let r := u.parts.toFinset.sup id
  change r+2 < 2*k ∧ r-2 ∈ u.parts at ht
  have sm (i) (hi : i ∈ u.parts) : i ≤ r :=
    le_sup (f:=id) (Multiset.mem_toFinset.mpr hi)
  have hr : r ∈ u.parts := by
    obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup
      (s:=u.parts.toFinset) ⟨_,Multiset.mem_toFinset.mpr ht.2⟩ id
    change r = i at e
    rw [e]
    exact Multiset.mem_toFinset.mp hi
  obtain ⟨j,hj⟩ := (hu r hr).1
  have hn := u.parts_pos ht.2
  have h1 : 2*j+1 ∈ u.parts := hj ▸ hr
  have h2 : 2*j-1 ∈ u.parts.erase (2*j+1) := by
    rw [Multiset.mem_erase_of_ne (by omega : 2*j-1 ≠ 2*j+1)]
    rw [show 2*j-1 = r-2 by omega]
    exact ht.2
  let t := (u.parts.erase (2*j+1)).erase (2*j-1)
  have he : (2*j+1) ::ₘ (2*j-1) ::ₘ t = u.parts := by
    unfold t
    rw [Multiset.cons_erase h2,Multiset.cons_erase h1]
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),?_⟩
  rw [group,if_neg (by omega)]
  refine mem_image.mpr ⟨t,mem.mpr ⟨?_,?_⟩,he⟩
  · have e := u.parts_sum
    rw [← he,Multiset.sum_cons,Multiset.sum_cons] at e
    omega
  · intro i hi
    have hu' : i ∈ u.parts := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi)
    exact ⟨(hu i hu').1,by have := sm i hu'; omega⟩

lemma conclude (k m : ℕ) (bound : 2*(C (k-1) m+1) ≤ P k m) :
    let R := (univ : Finset (Nat.Partition m)).filter
      (fun u => ∀ r ∈ u.parts, Odd r ∧ r < 2*k)
    let D := R.filter (fun u =>
      let r := u.parts.toFinset.sup id
      r+2 < 2*k ∧ r-2 ∈ u.parts)
    2*(D.card+1) ≤ R.card := by
  intro R D
  have inj (S : Finset (Nat.Partition m)) :
      (S.image Nat.Partition.parts).card = S.card :=
    card_image_of_injective _ (fun _ _ h => Nat.Partition.ext h)
  have he : P k m = R.card := by
    unfold P box
    rw [if_pos (by omega),Int.toNat_natCast,inj]
  have sub : D.image Nat.Partition.parts ⊆
      (range (k-1)).biUnion (fun j => group j m) := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨hr,ht⟩ := mem_filter.mp hu
    exact hit (mem_filter.mp hr).2 ht
  have hd := (card_le_card sub).trans card_biUnion_le
  rw [inj] at hd
  have hdi := Int.ofNat_le.mpr hd
  rw [Nat.cast_sum] at hdi
  have le : (D.card:ℤ) ≤ C (k-1) m := hdi.trans (sum_le_sum (fun j _ => gc j m))
  omega

-- Combine the two ranges.

theorem full (k : ℕ) (hk : 6 ≤ k) :
    let m := k*(k+1)/2
    2*(C (k-1) m + 1) ≤ P k m := by
  by_cases h : k < 30
  · exact low_aux (finite_tests k hk h)
  intro m
  have hm : 2*(m:ℤ) = (k:ℤ)*(k+1) := by
    have e : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with a|a
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp a) _
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by obtain ⟨i,rfl⟩ := a; exact ⟨i+1,by omega⟩)) _
    exact_mod_cast Nat.mul_div_cancel' e
  have H := high (k-5) (by omega) m (by
    rw [show (↑(k-5:ℕ):ℤ)+5 = k by omega, show (↑(k-5:ℕ):ℤ)+6 = k+1 by omega]
    exact hm)
  rwa [show k-5+4=k-1 by omega,show k-5+5=k by omega] at H
end OddGap

theorem OMA.solution : OMA.R_oeis_a085800_R1_H3_R1.H1 := by
  intro k hk
  exact OddGap.conclude k _ (OddGap.full k hk)
