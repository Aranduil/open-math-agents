import OMAReductions.R_oeis_a337497_R1_H2_R1_H2_R1

-- Step oeis-a337497.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a337497.R1.H2.R1.H2.R1
-- Credit: @Aranduil
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 1 < n → cnt k = n →     (log (log n) < 2000 ∨       (n : ℝ) ≤ exp (0.995 * log n) +         (((Icc 2 (k+1)).filter fun b =>           b - 1 ∈ Nat.digits b k ∧ ¬ b ∣ k+1).card : ℝ)) →     log n ^ (sqrt 2 * log n) < (k : ℝ)


/-!
## A337497, strict lower bound when the count is between 301 and 600

François Marques reported a numerical verification for a wider range
at https://oeis.org/A337497. This proof independently checks all needed
integer and real comparisons for the present range in the kernel.

Credit to @mjkang-estrella for the divisor pairing, pulse representation,
digit decomposition, and exponential estimates in the preceding step
oeis-a337497.R1.H2.R1.H1. The source is credited at the adapted lemmas.
That proof covers counts up to 300. Here each pulse has one bit per k.
This permits evaluating more than a hundred thousand k in parallel.

For b ≤ R, each position scores one point per hit, plus one if the
units digit hits. Outside these bases all hits are at the units digit,
and sending b to (k+1)/b bounds their number by the extra points plus
one. The bit planes at leaves therefore represent 0, 1 or 2. A balanced
tree of full adders propagates carries independently in each position.
One final carry chain compares each position to an interval-specific
bound. Rational power certificates then convert these counts to the
required strict real inequality. Beyond the checked intervals, the
certificate for the single endpoint 600 suffices.
-/

namespace Count600
open Finset OMA.S_oeis_a337497
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a337497.R1.H2.R1.H1.lean (via LTS Wiki), @mjkang-estrella.
-- Adapted periodic pulse and word from 12-bit counters to one bit per position.
private def B : ℕ := 2
private def unit (n : ℕ) := 1 <<< (n)

private def pulse (l p s : ℕ) :=
  if l ≤ p then unit (min s l)-1 else
  let r := (unit ((l/p+1)*p) - 1)/(unit p - 1)
  (r <<< (s)) - r

private def word (a l b s : ℕ) :=
  let p := b*s
  let r := a % p
  let z := if p-s < r then p-r else 0
  let d := if p-s < r then p+(p-s)-r else p-s-r
  (unit (min z l) - 1) ||| (if d < l then pulse (l-d) p s <<< d else 0)

private def more (a l b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, s =>
    if (b-1)*s < a+l then word a l b s ||| more a l b j (b*s) else 0

private def column (a l b : ℕ) :=
  let v := more a l b 24 b
  let w := word a l b 1
  [v ^^^ (v &&& w), w]

private def add : List ℕ → List ℕ → ℕ → List ℕ
  | x :: xs, y :: ys, c =>
    let t := x ^^^ y
    (t ^^^ c)::add xs ys ((x &&& y) ||| (t &&& c))
  | _, _, c => [c]

private def total (a l R : ℕ) : ℕ → ℕ → List ℕ
  | 0, b => if R < b then [0,0] else column a l b
  | h+1, b => if R < b then List.replicate (h+3) 0 else
      add (total a l R h b) (total a l R h (b+2^h)) 0

private def overflow : List ℕ → ℕ → ℕ → ℕ
  | [],_,z => z
  | t::ts,k,z => overflow ts (k/2) (if k%2=0 then (t ||| z) else (t &&& z))

private def good (a l R c : ℕ) : Bool :=
  Nat.beq (overflow (total a l R 13 2) (c-1) 0 &&& (unit l - 1)) 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ue (n : ℕ) : unit n = 2^(n) := by rw [unit,Nat.shiftLeft_eq,one_mul]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem up (n : ℕ) : 0 < unit n := by rw [ue];positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ub (n : ℕ) : unit n = B^n := by rw [ue];rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem onesBit (n i : ℕ) : (unit n - 1).testBit (i) = true ↔ i < n := by
  rw [ue,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private def rep (p n : ℕ) := (unit (n*p)-1)/(unit p-1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rep_succ (p : ℕ) (hp : 0 < p) (n : ℕ) :
    rep p (n+1) = unit p * rep p n + 1 := by
  let f : ℕ → ℕ := fun m => ∑ i ∈ range m, (unit p)^i
  have e (m : ℕ) : rep p m = f m := by
    have hu : 1 < unit p := by rw [ub]; exact one_lt_pow₀ (by decide : 1 < B) hp.ne'
    have eq : unit (m*p) = (unit p)^m := by rw [ub,ub,←pow_mul,mul_comm]
    have t : f m * (unit p-1) + 1 = (unit p)^m := by
      unfold f
      clear eq
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,add_mul,add_right_comm,ih,pow_succ,Nat.mul_sub,mul_one]
        have := Nat.le_mul_of_pos_right ((unit p)^m) (by omega : 0 < unit p)
        omega
    rw [rep,eq,←t,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  rw [e,e]
  unfold f
  rw [sum_range_succ',Finset.mul_sum,pow_zero]
  simp only [pow_succ']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rep_bit (n p s i : ℕ) (hs : s ≤ p) (hi : i < n*p) :
    ((rep p n)*(unit s-1)).testBit (i) = true ↔ i%p < s := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hsub : unit s - 1 < 2^(p) := by
    have le : unit s ≤ unit p := by
      rw [ub,ub]
      exact Nat.pow_le_pow_right (by decide) hs
    rw [←ue]
    have := up p
    omega
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep_succ _ hp,add_mul,one_mul,mul_assoc,ue p,Nat.testBit_two_pow_mul_add _ hsub]
    by_cases h : i < p
    · rw [if_pos (by omega),onesBit,Nat.mod_eq_of_lt h]
    · rw [if_neg (by omega),Nat.mod_eq_sub_mod (by omega : i ≥ p)]
      rw [Nat.succ_mul] at hi
      exact ih _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pulse_bit {l p s i : ℕ} (hp : 0 < p) (hs : s ≤ p) (hi : i < l) :
    (pulse l p s).testBit (i) = true ↔ i%p < s := by
  unfold pulse
  split
  · rw [onesBit,Nat.mod_eq_of_lt (by omega)]
    omega
  · have bound : l < (l/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    change ((rep p (l/p+1) <<< (s)) - rep p (l/p+1)).testBit (i) = true ↔ _
    rw [Nat.shiftLeft_eq,←ue]
    simpa only [Nat.mul_sub,mul_one] using rep_bit (l/p+1) p s i hs (hi.trans bound)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem offset {p s r i : ℕ} (hp : 0 < p) (hs : s ≤ p) (hr : r < p) :
    let z := if p-s < r then p-r else 0
    let d := if p-s < r then p+(p-s)-r else p-s-r
    (i < z ∨ (d ≤ i ∧ (i-d)%p < s)) ↔ p-s ≤ (r+i)%p := by
  intro z d
  have shift (j : ℕ) : (j%p < s) ↔ p-s ≤ (p-s+j)%p := by
    rw [←Nat.add_mod_mod]
    have := Nat.mod_lt j hp
    by_cases u : j%p < s
    · rw [Nat.mod_eq_of_lt (by omega : p-s+j%p < p)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p-s+j%p ≥ p),Nat.mod_eq_of_lt (by omega : p-s+j%p-p < p)]
      omega
  by_cases e : p-s < r
  · simp only [z,d,if_pos e]
    by_cases l : i < p-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i < p)]
      omega
    rw [Nat.mod_eq_sub_mod (by omega : r+i ≥ p)]
    by_cases u : i < p+(p-s)-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i-p < p)]
      omega
    · rw [show r+i-p=p-s+(i-(p+(p-s)-r)) by omega,←shift]
      omega
  · simp only [z,d,if_neg e]
    by_cases u : i < p-s-r
    · rw [Nat.mod_eq_of_lt (by omega : r+i < p)]
      omega
    · rw [show r+i=p-s+(i-(p-s-r)) by omega,←shift]
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem word_bit {a l b s i : ℕ} (hb : 2 ≤ b) (hs : 0 < s) (hi : i < l) :
    (word a l b s).testBit (i) = true ↔ (a+i)/s % b = b-1 := by
  let p := b*s
  have hp : 0 < p := Nat.mul_pos (by omega) hs
  have hsp : s ≤ p := Nat.le_mul_of_pos_left _ (by omega)
  let r := a%p
  let z := if p-s < r then p-r else 0
  let d := if p-s < r then p+(p-s)-r else p-s-r
  change ((unit (min z l)-1) ||| (if d < l then pulse (l-d) p s <<< d else 0)).testBit i = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true,onesBit]
  have off : i < z ∨ (d ≤ i ∧ (i-d)%p < s) ↔ p-s ≤ (a+i)%p := by
    rw [←Nat.mod_add_mod a p i]
    exact offset hp hsp (Nat.mod_lt _ hp)
  have equ : p-s ≤ (a+i)%p ↔ (a+i)/s % b = b-1 := by
    have step : (a+i)%p/s = (a+i)/s % b := by
      rw [show p = s*b by unfold p;ring,Nat.mod_mul_right_div_self]
    have : (b-1)*s = p-s := by unfold p;rw [Nat.sub_mul,one_mul]
    rw [←this,←Nat.le_div_iff_mul_le hs,step]
    have := Nat.mod_lt ((a+i)/s) (by omega : 0 < b)
    omega
  rw [←equ,←off]
  by_cases e : d ≤ i
  · rw [if_pos (by omega),Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        pulse_bit hp hsp (by omega)]
    omega
  · split
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      omega
    · simp
      omega
private def bit (v i : ℕ) : ℕ := if v.testBit (i) then 1 else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem hit {b t : ℕ} (hb : 2 ≤ b) (ht : b-1 ∈ Nat.digits b t) : b-1 ≤ t := by
  by_contra! e
  by_cases et : t = 0
  · simp [et] at ht
  rw [Nat.digits_of_lt b t et (by omega), List.mem_singleton] at ht
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem more_hit {a l b i j s : ℕ} (hb : 2 ≤ b) (hi : i < l) (hs : 0 < s)
    (rangeBound : a+i < s*b^j) (hx : b-1 ∈ Nat.digits b ((a+i)/s)) :
    (more a l b j s).testBit (i) = true := by
  induction j generalizing s with
  | zero =>
    rw [pow_zero,mul_one] at rangeBound
    simp [Nat.div_eq_of_lt rangeBound] at hx
  | succ j ih =>
    have ll := (Nat.le_div_iff_mul_le hs).mp (hit hb hx)
    have nd : (a+i)/s ≠ 0 := by intro e; simp [e] at hx
    rw [Nat.digits_eq_cons_digits_div hb nd,List.mem_cons] at hx
    rw [more,if_pos (by omega),Nat.testBit_or,Bool.or_eq_true]
    rcases hx with h|h
    · exact Or.inl ((word_bit hb hs hi).mpr h.symm)
    · rw [Nat.div_div_eq_div_mul,mul_comm s b] at h
      refine Or.inr (ih (by positivity) ?_ h)
      rwa [pow_succ',←mul_assoc,mul_comm s b] at rangeBound

private def score (a l b i : ℕ) :=
  bit (word a l b 1) i + bit (word a l b 1 ||| more a l b 24 b) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem score_dominates {a l b i : ℕ} (hb : 2 ≤ b) (hi : i < l) (le : a+l ≤ 2^25) :
    (if b ∣ a+i+1 then 1 else 0) + (if b-1 ∈ Nat.digits b (a+i) then 1 else 0) ≤
      score a l b i := by
  have hunit : (word a l b 1).testBit (i) = true ↔ (a+i)%b = b-1 := by
    simpa using word_bit (a := a) hb (show 0 < 1 by decide) hi
  apply Nat.add_le_add
  · split
    next hd =>
      have hc := Nat.mod_eq_zero_of_dvd hd
      rw [←Nat.mod_add_mod] at hc
      have he : (a+i)%b+1 ≥ b := by
        by_contra! h
        rw [Nat.mod_eq_of_lt h] at hc
        omega
      have := Nat.mod_lt (a+i) (by omega : 0 < b)
      rw [bit,if_pos (hunit.mpr (by omega))]
    · exact Nat.zero_le _
  · split
    next hd =>
      have nz : a+i ≠ 0 := by intro e;simp [e] at hd
      rw [Nat.digits_eq_cons_digits_div hb nz,List.mem_cons] at hd
      rw [bit,if_pos]
      rw [Nat.testBit_or,Bool.or_eq_true,hunit]
      rcases hd with h|h
      · exact Or.inl h.symm
      · refine Or.inr (more_hit hb hi (by omega) ?_ h)
        rw [←pow_succ']
        exact lt_of_lt_of_le (show a+i < 2^25 by omega) (Nat.pow_le_pow_left hb 25)
    · exact Nat.zero_le _

private def scores (a l R i : ℕ) := ∑ b ∈ Icc 2 R, score a l b i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pair_bound {k R : ℕ} (h : k < R*(R+1)) :
    cnt k ≤ 1 + ∑ b ∈ Icc 2 R,
      ((if b ∣ k+1 then 1 else 0)+(if b-1 ∈ Nat.digits b k then 1 else 0)) := by
  let s := (Icc 2 (k+1)).filter fun b => b-1 ∈ Nat.digits b k
  let v := (Icc 2 R).filter fun b => b ∣ k+1
  have small : (s.filter fun b => b ≤ R).card ≤
      ((Icc 2 R).filter fun b => b-1 ∈ Nat.digits b k).card := by
    apply card_le_card
    intro b hb
    simp only [s,mem_filter,mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1.1,hb.2⟩,hb.1.2⟩
  have large (b : ℕ) (hb : b ∈ s.filter fun b => ¬ b ≤ R) :
      b*((k+1)/b) = k+1 ∧ 1 ≤ (k+1)/b ∧ (k+1)/b ≤ R := by
    simp only [s,mem_filter,mem_Icc] at hb
    obtain ⟨⟨⟨bl,bu⟩,mem⟩,he⟩ := hb
    have hbb : k < (b-1)*b :=
      h.trans_le (Nat.mul_le_mul (by omega) (by omega))
    have ht : k%b = b-1 := by
      have nk : k ≠ 0 := by intro e;simp [e] at mem
      rw [Nat.digits_eq_cons_digits_div bl nk,List.mem_cons] at mem
      rcases mem with e|e
      · exact e.symm
      · exact False.elim ((Nat.not_lt_of_ge (hit bl e))
          ((Nat.div_lt_iff_lt_mul (by omega)).mpr hbb))
    have div : b ∣ k+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [←Nat.mod_add_mod,ht,Nat.sub_add_cancel (by omega),Nat.mod_self]
    have hu : k+1 ≤ R*b := h.trans_le (Nat.mul_le_mul_left R (by omega))
    refine ⟨Nat.mul_div_cancel' div,(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),?_⟩
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    exact (Nat.div_mul_le_self _ _).trans hu
  have big : (s.filter fun b => ¬ b ≤ R).card ≤ (insert 1 v).card := by
    apply card_le_card_of_injOn (fun b => (k+1)/b)
    · intro b hb
      obtain ⟨he,hl,hu⟩ := large b hb
      change (k+1)/b ∈ insert 1 v
      rcases eq_or_ne ((k+1)/b) 1 with e|e
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,
          ⟨b,by rw [mul_comm,he]⟩⟩))
    · intro b hb d hd e
      obtain ⟨e1,hl,_⟩ := large b hb
      have e2 := (large d hd).1
      change (k+1)/b = (k+1)/d at e
      rw [←e] at e2
      exact Nat.eq_of_mul_eq_mul_right hl (e1.trans e2.symm)
  have big' := big.trans (Finset.card_insert_le 1 v)
  have split := card_filter_add_card_filter_not (s := s) (fun b => b ≤ R)
  change s.card ≤ _
  rw [sum_add_distrib,←card_filter,←card_filter]
  unfold v at big'
  omega



/-- The selected bit of each plane gives one digit of this count. -/
private def value (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => bit x i + 2 * value i xs

private theorem add_width (xs ys : List ℕ) (c : ℕ) (he : xs.length = ys.length) :
    (add xs ys c).length = xs.length+1 := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp [add] at *
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      simp only [add,List.length_cons,ih ys _ he]

private theorem add_value (i : ℕ) (xs ys : List ℕ) (c : ℕ) (he : xs.length = ys.length) :
    value i (add xs ys c) = value i xs + value i ys + bit c i := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp [value,add] at *
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      simp only [add, value, ih ys _ he, bit, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

private theorem overflow_bound (i : ℕ) (xs : List ℕ) (k z : ℕ)
    (hz : (overflow xs k z).testBit i = false) : value i xs + bit z i ≤ k := by
  induction xs generalizing k z with
  | nil => simp [overflow] at hz; simp [value,bit,hz]
  | cons x xs ih =>
    rw [overflow] at hz
    have hc := ih _ _ hz
    rw [value]
    split at hc <;> simp only [bit,Nat.testBit_or,Nat.testBit_and] at hc ⊢
    all_goals cases hx : x.testBit i <;> cases h : z.testBit i <;> simp [hx,h] at hc ⊢ <;> omega

private theorem column_value (a l b i : ℕ) :
    value i (column a l b) = score a l b i := by
  simp only [column,value,bit,score,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases (word a l b 1).testBit i <;> cases (more a l b 24 b).testBit i <;> decide

private theorem total_width (a l R h b : ℕ) :
    (total a l R h b).length = h+2 := by
  induction h generalizing b with
  | zero => rw [total]; split <;> rfl
  | succ h ih =>
    rw [total]
    split
    · simp
    · rw [add_width _ _ _ ((ih b).trans (ih _).symm),ih]

private theorem total_value (a l R i h b : ℕ) :
    value i (total a l R h b) =
      ∑ j ∈ range (2^h), if b+j ≤ R then score a l (b+j) i else 0 := by
  induction h generalizing b with
  | zero =>
    rw [total]
    split
    next ht => simp [value,bit,not_le_of_gt ht]
    next ht => simp [column_value,le_of_not_gt ht]
  | succ h ih =>
    rw [total]
    split
    next ht =>
      rw [sum_eq_zero (fun j _ => if_neg (by omega))]
      have hz : ∀ t : ℕ, value i (List.replicate t 0) = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ k h => simp [value, List.replicate_succ,bit,h]
      apply hz
    · rw [add_value _ _ _ _ ((total_width _ _ _ _ _).trans (total_width _ _ _ _ _).symm),
          ih,ih,pow_succ,mul_two,sum_range_add]
      simp only [bit,Nat.zero_testBit,Bool.false_eq_true,↓reduceIte,Nat.add_zero,add_assoc]

private theorem good_bound {a l R c i : ℕ} (hr : 1 ≤ R) (hu : R ≤ 8193) (hc : 1 ≤ c)
    (hi : i < l) (hg : good a l R c = true) : scores a l R i < c := by
  rw [good, Nat.beq_eq] at hg
  have hh := congrArg (fun z : ℕ => z.testBit i) hg
  simp only [Nat.testBit_and, (onesBit l i).mpr hi, Bool.and_true, Nat.zero_testBit] at hh
  have ho := overflow_bound _ _ _ _ hh
  rw [total_value] at ho
  have hsum : scores a l R i ≤ ∑ j ∈ range (2^13), if 2+j ≤ R then score a l (2+j) i else 0 := by
    have he : Icc 2 R = (range (R-1)).image (fun j : ℕ => 2+j) := by
      ext t
      simp only [mem_Icc,mem_image,mem_range]
      constructor
      · intro h; exact ⟨t-2,by omega,by omega⟩
      · rintro ⟨j,h,rfl⟩;omega
    unfold scores
    rw [he,sum_image (by intro x _ y _ h;exact Nat.add_left_cancel h)]
    apply le_trans (b := ∑ j ∈ range (R-1), if 2+j ≤ R then score a l (2+j) i else 0)
    · apply sum_le_sum
      intro j hj; have := mem_range.mp hj
      rw [if_pos (by omega)]
    · apply sum_le_sum_of_subset_of_nonneg
      · exact range_mono (by omega)
      · intros; exact Nat.zero_le _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a337497.R1.H2.R1.H1.lean (via LTS Wiki), @mjkang-estrella.
-- Real comparison certificates and pairing used below.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem interval_bound {a l R c : ℕ} (hr : 1 ≤ R) (hc : 1 ≤ c)
    (hn : R ≤ 8193) (hu : a+l ≤ R*(R+1)) (hh : a+l ≤ 2^25)
    (h : good a l R c = true) (k : ℕ) (hl : a ≤ k) (hk : k < a+l) : cnt k ≤ c := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < l := by omega
  have sc := good_bound hr hn hc hi h
  apply le_trans (pair_bound (hk.trans_le hu))
  apply le_trans (b := 1 + scores a l R i) _ (by omega)
  apply Nat.add_le_add_left
  exact sum_le_sum fun _ hb => score_dominates (mem_Icc.mp hb).1 hi hh

open Real

/- A lower bound for the exponential with a rational base. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem exp_power (N : ℕ) (hn : 0 < N) (u : ℝ) (hu : 0 ≤ u / N + 1) :
    (u / N + 1) ^ N ≤ exp u := by
  have h := pow_le_pow_left₀ hu (Real.add_one_le_exp (u / N)) N
  rwa [←Real.exp_nat_mul,mul_div_cancel₀ u (by positivity : (N:ℝ) ≠ 0)] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem log_bound {N D a b x : ℕ} (hn : 0 < N) (hd : 0 < D) (hb : 0 < b)
    (h : a * (D*N)^N ≤ b * (x+D*N)^N) :
    (a : ℝ)/b ≤ exp ((x:ℝ)/D) := by
  refine le_trans ?_ (exp_power N hn ((x:ℝ)/D) (by positivity))
  rw [div_div,div_add_one (by positivity),div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (b:ℝ)]
  exact_mod_cast h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem exp_bound {N D a z : ℕ} (hn : 0 < N) (hd : 0 < D)
    (hz : z < D*N) (h : (D*N)^N < a*(D*N-z)^N) : exp ((z:ℝ)/D) < a := by
  have hp : (z:ℝ) < (D:ℝ)*N := by exact_mod_cast hz
  have he : -((z:ℝ)/D)/N + 1 = ((D:ℝ)*N-z)/(D*N) := by
    rw [neg_div,div_div]
    field_simp
    ring
  have hh := exp_power N hn (-((z:ℝ)/D)) (by rw [he]; exact div_nonneg (by linarith) (by positivity))
  rw [he,div_pow] at hh
  rw [←inv_inv (exp _),←exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a))
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  have hw := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hz.le] at hw
  exact hw

private noncomputable def target (n : ℕ) : ℝ := log n ^ (√2 * log n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem realCert {N D : ℕ} (hn : 0 < N) (hd : 0 < D) (c a x y z : ℕ)
    (hx : c*(D*N)^N ≤ 1*(x+D*N)^N) (hy : x*(D*N)^N ≤ D*(y+D*N)^N)
    (hm : 141422*x*y ≤ 100000*D*z) (hz : z < D*N) (he : (D*N)^N < a*(D*N-z)^N)
    (n : ℕ) (hn1 : 1 < n) (hc : n ≤ c) : target n < a := by
  have hpos : 0 < log n := Real.log_pos (by exact_mod_cast hn1)
  have lx : log n ≤ (x:ℝ)/D := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact le_trans (Nat.cast_le.mpr hc) (by simpa using log_bound hn hd (by decide) hx)
  have ly : log (log n) ≤ (y:ℝ)/D :=
    (Real.log_le_iff_le_exp hpos).mpr (lx.trans (log_bound hn hd hd hy))
  have rt : √2 ≤ (141422 : ℝ)/100000 := by rw [Real.sqrt_le_iff];norm_num
  rw [target,Real.rpow_def_of_pos hpos]
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) (exp_bound hn hd hz he)
  have mul := mul_le_mul rt lx hpos.le (by norm_num)
  apply le_trans (mul_le_mul ly mul (by positivity) (by positivity))
  have hw : (141422:ℝ)*x*y ≤ 100000*D*z := by exact_mod_cast hm
  field_simp
  nlinarith only [hw]


private def passed (a b : ℕ) : Prop :=
  ∀ k : ℕ, a ≤ k → k < b → 300 < cnt k → target (cnt k) < k

private theorem cell (a l R c : ℕ) (hr : 1 ≤ R) (hc : 1 ≤ c)
    (hn : R ≤ 8193) (hu : a+l ≤ R*(R+1)) (hh : a+l ≤ 2^25)
    (hreal : ∀ n : ℕ, 300 < n → n ≤ c → target n < a)
    (h : good a l R c = true) : passed a (a+l) := by
  intro k hl hk hp
  exact lt_of_lt_of_le (hreal _ hp (interval_bound hr hc hn hu hh h k hl hk)) (Nat.cast_le.mpr hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem combine {a b c : ℕ} (h₁ : passed a b) (h₂ : passed b c) : passed a c := by
  intro k ha hc hp
  rcases lt_or_ge k b with h|h
  · exact h₁ k ha h hp
  · exact h₂ k h hc hp


private structure Checked (P : Prop) : Type where
  proof : P


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real305 : ∀ n : ℕ, 1 < n → n ≤ 305 → target n < (1348050 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 305 1348050 572082 174416 1411113
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real340 : ∀ n : ℕ, 1 < n → n ≤ 340 → target n < (2058534 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 340 2058534 582947 176298 1453428
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real345 : ∀ n : ℕ, 1 < n → n ≤ 345 → target n < (2179487 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 345 2179487 584407 176548 1459135
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real350 : ∀ n : ℕ, 1 < n → n ≤ 350 → target n < (2305793 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 350 2305793 585846 176794 1464766
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real365 : ∀ n : ℕ, 1 < n → n ≤ 365 → target n < (2718305 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 365 2718305 590043 177508 1481217
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real370 : ∀ n : ℕ, 1 < n → n ≤ 370 → target n < (2867477 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 370 2867477 591404 177738 1486557
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real375 : ∀ n : ℕ, 1 < n → n ≤ 375 → target n < (3022991 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 375 3022991 592747 177965 1491836
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real380 : ∀ n : ℕ, 1 < n → n ≤ 380 → target n < (3184612 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 380 3184612 594071 178188 1497042
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real385 : ∀ n : ℕ, 1 < n → n ≤ 385 → target n < (3352928 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 385 3352928 595379 178408 1502190
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real390 : ∀ n : ℕ, 1 < n → n ≤ 390 → target n < (3527951 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 390 3527951 596669 178625 1507276
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real395 : ∀ n : ℕ, 1 < n → n ≤ 395 → target n < (3709735 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 395 3709735 597944 178838 1512298
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real400 : ∀ n : ℕ, 1 < n → n ≤ 400 → target n < (3898506 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 400 3898506 599202 179048 1517259
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real405 : ∀ n : ℕ, 1 < n → n ≤ 405 → target n < (4094506 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 405 4094506 600444 179255 1522162
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real410 : ∀ n : ℕ, 1 < n → n ≤ 410 → target n < (4297909 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 410 4297909 601671 179459 1527008
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real415 : ∀ n : ℕ, 1 < n → n ≤ 415 → target n < (4509386 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 415 4509386 602884 179661 1531809
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real420 : ∀ n : ℕ, 1 < n → n ≤ 420 → target n < (4728194 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 420 4728194 604082 179859 1536545
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real425 : ∀ n : ℕ, 1 < n → n ≤ 425 → target n < (4955139 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 425 4955139 605265 180055 1541231
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real430 : ∀ n : ℕ, 1 < n → n ≤ 430 → target n < (5190329 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 430 5190329 606435 180248 1545866
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real435 : ∀ n : ℕ, 1 < n → n ≤ 435 → target n < (5434126 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 435 5434126 607591 180439 1550454
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real440 : ∀ n : ℕ, 1 < n → n ≤ 440 → target n < (5686530 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 440 5686530 608735 180627 1554992
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real445 : ∀ n : ℕ, 1 < n → n ≤ 445 → target n < (5947325 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 445 5947325 609865 180812 1559474
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real450 : ∀ n : ℕ, 1 < n → n ≤ 450 → target n < (6217281 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 450 6217281 610982 180995 1563911
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real455 : ∀ n : ℕ, 1 < n → n ≤ 455 → target n < (6496761 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 455 6496761 612087 181176 1568306
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real460 : ∀ n : ℕ, 1 < n → n ≤ 460 → target n < (6786156 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 460 6786156 613181 181355 1572662
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real465 : ∀ n : ℕ, 1 < n → n ≤ 465 → target n < (7084543 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 465 7084543 614262 181531 1576963
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real470 : ∀ n : ℕ, 1 < n → n ≤ 470 → target n < (7393090 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 470 7393090 615332 181705 1581224
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real475 : ∀ n : ℕ, 1 < n → n ≤ 475 → target n < (7711758 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 475 7711758 616390 181877 1585442
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real480 : ∀ n : ℕ, 1 < n → n ≤ 480 → target n < (8040220 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 480 8040220 617437 182046 1589611
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real485 : ∀ n : ℕ, 1 < n → n ≤ 485 → target n < (8380156 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 485 8380156 618474 182214 1593750
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real490 : ∀ n : ℕ, 1 < n → n ≤ 490 → target n < (8730970 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 490 8730970 619500 182380 1597849
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real495 : ∀ n : ℕ, 1 < n → n ≤ 495 → target n < (9092649 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 495 9092649 620515 182544 1601906
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real500 : ∀ n : ℕ, 1 < n → n ≤ 500 → target n < (9464765 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 500 9464765 621520 182705 1605915
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real505 : ∀ n : ℕ, 1 < n → n ≤ 505 → target n < (9849252 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 505 9849252 622515 182865 1609895
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real510 : ∀ n : ℕ, 1 < n → n ≤ 510 → target n < (10246487 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 510 10246487 623501 183024 1613847
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real515 : ∀ n : ℕ, 1 < n → n ≤ 515 → target n < (10654626 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 515 10654626 624477 183180 1617751
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real520 : ∀ n : ℕ, 1 < n → n ≤ 520 → target n < (11075587 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 520 11075587 625443 183335 1621624
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real525 : ∀ n : ℕ, 1 < n → n ≤ 525 → target n < (11509035 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 525 11509035 626400 183488 1625461
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real530 : ∀ n : ℕ, 1 < n → n ≤ 530 → target n < (11955020 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 530 11955020 627348 183639 1629261
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real535 : ∀ n : ℕ, 1 < n → n ≤ 535 → target n < (12413567 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 535 12413567 628287 183788 1633023
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real540 : ∀ n : ℕ, 1 < n → n ≤ 540 → target n < (12886479 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 540 12886479 629218 183936 1636760
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real545 : ∀ n : ℕ, 1 < n → n ≤ 545 → target n < (13373528 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 545 13373528 630140 184083 1640468
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real550 : ∀ n : ℕ, 1 < n → n ≤ 550 → target n < (13873848 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 550 13873848 631053 184228 1644139
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real555 : ∀ n : ℕ, 1 < n → n ≤ 555 → target n < (14387847 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 555 14387847 631958 184371 1647775
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real560 : ∀ n : ℕ, 1 < n → n ≤ 560 → target n < (14917008 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 560 14917008 632855 184513 1651385
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real565 : ∀ n : ℕ, 1 < n → n ≤ 565 → target n < (15460063 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 565 15460063 633744 184653 1654959
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real570 : ∀ n : ℕ, 1 < n → n ≤ 570 → target n < (16019201 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 570 16019201 634626 184792 1658510
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real575 : ∀ n : ℕ, 1 < n → n ≤ 575 → target n < (16593747 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 575 16593747 635499 184930 1662032
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real580 : ∀ n : ℕ, 1 < n → n ≤ 580 → target n < (17183225 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 580 17183225 636365 185066 1665521
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real585 : ∀ n : ℕ, 1 < n → n ≤ 585 → target n < (17789195 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 585 17789195 637224 185201 1668985
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real590 : ∀ n : ℕ, 1 < n → n ≤ 590 → target n < (18410272 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 590 18410272 638075 185334 1672415
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real595 : ∀ n : ℕ, 1 < n → n ≤ 595 → target n < (19048077 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 595 19048077 638919 185466 1675819
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem real600 : ∀ n : ℕ, 1 < n → n ≤ 600 → target n < (19703445 : ℕ) :=
  realCert (N := 32768) (D := 100000) (by decide) (by decide) 600 19703445 639756 185597 1679200
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem block0 : good 0 105000 324 300 = true → passed 0 105000 :=
  cell 0 105000 324 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block1 : good 105000 105000 458 300 = true → passed 105000 210000 :=
  cell 105000 105000 458 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block2 : good 210000 105000 561 300 = true → passed 210000 315000 :=
  cell 210000 105000 561 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block3 : good 315000 105000 648 300 = true → passed 315000 420000 :=
  cell 315000 105000 648 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block4 : good 420000 105000 725 300 = true → passed 420000 525000 :=
  cell 420000 105000 725 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block5 : good 525000 105000 794 300 = true → passed 525000 630000 :=
  cell 525000 105000 794 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block6 : good 630000 105000 857 300 = true → passed 630000 735000 :=
  cell 630000 105000 857 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block7 : good 735000 105000 917 300 = true → passed 735000 840000 :=
  cell 735000 105000 917 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block8 : good 840000 105000 972 300 = true → passed 840000 945000 :=
  cell 840000 105000 972 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block9 : good 945000 105000 1025 300 = true → passed 945000 1050000 :=
  cell 945000 105000 1025 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block10 : good 1050000 105000 1075 300 = true → passed 1050000 1155000 :=
  cell 1050000 105000 1075 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block11 : good 1155000 105000 1122 300 = true → passed 1155000 1260000 :=
  cell 1155000 105000 1122 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block12 : good 1260000 105000 1168 300 = true → passed 1260000 1365000 :=
  cell 1260000 105000 1168 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block13 : good 1365000 105000 1212 305 = true → passed 1365000 1470000 :=
  cell 1365000 105000 1212 305 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real305 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block14 : good 1470000 105000 1255 300 = true → passed 1470000 1575000 :=
  cell 1470000 105000 1255 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block15 : good 1575000 105000 1296 300 = true → passed 1575000 1680000 :=
  cell 1575000 105000 1296 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block16 : good 1680000 105000 1336 300 = true → passed 1680000 1785000 :=
  cell 1680000 105000 1336 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block17 : good 1785000 105000 1375 300 = true → passed 1785000 1890000 :=
  cell 1785000 105000 1375 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block18 : good 1890000 105000 1412 300 = true → passed 1890000 1995000 :=
  cell 1890000 105000 1412 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block19 : good 1995000 105000 1449 300 = true → passed 1995000 2100000 :=
  cell 1995000 105000 1449 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block20 : good 2100000 105000 1485 340 = true → passed 2100000 2205000 :=
  cell 2100000 105000 1485 340 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real340 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block21 : good 2205000 105000 1520 345 = true → passed 2205000 2310000 :=
  cell 2205000 105000 1520 345 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real345 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block22 : good 2310000 105000 1554 350 = true → passed 2310000 2415000 :=
  cell 2310000 105000 1554 350 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real350 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block23 : good 2415000 105000 1587 350 = true → passed 2415000 2520000 :=
  cell 2415000 105000 1587 350 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real350 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block24 : good 2520000 105000 1620 300 = true → passed 2520000 2625000 :=
  cell 2520000 105000 1620 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block25 : good 2625000 105000 1652 300 = true → passed 2625000 2730000 :=
  cell 2625000 105000 1652 300 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro n h₁ h₂; omega)

private theorem block26 : good 2730000 105000 1684 365 = true → passed 2730000 2835000 :=
  cell 2730000 105000 1684 365 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real365 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block27 : good 2835000 105000 1715 365 = true → passed 2835000 2940000 :=
  cell 2835000 105000 1715 365 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real365 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block28 : good 2940000 105000 1745 370 = true → passed 2940000 3045000 :=
  cell 2940000 105000 1745 370 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real370 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block29 : good 3045000 105000 1775 375 = true → passed 3045000 3150000 :=
  cell 3045000 105000 1775 375 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real375 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block30 : good 3150000 105000 1804 375 = true → passed 3150000 3255000 :=
  cell 3150000 105000 1804 375 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real375 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block31 : good 3255000 105000 1833 380 = true → passed 3255000 3360000 :=
  cell 3255000 105000 1833 380 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real380 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block32 : good 3360000 105000 1861 385 = true → passed 3360000 3465000 :=
  cell 3360000 105000 1861 385 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real385 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block33 : good 3465000 105000 1889 385 = true → passed 3465000 3570000 :=
  cell 3465000 105000 1889 385 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real385 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block34 : good 3570000 105000 1917 390 = true → passed 3570000 3675000 :=
  cell 3570000 105000 1917 390 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real390 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block35 : good 3675000 105000 1944 390 = true → passed 3675000 3780000 :=
  cell 3675000 105000 1944 390 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real390 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block36 : good 3780000 105000 1971 395 = true → passed 3780000 3885000 :=
  cell 3780000 105000 1971 395 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real395 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block37 : good 3885000 105000 1997 395 = true → passed 3885000 3990000 :=
  cell 3885000 105000 1997 395 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real395 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block38 : good 3990000 105000 2024 400 = true → passed 3990000 4095000 :=
  cell 3990000 105000 2024 400 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real400 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block39 : good 4095000 105000 2049 405 = true → passed 4095000 4200000 :=
  cell 4095000 105000 2049 405 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real405 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block40 : good 4200000 105000 2075 405 = true → passed 4200000 4305000 :=
  cell 4200000 105000 2075 405 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real405 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block41 : good 4305000 105000 2100 410 = true → passed 4305000 4410000 :=
  cell 4305000 105000 2100 410 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real410 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block42 : good 4410000 105000 2125 410 = true → passed 4410000 4515000 :=
  cell 4410000 105000 2125 410 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real410 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block43 : good 4515000 105000 2149 415 = true → passed 4515000 4620000 :=
  cell 4515000 105000 2149 415 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real415 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block44 : good 4620000 105000 2174 415 = true → passed 4620000 4725000 :=
  cell 4620000 105000 2174 415 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real415 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block45 : good 4725000 105000 2198 415 = true → passed 4725000 4830000 :=
  cell 4725000 105000 2198 415 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real415 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block46 : good 4830000 105000 2221 420 = true → passed 4830000 4935000 :=
  cell 4830000 105000 2221 420 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real420 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block47 : good 4935000 105000 2245 420 = true → passed 4935000 5040000 :=
  cell 4935000 105000 2245 420 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real420 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block48 : good 5040000 105000 2268 425 = true → passed 5040000 5145000 :=
  cell 5040000 105000 2268 425 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real425 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block49 : good 5145000 105000 2291 425 = true → passed 5145000 5250000 :=
  cell 5145000 105000 2291 425 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real425 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block50 : good 5250000 105000 2314 430 = true → passed 5250000 5355000 :=
  cell 5250000 105000 2314 430 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real430 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block51 : good 5355000 105000 2337 430 = true → passed 5355000 5460000 :=
  cell 5355000 105000 2337 430 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real430 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block52 : good 5460000 105000 2359 435 = true → passed 5460000 5565000 :=
  cell 5460000 105000 2359 435 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real435 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block53 : good 5565000 105000 2381 435 = true → passed 5565000 5670000 :=
  cell 5565000 105000 2381 435 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real435 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block54 : good 5670000 105000 2403 435 = true → passed 5670000 5775000 :=
  cell 5670000 105000 2403 435 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real435 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block55 : good 5775000 105000 2425 440 = true → passed 5775000 5880000 :=
  cell 5775000 105000 2425 440 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real440 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block56 : good 5880000 105000 2446 440 = true → passed 5880000 5985000 :=
  cell 5880000 105000 2446 440 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real440 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block57 : good 5985000 105000 2468 445 = true → passed 5985000 6090000 :=
  cell 5985000 105000 2468 445 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real445 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block58 : good 6090000 105000 2489 445 = true → passed 6090000 6195000 :=
  cell 6090000 105000 2489 445 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real445 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block59 : good 6195000 105000 2510 445 = true → passed 6195000 6300000 :=
  cell 6195000 105000 2510 445 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real445 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block60 : good 6300000 105000 2531 450 = true → passed 6300000 6405000 :=
  cell 6300000 105000 2531 450 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real450 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block61 : good 6405000 105000 2551 450 = true → passed 6405000 6510000 :=
  cell 6405000 105000 2551 450 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real450 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block62 : good 6510000 105000 2572 455 = true → passed 6510000 6615000 :=
  cell 6510000 105000 2572 455 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real455 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block63 : good 6615000 105000 2592 455 = true → passed 6615000 6720000 :=
  cell 6615000 105000 2592 455 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real455 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block64 : good 6720000 105000 2612 455 = true → passed 6720000 6825000 :=
  cell 6720000 105000 2612 455 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real455 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block65 : good 6825000 105000 2632 460 = true → passed 6825000 6930000 :=
  cell 6825000 105000 2632 460 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real460 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block66 : good 6930000 105000 2652 460 = true → passed 6930000 7035000 :=
  cell 6930000 105000 2652 460 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real460 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block67 : good 7035000 105000 2672 460 = true → passed 7035000 7140000 :=
  cell 7035000 105000 2672 460 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real460 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block68 : good 7140000 105000 2692 465 = true → passed 7140000 7245000 :=
  cell 7140000 105000 2692 465 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real465 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block69 : good 7245000 105000 2711 465 = true → passed 7245000 7350000 :=
  cell 7245000 105000 2711 465 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real465 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block70 : good 7350000 105000 2730 465 = true → passed 7350000 7455000 :=
  cell 7350000 105000 2730 465 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real465 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block71 : good 7455000 105000 2750 470 = true → passed 7455000 7560000 :=
  cell 7455000 105000 2750 470 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real470 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block72 : good 7560000 105000 2769 470 = true → passed 7560000 7665000 :=
  cell 7560000 105000 2769 470 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real470 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block73 : good 7665000 105000 2787 470 = true → passed 7665000 7770000 :=
  cell 7665000 105000 2787 470 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real470 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block74 : good 7770000 105000 2806 475 = true → passed 7770000 7875000 :=
  cell 7770000 105000 2806 475 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real475 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block75 : good 7875000 105000 2825 475 = true → passed 7875000 7980000 :=
  cell 7875000 105000 2825 475 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real475 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block76 : good 7980000 105000 2843 475 = true → passed 7980000 8085000 :=
  cell 7980000 105000 2843 475 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real475 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block77 : good 8085000 105000 2862 480 = true → passed 8085000 8190000 :=
  cell 8085000 105000 2862 480 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real480 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block78 : good 8190000 105000 2880 480 = true → passed 8190000 8295000 :=
  cell 8190000 105000 2880 480 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real480 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block79 : good 8295000 105000 2898 480 = true → passed 8295000 8400000 :=
  cell 8295000 105000 2898 480 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real480 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block80 : good 8400000 105000 2916 485 = true → passed 8400000 8505000 :=
  cell 8400000 105000 2916 485 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real485 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block81 : good 8505000 105000 2934 485 = true → passed 8505000 8610000 :=
  cell 8505000 105000 2934 485 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real485 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block82 : good 8610000 105000 2952 485 = true → passed 8610000 8715000 :=
  cell 8610000 105000 2952 485 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real485 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block83 : good 8715000 105000 2970 485 = true → passed 8715000 8820000 :=
  cell 8715000 105000 2970 485 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real485 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block84 : good 8820000 105000 2987 490 = true → passed 8820000 8925000 :=
  cell 8820000 105000 2987 490 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real490 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block85 : good 8925000 105000 3005 490 = true → passed 8925000 9030000 :=
  cell 8925000 105000 3005 490 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real490 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block86 : good 9030000 105000 3022 490 = true → passed 9030000 9135000 :=
  cell 9030000 105000 3022 490 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real490 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block87 : good 9135000 105000 3040 495 = true → passed 9135000 9240000 :=
  cell 9135000 105000 3040 495 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real495 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block88 : good 9240000 105000 3057 495 = true → passed 9240000 9345000 :=
  cell 9240000 105000 3057 495 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real495 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block89 : good 9345000 105000 3074 495 = true → passed 9345000 9450000 :=
  cell 9345000 105000 3074 495 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real495 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block90 : good 9450000 105000 3091 495 = true → passed 9450000 9555000 :=
  cell 9450000 105000 3091 495 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real495 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block91 : good 9555000 105000 3108 500 = true → passed 9555000 9660000 :=
  cell 9555000 105000 3108 500 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real500 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block92 : good 9660000 105000 3125 500 = true → passed 9660000 9765000 :=
  cell 9660000 105000 3125 500 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real500 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block93 : good 9765000 105000 3142 500 = true → passed 9765000 9870000 :=
  cell 9765000 105000 3142 500 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real500 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block94 : good 9870000 105000 3158 505 = true → passed 9870000 9975000 :=
  cell 9870000 105000 3158 505 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real505 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block95 : good 9975000 105000 3175 505 = true → passed 9975000 10080000 :=
  cell 9975000 105000 3175 505 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real505 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block96 : good 10080000 105000 3191 505 = true → passed 10080000 10185000 :=
  cell 10080000 105000 3191 505 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real505 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block97 : good 10185000 105000 3208 505 = true → passed 10185000 10290000 :=
  cell 10185000 105000 3208 505 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real505 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block98 : good 10290000 105000 3224 510 = true → passed 10290000 10395000 :=
  cell 10290000 105000 3224 510 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real510 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block99 : good 10395000 105000 3240 510 = true → passed 10395000 10500000 :=
  cell 10395000 105000 3240 510 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real510 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block100 : good 10500000 105000 3257 510 = true → passed 10500000 10605000 :=
  cell 10500000 105000 3257 510 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real510 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block101 : good 10605000 105000 3273 510 = true → passed 10605000 10710000 :=
  cell 10605000 105000 3273 510 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real510 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block102 : good 10710000 105000 3289 515 = true → passed 10710000 10815000 :=
  cell 10710000 105000 3289 515 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real515 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block103 : good 10815000 105000 3305 515 = true → passed 10815000 10920000 :=
  cell 10815000 105000 3305 515 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real515 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block104 : good 10920000 105000 3320 515 = true → passed 10920000 11025000 :=
  cell 10920000 105000 3320 515 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real515 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block105 : good 11025000 105000 3336 515 = true → passed 11025000 11130000 :=
  cell 11025000 105000 3336 515 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real515 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block106 : good 11130000 105000 3352 520 = true → passed 11130000 11235000 :=
  cell 11130000 105000 3352 520 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real520 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block107 : good 11235000 105000 3367 520 = true → passed 11235000 11340000 :=
  cell 11235000 105000 3367 520 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real520 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block108 : good 11340000 105000 3383 520 = true → passed 11340000 11445000 :=
  cell 11340000 105000 3383 520 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real520 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block109 : good 11445000 105000 3399 520 = true → passed 11445000 11550000 :=
  cell 11445000 105000 3399 520 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real520 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block110 : good 11550000 105000 3414 525 = true → passed 11550000 11655000 :=
  cell 11550000 105000 3414 525 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real525 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block111 : good 11655000 105000 3429 525 = true → passed 11655000 11760000 :=
  cell 11655000 105000 3429 525 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real525 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block112 : good 11760000 105000 3445 525 = true → passed 11760000 11865000 :=
  cell 11760000 105000 3445 525 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real525 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block113 : good 11865000 105000 3460 525 = true → passed 11865000 11970000 :=
  cell 11865000 105000 3460 525 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real525 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block114 : good 11970000 105000 3475 530 = true → passed 11970000 12075000 :=
  cell 11970000 105000 3475 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real530 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block115 : good 12075000 105000 3490 530 = true → passed 12075000 12180000 :=
  cell 12075000 105000 3490 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real530 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block116 : good 12180000 105000 3505 530 = true → passed 12180000 12285000 :=
  cell 12180000 105000 3505 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real530 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block117 : good 12285000 105000 3520 530 = true → passed 12285000 12390000 :=
  cell 12285000 105000 3520 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real530 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block118 : good 12390000 105000 3535 530 = true → passed 12390000 12495000 :=
  cell 12390000 105000 3535 530 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real530 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block119 : good 12495000 105000 3550 535 = true → passed 12495000 12600000 :=
  cell 12495000 105000 3550 535 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real535 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block120 : good 12600000 105000 3564 535 = true → passed 12600000 12705000 :=
  cell 12600000 105000 3564 535 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real535 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block121 : good 12705000 105000 3579 535 = true → passed 12705000 12810000 :=
  cell 12705000 105000 3579 535 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real535 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block122 : good 12810000 105000 3594 535 = true → passed 12810000 12915000 :=
  cell 12810000 105000 3594 535 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real535 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block123 : good 12915000 105000 3608 540 = true → passed 12915000 13020000 :=
  cell 12915000 105000 3608 540 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real540 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block124 : good 13020000 105000 3623 540 = true → passed 13020000 13125000 :=
  cell 13020000 105000 3623 540 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real540 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block125 : good 13125000 105000 3637 540 = true → passed 13125000 13230000 :=
  cell 13125000 105000 3637 540 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real540 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block126 : good 13230000 105000 3652 540 = true → passed 13230000 13335000 :=
  cell 13230000 105000 3652 540 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real540 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block127 : good 13335000 105000 3666 540 = true → passed 13335000 13440000 :=
  cell 13335000 105000 3666 540 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real540 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block128 : good 13440000 105000 3680 545 = true → passed 13440000 13545000 :=
  cell 13440000 105000 3680 545 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real545 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block129 : good 13545000 105000 3695 545 = true → passed 13545000 13650000 :=
  cell 13545000 105000 3695 545 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real545 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block130 : good 13650000 105000 3709 545 = true → passed 13650000 13755000 :=
  cell 13650000 105000 3709 545 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real545 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block131 : good 13755000 105000 3723 545 = true → passed 13755000 13860000 :=
  cell 13755000 105000 3723 545 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real545 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block132 : good 13860000 105000 3737 545 = true → passed 13860000 13965000 :=
  cell 13860000 105000 3737 545 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real545 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block133 : good 13965000 105000 3751 550 = true → passed 13965000 14070000 :=
  cell 13965000 105000 3751 550 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real550 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block134 : good 14070000 105000 3765 550 = true → passed 14070000 14175000 :=
  cell 14070000 105000 3765 550 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real550 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block135 : good 14175000 105000 3779 550 = true → passed 14175000 14280000 :=
  cell 14175000 105000 3779 550 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real550 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block136 : good 14280000 105000 3793 550 = true → passed 14280000 14385000 :=
  cell 14280000 105000 3793 550 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real550 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block137 : good 14385000 105000 3807 550 = true → passed 14385000 14490000 :=
  cell 14385000 105000 3807 550 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real550 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block138 : good 14490000 105000 3820 555 = true → passed 14490000 14595000 :=
  cell 14490000 105000 3820 555 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real555 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block139 : good 14595000 105000 3834 555 = true → passed 14595000 14700000 :=
  cell 14595000 105000 3834 555 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real555 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block140 : good 14700000 105000 3848 555 = true → passed 14700000 14805000 :=
  cell 14700000 105000 3848 555 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real555 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block141 : good 14805000 105000 3861 555 = true → passed 14805000 14910000 :=
  cell 14805000 105000 3861 555 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real555 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block142 : good 14910000 105000 3875 555 = true → passed 14910000 15015000 :=
  cell 14910000 105000 3875 555 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real555 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block143 : good 15015000 105000 3888 560 = true → passed 15015000 15120000 :=
  cell 15015000 105000 3888 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real560 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block144 : good 15120000 105000 3902 560 = true → passed 15120000 15225000 :=
  cell 15120000 105000 3902 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real560 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block145 : good 15225000 105000 3915 560 = true → passed 15225000 15330000 :=
  cell 15225000 105000 3915 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real560 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block146 : good 15330000 105000 3929 560 = true → passed 15330000 15435000 :=
  cell 15330000 105000 3929 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real560 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block147 : good 15435000 105000 3942 560 = true → passed 15435000 15540000 :=
  cell 15435000 105000 3942 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real560 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block148 : good 15540000 105000 3955 565 = true → passed 15540000 15645000 :=
  cell 15540000 105000 3955 565 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real565 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block149 : good 15645000 105000 3969 565 = true → passed 15645000 15750000 :=
  cell 15645000 105000 3969 565 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real565 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block150 : good 15750000 105000 3982 565 = true → passed 15750000 15855000 :=
  cell 15750000 105000 3982 565 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real565 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block151 : good 15855000 105000 3995 565 = true → passed 15855000 15960000 :=
  cell 15855000 105000 3995 565 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real565 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block152 : good 15960000 105000 4008 565 = true → passed 15960000 16065000 :=
  cell 15960000 105000 4008 565 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real565 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block153 : good 16065000 105000 4021 570 = true → passed 16065000 16170000 :=
  cell 16065000 105000 4021 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block154 : good 16170000 105000 4034 570 = true → passed 16170000 16275000 :=
  cell 16170000 105000 4034 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block155 : good 16275000 105000 4047 570 = true → passed 16275000 16380000 :=
  cell 16275000 105000 4047 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block156 : good 16380000 105000 4060 570 = true → passed 16380000 16485000 :=
  cell 16380000 105000 4060 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block157 : good 16485000 105000 4073 570 = true → passed 16485000 16590000 :=
  cell 16485000 105000 4073 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block158 : good 16590000 105000 4086 570 = true → passed 16590000 16695000 :=
  cell 16590000 105000 4086 570 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real570 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block159 : good 16695000 105000 4099 575 = true → passed 16695000 16800000 :=
  cell 16695000 105000 4099 575 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real575 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block160 : good 16800000 105000 4112 575 = true → passed 16800000 16905000 :=
  cell 16800000 105000 4112 575 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real575 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block161 : good 16905000 105000 4124 575 = true → passed 16905000 17010000 :=
  cell 16905000 105000 4124 575 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real575 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block162 : good 17010000 105000 4137 575 = true → passed 17010000 17115000 :=
  cell 17010000 105000 4137 575 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real575 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block163 : good 17115000 105000 4150 575 = true → passed 17115000 17220000 :=
  cell 17115000 105000 4150 575 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real575 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block164 : good 17220000 105000 4162 580 = true → passed 17220000 17325000 :=
  cell 17220000 105000 4162 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block165 : good 17325000 105000 4175 580 = true → passed 17325000 17430000 :=
  cell 17325000 105000 4175 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block166 : good 17430000 105000 4187 580 = true → passed 17430000 17535000 :=
  cell 17430000 105000 4187 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block167 : good 17535000 105000 4200 580 = true → passed 17535000 17640000 :=
  cell 17535000 105000 4200 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block168 : good 17640000 105000 4212 580 = true → passed 17640000 17745000 :=
  cell 17640000 105000 4212 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block169 : good 17745000 105000 4225 580 = true → passed 17745000 17850000 :=
  cell 17745000 105000 4225 580 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real580 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block170 : good 17850000 105000 4237 585 = true → passed 17850000 17955000 :=
  cell 17850000 105000 4237 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block171 : good 17955000 105000 4250 585 = true → passed 17955000 18060000 :=
  cell 17955000 105000 4250 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block172 : good 18060000 105000 4262 585 = true → passed 18060000 18165000 :=
  cell 18060000 105000 4262 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block173 : good 18165000 105000 4274 585 = true → passed 18165000 18270000 :=
  cell 18165000 105000 4274 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block174 : good 18270000 105000 4287 585 = true → passed 18270000 18375000 :=
  cell 18270000 105000 4287 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block175 : good 18375000 105000 4299 585 = true → passed 18375000 18480000 :=
  cell 18375000 105000 4299 585 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real585 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block176 : good 18480000 105000 4311 590 = true → passed 18480000 18585000 :=
  cell 18480000 105000 4311 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block177 : good 18585000 105000 4323 590 = true → passed 18585000 18690000 :=
  cell 18585000 105000 4323 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block178 : good 18690000 105000 4335 590 = true → passed 18690000 18795000 :=
  cell 18690000 105000 4335 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block179 : good 18795000 105000 4347 590 = true → passed 18795000 18900000 :=
  cell 18795000 105000 4347 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block180 : good 18900000 105000 4359 590 = true → passed 18900000 19005000 :=
  cell 18900000 105000 4359 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block181 : good 19005000 105000 4371 590 = true → passed 19005000 19110000 :=
  cell 19005000 105000 4371 590 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real590 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block182 : good 19110000 105000 4383 595 = true → passed 19110000 19215000 :=
  cell 19110000 105000 4383 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block183 : good 19215000 105000 4395 595 = true → passed 19215000 19320000 :=
  cell 19215000 105000 4395 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block184 : good 19320000 105000 4407 595 = true → passed 19320000 19425000 :=
  cell 19320000 105000 4407 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block185 : good 19425000 105000 4419 595 = true → passed 19425000 19530000 :=
  cell 19425000 105000 4419 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block186 : good 19530000 105000 4431 595 = true → passed 19530000 19635000 :=
  cell 19530000 105000 4431 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block187 : good 19635000 105000 4443 595 = true → passed 19635000 19740000 :=
  cell 19635000 105000 4443 595 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real595 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block188 : good 19740000 105000 4455 600 = true → passed 19740000 19845000 :=
  cell 19740000 105000 4455 600 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real600 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem block189 : good 19845000 55000 4461 600 = true → passed 19845000 19900000 :=
  cell 19845000 55000 4461 600 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro n h₁ h₂
      exact lt_of_lt_of_le (real600 n (by omega) h₂) (Nat.cast_le.mpr (by decide)))

private theorem finish (all : passed 0 19900000) : OMA.R_oeis_a337497_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hu _ eq _
  by_cases hk : k < 19900000
  · subst n
    exact all k (Nat.zero_le _) hk hn
  · exact lt_of_lt_of_le (real600 n (by omega) hu) (Nat.cast_le.mpr (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check0 : Checked (good 0 105000 324 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check1 : Checked (good 105000 105000 458 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check2 : Checked (good 210000 105000 561 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check3 : Checked (good 315000 105000 648 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check4 : Checked (good 420000 105000 725 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check5 : Checked (good 525000 105000 794 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check6 : Checked (good 630000 105000 857 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check7 : Checked (good 735000 105000 917 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check8 : Checked (good 840000 105000 972 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check9 : Checked (good 945000 105000 1025 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check10 : Checked (good 1050000 105000 1075 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check11 : Checked (good 1155000 105000 1122 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check12 : Checked (good 1260000 105000 1168 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check13 : Checked (good 1365000 105000 1212 305 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check14 : Checked (good 1470000 105000 1255 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check15 : Checked (good 1575000 105000 1296 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check16 : Checked (good 1680000 105000 1336 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check17 : Checked (good 1785000 105000 1375 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check18 : Checked (good 1890000 105000 1412 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check19 : Checked (good 1995000 105000 1449 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check20 : Checked (good 2100000 105000 1485 340 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check21 : Checked (good 2205000 105000 1520 345 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check22 : Checked (good 2310000 105000 1554 350 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check23 : Checked (good 2415000 105000 1587 350 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check24 : Checked (good 2520000 105000 1620 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check25 : Checked (good 2625000 105000 1652 300 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check26 : Checked (good 2730000 105000 1684 365 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check27 : Checked (good 2835000 105000 1715 365 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check28 : Checked (good 2940000 105000 1745 370 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check29 : Checked (good 3045000 105000 1775 375 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check30 : Checked (good 3150000 105000 1804 375 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check31 : Checked (good 3255000 105000 1833 380 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check32 : Checked (good 3360000 105000 1861 385 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check33 : Checked (good 3465000 105000 1889 385 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check34 : Checked (good 3570000 105000 1917 390 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check35 : Checked (good 3675000 105000 1944 390 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check36 : Checked (good 3780000 105000 1971 395 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check37 : Checked (good 3885000 105000 1997 395 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check38 : Checked (good 3990000 105000 2024 400 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check39 : Checked (good 4095000 105000 2049 405 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check40 : Checked (good 4200000 105000 2075 405 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check41 : Checked (good 4305000 105000 2100 410 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check42 : Checked (good 4410000 105000 2125 410 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check43 : Checked (good 4515000 105000 2149 415 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check44 : Checked (good 4620000 105000 2174 415 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check45 : Checked (good 4725000 105000 2198 415 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check46 : Checked (good 4830000 105000 2221 420 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check47 : Checked (good 4935000 105000 2245 420 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check48 : Checked (good 5040000 105000 2268 425 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check49 : Checked (good 5145000 105000 2291 425 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check50 : Checked (good 5250000 105000 2314 430 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check51 : Checked (good 5355000 105000 2337 430 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check52 : Checked (good 5460000 105000 2359 435 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check53 : Checked (good 5565000 105000 2381 435 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check54 : Checked (good 5670000 105000 2403 435 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check55 : Checked (good 5775000 105000 2425 440 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check56 : Checked (good 5880000 105000 2446 440 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check57 : Checked (good 5985000 105000 2468 445 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check58 : Checked (good 6090000 105000 2489 445 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check59 : Checked (good 6195000 105000 2510 445 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check60 : Checked (good 6300000 105000 2531 450 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check61 : Checked (good 6405000 105000 2551 450 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check62 : Checked (good 6510000 105000 2572 455 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check63 : Checked (good 6615000 105000 2592 455 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check64 : Checked (good 6720000 105000 2612 455 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check65 : Checked (good 6825000 105000 2632 460 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check66 : Checked (good 6930000 105000 2652 460 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check67 : Checked (good 7035000 105000 2672 460 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check68 : Checked (good 7140000 105000 2692 465 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check69 : Checked (good 7245000 105000 2711 465 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check70 : Checked (good 7350000 105000 2730 465 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check71 : Checked (good 7455000 105000 2750 470 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check72 : Checked (good 7560000 105000 2769 470 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check73 : Checked (good 7665000 105000 2787 470 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check74 : Checked (good 7770000 105000 2806 475 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check75 : Checked (good 7875000 105000 2825 475 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check76 : Checked (good 7980000 105000 2843 475 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check77 : Checked (good 8085000 105000 2862 480 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check78 : Checked (good 8190000 105000 2880 480 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check79 : Checked (good 8295000 105000 2898 480 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check80 : Checked (good 8400000 105000 2916 485 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check81 : Checked (good 8505000 105000 2934 485 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check82 : Checked (good 8610000 105000 2952 485 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check83 : Checked (good 8715000 105000 2970 485 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check84 : Checked (good 8820000 105000 2987 490 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check85 : Checked (good 8925000 105000 3005 490 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check86 : Checked (good 9030000 105000 3022 490 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check87 : Checked (good 9135000 105000 3040 495 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check88 : Checked (good 9240000 105000 3057 495 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check89 : Checked (good 9345000 105000 3074 495 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check90 : Checked (good 9450000 105000 3091 495 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check91 : Checked (good 9555000 105000 3108 500 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check92 : Checked (good 9660000 105000 3125 500 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check93 : Checked (good 9765000 105000 3142 500 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check94 : Checked (good 9870000 105000 3158 505 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check95 : Checked (good 9975000 105000 3175 505 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check96 : Checked (good 10080000 105000 3191 505 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check97 : Checked (good 10185000 105000 3208 505 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check98 : Checked (good 10290000 105000 3224 510 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check99 : Checked (good 10395000 105000 3240 510 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check100 : Checked (good 10500000 105000 3257 510 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check101 : Checked (good 10605000 105000 3273 510 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check102 : Checked (good 10710000 105000 3289 515 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check103 : Checked (good 10815000 105000 3305 515 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check104 : Checked (good 10920000 105000 3320 515 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check105 : Checked (good 11025000 105000 3336 515 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check106 : Checked (good 11130000 105000 3352 520 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check107 : Checked (good 11235000 105000 3367 520 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check108 : Checked (good 11340000 105000 3383 520 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check109 : Checked (good 11445000 105000 3399 520 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check110 : Checked (good 11550000 105000 3414 525 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check111 : Checked (good 11655000 105000 3429 525 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check112 : Checked (good 11760000 105000 3445 525 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check113 : Checked (good 11865000 105000 3460 525 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check114 : Checked (good 11970000 105000 3475 530 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check115 : Checked (good 12075000 105000 3490 530 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check116 : Checked (good 12180000 105000 3505 530 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check117 : Checked (good 12285000 105000 3520 530 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check118 : Checked (good 12390000 105000 3535 530 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check119 : Checked (good 12495000 105000 3550 535 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check120 : Checked (good 12600000 105000 3564 535 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check121 : Checked (good 12705000 105000 3579 535 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check122 : Checked (good 12810000 105000 3594 535 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check123 : Checked (good 12915000 105000 3608 540 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check124 : Checked (good 13020000 105000 3623 540 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check125 : Checked (good 13125000 105000 3637 540 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check126 : Checked (good 13230000 105000 3652 540 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check127 : Checked (good 13335000 105000 3666 540 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check128 : Checked (good 13440000 105000 3680 545 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check129 : Checked (good 13545000 105000 3695 545 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check130 : Checked (good 13650000 105000 3709 545 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check131 : Checked (good 13755000 105000 3723 545 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check132 : Checked (good 13860000 105000 3737 545 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check133 : Checked (good 13965000 105000 3751 550 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check134 : Checked (good 14070000 105000 3765 550 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check135 : Checked (good 14175000 105000 3779 550 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check136 : Checked (good 14280000 105000 3793 550 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check137 : Checked (good 14385000 105000 3807 550 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check138 : Checked (good 14490000 105000 3820 555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check139 : Checked (good 14595000 105000 3834 555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check140 : Checked (good 14700000 105000 3848 555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check141 : Checked (good 14805000 105000 3861 555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check142 : Checked (good 14910000 105000 3875 555 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check143 : Checked (good 15015000 105000 3888 560 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check144 : Checked (good 15120000 105000 3902 560 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check145 : Checked (good 15225000 105000 3915 560 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check146 : Checked (good 15330000 105000 3929 560 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check147 : Checked (good 15435000 105000 3942 560 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check148 : Checked (good 15540000 105000 3955 565 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check149 : Checked (good 15645000 105000 3969 565 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check150 : Checked (good 15750000 105000 3982 565 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check151 : Checked (good 15855000 105000 3995 565 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check152 : Checked (good 15960000 105000 4008 565 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check153 : Checked (good 16065000 105000 4021 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check154 : Checked (good 16170000 105000 4034 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check155 : Checked (good 16275000 105000 4047 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check156 : Checked (good 16380000 105000 4060 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check157 : Checked (good 16485000 105000 4073 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check158 : Checked (good 16590000 105000 4086 570 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check159 : Checked (good 16695000 105000 4099 575 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check160 : Checked (good 16800000 105000 4112 575 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check161 : Checked (good 16905000 105000 4124 575 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check162 : Checked (good 17010000 105000 4137 575 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check163 : Checked (good 17115000 105000 4150 575 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check164 : Checked (good 17220000 105000 4162 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check165 : Checked (good 17325000 105000 4175 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check166 : Checked (good 17430000 105000 4187 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check167 : Checked (good 17535000 105000 4200 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check168 : Checked (good 17640000 105000 4212 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check169 : Checked (good 17745000 105000 4225 580 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check170 : Checked (good 17850000 105000 4237 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check171 : Checked (good 17955000 105000 4250 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check172 : Checked (good 18060000 105000 4262 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check173 : Checked (good 18165000 105000 4274 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check174 : Checked (good 18270000 105000 4287 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check175 : Checked (good 18375000 105000 4299 585 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check176 : Checked (good 18480000 105000 4311 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check177 : Checked (good 18585000 105000 4323 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check178 : Checked (good 18690000 105000 4335 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check179 : Checked (good 18795000 105000 4347 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check180 : Checked (good 18900000 105000 4359 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check181 : Checked (good 19005000 105000 4371 590 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check182 : Checked (good 19110000 105000 4383 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check183 : Checked (good 19215000 105000 4395 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check184 : Checked (good 19320000 105000 4407 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check185 : Checked (good 19425000 105000 4419 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check186 : Checked (good 19530000 105000 4431 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check187 : Checked (good 19635000 105000 4443 595 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check188 : Checked (good 19740000 105000 4455 600 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private def check189 : Checked (good 19845000 55000 4461 600 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem solved : OMA.R_oeis_a337497_R1_H2_R1_H2_R1.H1 :=
  finish (combine (combine (combine (combine (combine (combine (combine (block0 check0.proof)
  (block1 check1.proof))
  (combine (block2 check2.proof)
  (combine (block3 check3.proof)
  (block4 check4.proof))))
  (combine (combine (block5 check5.proof)
  (combine (block6 check6.proof)
  (block7 check7.proof)))
  (combine (block8 check8.proof)
  (combine (block9 check9.proof)
  (block10 check10.proof)))))
  (combine (combine (combine (block11 check11.proof)
  (combine (block12 check12.proof)
  (block13 check13.proof)))
  (combine (block14 check14.proof)
  (combine (block15 check15.proof)
  (block16 check16.proof))))
  (combine (combine (block17 check17.proof)
  (combine (block18 check18.proof)
  (block19 check19.proof)))
  (combine (block20 check20.proof)
  (combine (block21 check21.proof)
  (block22 check22.proof))))))
  (combine (combine (combine (combine (block23 check23.proof)
  (combine (block24 check24.proof)
  (block25 check25.proof)))
  (combine (block26 check26.proof)
  (combine (block27 check27.proof)
  (block28 check28.proof))))
  (combine (combine (block29 check29.proof)
  (combine (block30 check30.proof)
  (block31 check31.proof)))
  (combine (block32 check32.proof)
  (combine (block33 check33.proof)
  (block34 check34.proof)))))
  (combine (combine (combine (block35 check35.proof)
  (combine (block36 check36.proof)
  (block37 check37.proof)))
  (combine (block38 check38.proof)
  (combine (block39 check39.proof)
  (block40 check40.proof))))
  (combine (combine (block41 check41.proof)
  (combine (block42 check42.proof)
  (block43 check43.proof)))
  (combine (block44 check44.proof)
  (combine (block45 check45.proof)
  (block46 check46.proof)))))))
  (combine (combine (combine (combine (combine (block47 check47.proof)
  (combine (block48 check48.proof)
  (block49 check49.proof)))
  (combine (block50 check50.proof)
  (combine (block51 check51.proof)
  (block52 check52.proof))))
  (combine (combine (block53 check53.proof)
  (combine (block54 check54.proof)
  (block55 check55.proof)))
  (combine (block56 check56.proof)
  (combine (block57 check57.proof)
  (block58 check58.proof)))))
  (combine (combine (combine (block59 check59.proof)
  (combine (block60 check60.proof)
  (block61 check61.proof)))
  (combine (block62 check62.proof)
  (combine (block63 check63.proof)
  (block64 check64.proof))))
  (combine (combine (block65 check65.proof)
  (combine (block66 check66.proof)
  (block67 check67.proof)))
  (combine (block68 check68.proof)
  (combine (block69 check69.proof)
  (block70 check70.proof))))))
  (combine (combine (combine (combine (block71 check71.proof)
  (combine (block72 check72.proof)
  (block73 check73.proof)))
  (combine (block74 check74.proof)
  (combine (block75 check75.proof)
  (block76 check76.proof))))
  (combine (combine (block77 check77.proof)
  (combine (block78 check78.proof)
  (block79 check79.proof)))
  (combine (block80 check80.proof)
  (combine (block81 check81.proof)
  (block82 check82.proof)))))
  (combine (combine (combine (block83 check83.proof)
  (combine (block84 check84.proof)
  (block85 check85.proof)))
  (combine (block86 check86.proof)
  (combine (block87 check87.proof)
  (block88 check88.proof))))
  (combine (combine (block89 check89.proof)
  (combine (block90 check90.proof)
  (block91 check91.proof)))
  (combine (block92 check92.proof)
  (combine (block93 check93.proof)
  (block94 check94.proof))))))))
  (combine (combine (combine (combine (combine (combine (block95 check95.proof)
  (block96 check96.proof))
  (combine (block97 check97.proof)
  (combine (block98 check98.proof)
  (block99 check99.proof))))
  (combine (combine (block100 check100.proof)
  (combine (block101 check101.proof)
  (block102 check102.proof)))
  (combine (block103 check103.proof)
  (combine (block104 check104.proof)
  (block105 check105.proof)))))
  (combine (combine (combine (block106 check106.proof)
  (combine (block107 check107.proof)
  (block108 check108.proof)))
  (combine (block109 check109.proof)
  (combine (block110 check110.proof)
  (block111 check111.proof))))
  (combine (combine (block112 check112.proof)
  (combine (block113 check113.proof)
  (block114 check114.proof)))
  (combine (block115 check115.proof)
  (combine (block116 check116.proof)
  (block117 check117.proof))))))
  (combine (combine (combine (combine (block118 check118.proof)
  (combine (block119 check119.proof)
  (block120 check120.proof)))
  (combine (block121 check121.proof)
  (combine (block122 check122.proof)
  (block123 check123.proof))))
  (combine (combine (block124 check124.proof)
  (combine (block125 check125.proof)
  (block126 check126.proof)))
  (combine (block127 check127.proof)
  (combine (block128 check128.proof)
  (block129 check129.proof)))))
  (combine (combine (combine (block130 check130.proof)
  (combine (block131 check131.proof)
  (block132 check132.proof)))
  (combine (block133 check133.proof)
  (combine (block134 check134.proof)
  (block135 check135.proof))))
  (combine (combine (block136 check136.proof)
  (combine (block137 check137.proof)
  (block138 check138.proof)))
  (combine (block139 check139.proof)
  (combine (block140 check140.proof)
  (block141 check141.proof)))))))
  (combine (combine (combine (combine (combine (block142 check142.proof)
  (combine (block143 check143.proof)
  (block144 check144.proof)))
  (combine (block145 check145.proof)
  (combine (block146 check146.proof)
  (block147 check147.proof))))
  (combine (combine (block148 check148.proof)
  (combine (block149 check149.proof)
  (block150 check150.proof)))
  (combine (block151 check151.proof)
  (combine (block152 check152.proof)
  (block153 check153.proof)))))
  (combine (combine (combine (block154 check154.proof)
  (combine (block155 check155.proof)
  (block156 check156.proof)))
  (combine (block157 check157.proof)
  (combine (block158 check158.proof)
  (block159 check159.proof))))
  (combine (combine (block160 check160.proof)
  (combine (block161 check161.proof)
  (block162 check162.proof)))
  (combine (block163 check163.proof)
  (combine (block164 check164.proof)
  (block165 check165.proof))))))
  (combine (combine (combine (combine (block166 check166.proof)
  (combine (block167 check167.proof)
  (block168 check168.proof)))
  (combine (block169 check169.proof)
  (combine (block170 check170.proof)
  (block171 check171.proof))))
  (combine (combine (block172 check172.proof)
  (combine (block173 check173.proof)
  (block174 check174.proof)))
  (combine (block175 check175.proof)
  (combine (block176 check176.proof)
  (block177 check177.proof)))))
  (combine (combine (combine (block178 check178.proof)
  (combine (block179 check179.proof)
  (block180 check180.proof)))
  (combine (block181 check181.proof)
  (combine (block182 check182.proof)
  (block183 check183.proof))))
  (combine (combine (block184 check184.proof)
  (combine (block185 check185.proof)
  (block186 check186.proof)))
  (combine (block187 check187.proof)
  (combine (block188 check188.proof)
  (block189 check189.proof)))))))))

end Count600

theorem OMA.solution : OMA.R_oeis_a337497_R1_H2_R1_H2_R1.H1 := Count600.solved
