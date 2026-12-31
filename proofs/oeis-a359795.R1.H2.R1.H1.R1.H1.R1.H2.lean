import OMAReductions.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Uses note #2972119
-- Credit: @qtyan0721 (reciprocal comparison and the envelope in the ancestor reduction)
-- Credit: @jknollm (insertion rule in the ancestor reduction)
-- Source: https://lefttosolve.com/p/oeis-a359795.R1.H2.R1.H1.R1.H1

/-!
Use minimum insertion twice, with different factorial parameters. In the
normalized sum the term that skips this minimum has coefficient 1/(mq).
An induction using the existing coarse envelope just on that term controls
the entire remainder. This avoids summing the series of symmetric functions.
-/
namespace DyadicGap
open Finset
def W (b : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

lemma emp (b : ℕ) : W b ∅ = 1 := OMA.SubsetsOddCollision.weighted_empty b

lemma ins (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
    W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S :=
  OMA.SubsetsOddCollision.weighted_insert b i S hi

def L (b : ℕ) (S : Finset ℕ) := b.ascFactorial S.card * 2^(∑ i ∈ S, (i+1))
def F (b : ℕ) (S : Finset ℕ) : ℚ := (W b S : ℚ) / L b S
def mass (S : Finset ℕ) : ℚ := ∑ i ∈ S, 1 / (2:ℚ)^(i+1)

lemma lp {b : ℕ} (hb : 0 < b) (S : Finset ℕ) : 0 < (L b S : ℚ) := by
  have h : 0 < b.ascFactorial S.card := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact Nat.ascFactorial_pos _ _
  unfold L
  positivity

lemma coarse (S : Finset ℕ) (b a d : ℕ) (hb : 1 ≤ b) (ha : ∀ i ∈ S, a ≤ i)
    (hd : d + 1 ≤ b + S.card - 1) :
    0 ≤ F b S - 1 ∧ 2^a * (d:ℚ) * (F b S - 1) ≤ 1 := by
  obtain ⟨h,h',_⟩ := OMA.R_oeis_a359795_R1_H2_R1_H1_R1.envelope W emp ins S b a hb ha
  have w : (L b S : ℚ) ≤ W b S := by exact_mod_cast (show L b S ≤ W b S from h)
  have u : 2^a * (d:ℚ) * W b S < (2^a * (d:ℚ) + 1) * L b S := by
    exact_mod_cast (show 2^a*d*W b S < (2^a*d+1)*L b S from h' d (.inr hd))
  have l := lp hb S
  unfold F
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ l).mpr (by simpa))
  · rw [mul_sub, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ l]
    linarith

lemma expand (S : Finset ℕ) (b i : ℕ) (hb : 1 ≤ b) (hi : i ∉ S) :
    ((b:ℚ)+S.card) * (F b (insert i S) - 1) =
      ((b:ℚ)+S.card) * (F (b+1) S - 1) + F b S / 2^(i+1) := by
  have l : L b (insert i S) = 2^(i+1)*(b+S.card)*L b S := by
    rw [L, sum_insert hi, card_insert_of_notMem hi, Nat.ascFactorial_succ, pow_add, L]
    ring
  have rel : b * L (b+1) S = (b+S.card)*L b S := by
    unfold L
    rw [← mul_assoc, Nat.succ_ascFactorial, mul_assoc]
  have rel' : (b:ℚ) * L (b+1) S = (b+S.card:ℚ)*L b S := by exact_mod_cast rel
  have y := lp (b:=b+1) (by omega) S
  have x := lp hb S
  unfold F
  rw [l, ins b i S hi]
  push_cast
  field_simp
  linear_combination (2:ℚ)^(i+1) * (W (b+1) S : ℚ) * rel'

def err (b : ℕ) (S : Finset ℕ) : ℚ :=
  ((b:ℚ) + S.card - 1) * (F b S - 1) - mass S

lemma estimate (S : Finset ℕ) (b a d : ℕ) (hb : 1 ≤ b)
    (ha : ∀ i ∈ S, a ≤ i) (hd : d+2 ≤ b+S.card-1) :
    0 ≤ err b S ∧ 2^a * (d:ℚ) * err b S ≤ 1 := by
  induction S using Finset.strongInductionOn generalizing b a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      simp [err, F, emp, L, mass]
    let i := S.min' h
    let T := S.erase i
    have hi : i ∈ S := S.min'_mem h
    have hit : i ∉ T := notMem_erase _ _
    have et : insert i T = S := insert_erase hi
    have hc : S.card = T.card+1 := et ▸ card_insert_of_notMem hit
    have ht : ∀ j ∈ T, i+1 ≤ j := fun j hj => min'_lt_of_mem_erase_min' S h hj
    obtain ⟨f,g⟩ := coarse T b (i+1) d hb ht (by omega)
    obtain ⟨u,v⟩ := ih T (erase_ssubset hi) (b+1) (i+1) (by omega) ht (by omega)
    have e : err b S = err (b+1) T + (F b T - 1) / 2^(i+1) := by
      have he := expand T b i hb hit
      rw [et] at he
      have me : mass S = 1 / 2^(i+1) + mass T := by
        rw [← et, mass, sum_insert hit, mass]
      unfold err
      rw [me,hc]
      push_cast
      linear_combination he
    have low : 0 ≤ err b S := e.symm ▸ add_nonneg u (div_nonneg f (by positivity))
    refine ⟨low, ?_⟩
    have hq : (2:ℚ)^a ≤ 2^i := pow_le_pow_right₀ (by norm_num) (ha i hi)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d)) low) ?_
    rw [e, mul_add]
    have he := div_le_self f (show (1:ℚ) ≤ 2^(i+1) by exact one_le_pow₀ (by norm_num))
    have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℚ)^i*d by positivity)
    rw [pow_succ] at g v
    linarith only [g, v, hw]

lemma ratio {k r : ℕ} {S T : Finset ℕ} (hs : S.card = k) (ht : T.card = k)
    (gap : (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r)
    (eq : W 1 S = W 3 T) :
    (2:ℚ)^(2*r+1) * F 1 S = ((k:ℚ)+1)*(k+2)*F 3 T := by
  have rel : 2*(3:ℕ).ascFactorial k = (k+1)*(k+2)*k.factorial := by
    have t := Nat.factorial_mul_ascFactorial 2 k
    rw [Nat.add_comm 2 k, Nat.factorial_succ (k+1), Nat.factorial_succ k] at t
    change 2*(3:ℕ).ascFactorial k = (k+1+1)*((k+1)*k.factorial) at t
    rw [t]
    ring
  have e : 2^(2*r+1)*L 3 T = (k+1)*(k+2)*L 1 S := by
    rw [L,L,hs,ht,gap,Nat.one_ascFactorial,pow_add,pow_one,pow_add]
    linear_combination (2:ℕ)^(2*r) * 2^(∑ i ∈ T, (i+1)) * rel
  have e' : (2:ℚ)^(2*r+1)*L 3 T = ((k:ℚ)+1)*(k+2)*L 1 S := by exact_mod_cast e
  unfold F
  rw [eq, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (lp (b:=1) (by decide) S).ne'
    (lp (b:=3) (by decide) T).ne']
  linear_combination (W 3 T:ℚ) * e'

lemma stretch {k a : ℕ} (hk : 32 ≤ k) {u : ℚ} (hu : 0 ≤ u)
    (h : 2^a * ((k-2 : ℕ):ℚ) * u ≤ 1) :
    3 * ((k:ℚ)+1) * 2^(a+1) * u ≤ 7 := by
  have he : ((k-2 : ℕ):ℚ) = (k:ℚ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [he] at h
  have hk' : (32:ℚ) ≤ k := by exact_mod_cast hk
  have hw := mul_le_mul_of_nonneg_right (show 6*((k:ℚ)+1) ≤ 7*(k-2) by linarith)
    (show 0 ≤ 2^a*u by positivity)
  rw [pow_succ]
  linarith only [hw,h]

set_option maxHeartbeats 800000 in
theorem compare {S T : Finset ℕ} {a k r : ℕ} (hs : S.card = k) (ht : T.card = k)
    (hk : 32 ≤ k) (ls : ∀ i ∈ S, a ≤ i) (lt : ∀ i ∈ T, a ≤ i)
    (gap : (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r)
    (lo : (k+1)^2 < 2^(2*r+1)) (hi : 2^(2*r+1) ≤ (k+1)*(k+2))
    (eq : W 1 S = W 3 T) :
    |2^(a+1) * (((k:ℚ)+1)*(k+2) - 2^(2*r+1)) -
      ((k:ℚ)+1)*2^(a+1)*(mass S - mass T)| ≤ 7 := by
  obtain ⟨ha,hb⟩ := coarse S 1 a (k-2) (by decide) ls (by omega)
  obtain ⟨sa,sb⟩ := estimate S 1 a (k-2) (by decide) ls (by omega)
  obtain ⟨ta,tb⟩ := estimate T 3 a (k-2) (by decide) lt (by omega)
  have h := ratio hs ht gap eq
  have su := stretch hk sa sb
  have tu := stretch hk ta tb
  have fu := stretch hk ha hb
  have sl := mul_nonneg (show 0 ≤ ((k:ℚ)+1)*2^(a+1) by positivity) sa
  have tl := mul_nonneg (show 0 ≤ ((k:ℚ)+1)*2^(a+1) by positivity) ta
  have lo' : ((k:ℚ)+1)^2 < 2^(2*r+1) := by exact_mod_cast lo
  have hi' : (2:ℚ)^(2*r+1) ≤ (k+1)*(k+2) := by exact_mod_cast hi
  have cl := mul_le_mul_of_nonneg_right lo'.le (show 0 ≤ 2^(a+1)*(F 1 S - 1) by positivity)
  have cu := mul_le_mul_of_nonneg_right hi' (show 0 ≤ 2^(a+1)*(F 1 S - 1) by positivity)
  have hh := congrArg (fun t : ℚ => 2^(a+1)*t) h
  unfold err at su tu sl tl
  rw [hs] at su sl
  rw [ht] at tu tl
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at su tu sl tl
  apply abs_le.mpr
  constructor
  · linarith only [hh,cl,tu,sl,ha,show 0 ≤ 2^(a+1)*(F 1 S - 1)*((k:ℚ)+1) by positivity]
  · linarith only [hh,cu,su,tl,fu]

lemma mass_bounds (S : Finset ℕ) (a : ℕ) (ha : ∀ i ∈ S, a ≤ i) :
    0 ≤ mass S ∧ mass S ≤ 1/2^a := by
  refine ⟨by unfold mass; positivity, ?_⟩
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [mass,h]
    let i := S.min' h
    have hi : i ∈ S := S.min'_mem h
    have ht := ih (S.erase i) (erase_ssubset hi) (i+1)
      (fun j hj => min'_lt_of_mem_erase_min' S h hj)
    have eq : mass S = 1/2^(i+1) + mass (S.erase i) := (add_sum_erase S _ hi).symm
    rw [eq]
    refine (add_le_add_right ht _).trans ?_
    rw [pow_succ, show (1:ℚ)/(2^i*2)+1/(2^i*2) = 1/2^i by ring]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (ha i hi))

lemma gapmod (b j : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, j ≤ i) :
    ∃ v : ℕ, W b S = 1 + 2^(j+1)*v := by
  have hm : W b S ≡ 1 [MOD 2^(j+1)] := OMA.SubsetsOddCollision.weighted_mod_one b j S h
  refine ⟨W b S / 2^(j+1), ?_⟩
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt (show 1 < 2^(j+1) by rw [pow_succ]; have := Nat.two_pow_pos j; omega)] at hm
  simpa only [hm] using (Nat.mod_add_div (W b S) (2^(j+1))).symm

def bit (S : Finset ℕ) (a : ℕ) : ℕ := if a+1 ∈ S then 1 else 0

lemma twobits (S : Finset ℕ) (b a : ℕ) (h : a ∈ S) (hs : ∀ j ∈ S, a ≤ j) :
    ∃ v : ℕ, W b S = 1 + 2^(a+1)*(b + 2*b*bit S a + 4*v) := by
  let U := S.erase a
  have hu : a ∉ U := notMem_erase _ _
  have ht : ∀ j ∈ U, a+1 ≤ j := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have := hs j hj
    omega
  obtain ⟨v,hv⟩ := gapmod (b+1) (a+1) U ht
  have hw : W b S = W b U + b*2^(a+1)*W (b+1) U := by
    simpa only [U,insert_erase h] using ins b a U hu
  rw [hw,hv]
  by_cases hd : a+1 ∈ S
  · let V := U.erase (a+1)
    have hV : ∀ j ∈ V, a+2 ≤ j := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have := ht j hj
      omega
    have hd' : a+1 ∈ U := mem_erase.mpr ⟨by omega,hd⟩
    have e : W b U = W b V + b*2^(a+1+1)*W (b+1) V := by
      simpa only [V,insert_erase hd'] using ins b (a+1) V (notMem_erase _ _)
    obtain ⟨t,hg⟩ := gapmod b (a+2) V hV
    obtain ⟨u,hf⟩ := gapmod (b+1) (a+2) V hV
    refine ⟨t + b*2^(a+2)*u + b*2^a*v, ?_⟩
    rw [e, hg, hf, bit, if_pos hd]
    ring
  · have hU : ∀ j ∈ U, a+2 ≤ j := by
      intro j hj
      have := ht j hj
      have n : j ≠ a+1 := fun e => hd (e ▸ mem_of_mem_erase hj)
      omega
    obtain ⟨t,hg⟩ := gapmod b (a+2) U hU
    refine ⟨t + b*2^a*v, ?_⟩
    rw [hg, bit, if_neg hd]
    ring

lemma first {S T : Finset ℕ} {a : ℕ} (hs : a ∈ S) (ht : a ∈ T)
    (ls : ∀ j ∈ S, a ≤ j) (lt : ∀ j ∈ T, a ≤ j) (eq : W 1 S = W 3 T) :
    (a+1 ∈ S ∧ a+1 ∉ T) ∨ (a+1 ∈ T ∧ a+1 ∉ S) := by
  obtain ⟨u,hu⟩ := twobits S 1 a hs ls
  obtain ⟨v,hv⟩ := twobits T 3 a ht lt
  rw [hu,hv] at eq
  have he := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a+1)) (Nat.add_left_cancel eq)
  unfold bit at he
  split_ifs at he <;> first | omega | tauto

lemma tail_bound (S T : Finset ℕ) (a h : ℕ) (ls : ∀ j ∈ S, a ≤ j)
    (lt : ∀ j ∈ T, a ≤ j) (hs : a ∈ S) (ht : a ∈ T)
    (bs : a+1 ∈ S) (bt : a+1 ∉ T) (hh : 2 ≤ h)
    (agree : ∀ j, 2 ≤ j → j < h → (a+j ∈ S ↔ a+j ∈ T)) :
    |mass S - mass T - 1/2^(a+2)| ≤ 1/2^(a+h) := by
  let A := S.filter (· < a+h)
  let B := T.filter (· < a+h)
  have hb : a+1 ∉ B := fun w => bt (mem_filter.mp w).1
  have hab : A = insert (a+1) B := by
    ext i
    simp only [A,B,mem_insert,mem_filter]
    rcases lt_trichotomy i a with il|rfl|ig
    · have s : i ∉ S := fun mem => (ls i mem).not_gt il
      have t : i ∉ T := fun mem => (lt i mem).not_gt il
      simp [s,t,show i ≠ a+1 by omega]
    · simp [hs,ht]
    by_cases e : i = a+1
    · subst i
      simp [bs, show a+1 < a+h by omega]
    by_cases hlt : i < a+h
    · have p := agree (i-a) (by omega) (by omega)
      rw [Nat.add_sub_of_le (by omega : a ≤ i)] at p
      simp [e,p]
    · simp [e,hlt]
  have hm : mass A = 1 / 2^(a+2) + mass B := by rw [hab,mass,sum_insert hb,mass]
  have splitMass (U : Finset ℕ) :
      0 ≤ mass U - mass (U.filter (· < a+h)) ∧
      mass U - mass (U.filter (· < a+h)) ≤ 1 / 2^(a+h) := by
    have hr := mass_bounds (U.filter (¬ · < a+h)) (a+h)
      (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
    have he : mass (U.filter (· < a+h)) + mass (U.filter (¬ · < a+h)) = mass U :=
      sum_filter_add_sum_filter_not U _ _
    constructor <;> linarith
  have x := splitMass S
  have y := splitMass T
  dsimp [A,B] at hm
  apply abs_le.mpr
  constructor <;> linarith

lemma scale {a h : ℕ} {R X : ℚ} (hx : 0 ≤ X)
    (e : |R - 1/2^(a+2)| ≤ 1/2^(a+h)) :
    |2*(X*2^(a+1)*R) - X| ≤ 4*X/2^h := by
  have ht := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(X*2^(a+1)) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*(X*2^(a+1)) by positivity)] at ht
  rw [← abs_mul] at ht
  have e1 : 2*(X*2^(a+1))*(R-1/2^(a+2)) = 2*(X*2^(a+1)*R)-X := by
    rw [pow_add, pow_succ]
    field_simp
    ring
  have e2 : 2*(X*2^(a+1))*(1/2^(a+h)) = 4*X/2^h := by
    rw [pow_add, pow_succ]
    field_simp
    ring
  rwa [e1, abs_of_nonneg (by positivity : 0 ≤ 2*(X*2^(a+1))), e2] at ht

lemma binary {a h : ℕ} {S T : Finset ℕ} (ls : ∀ j ∈ S, a ≤ j)
    (lt : ∀ j ∈ T, a ≤ j) (hs : a ∈ S) (ht : a ∈ T) (hh : 2 ≤ h)
    (agree : ∀ j, 2 ≤ j → j < h → (a+j ∈ S ↔ a+j ∈ T))
    (eq : W 1 S = W 3 T) {X : ℚ} (hx : 0 ≤ X) :
    abs (abs (2*(X*2^(a+1)*(mass S - mass T))) - X) ≤ 4*X/2^h := by
  have conv (R : ℚ) (e : |R - 1/2^(a+2)| ≤ 1/2^(a+h)) :
      abs (abs (2*(X*2^(a+1)*R)) - X) ≤ 4*X/2^h := by
    simpa only [abs_of_nonneg hx] using
      (abs_abs_sub_abs_le _ X).trans (scale hx e)
  rcases first hs ht ls lt eq with ⟨bs,bt⟩|⟨bt,bs⟩
  · exact conv _ (tail_bound S T a h ls lt hs ht bs bt hh agree)
  · have t := conv _ (tail_bound T S a h lt ls ht hs bt bs hh
      (fun j l r => (agree j l r).symm))
    rw [← neg_sub (mass T) (mass S), mul_neg, mul_neg, abs_neg]
    exact t

set_option maxHeartbeats 800000 in
theorem window {a k r h : ℕ} {S T : Finset ℕ} (hs : S.card = k) (ht : T.card = k)
    (hk : 32 ≤ k) (ls : ∀ i ∈ S, a ≤ i) (lt : ∀ i ∈ T, a ≤ i)
    (as' : a ∈ S) (at' : a ∈ T)
    (gap : (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r)
    (lo : (k+1)^2 < 2^(2*r+1)) (hi : 2^(2*r+1) ≤ (k+1)*(k+2))
    (eq : W 1 S = W 3 T) (hh : 2 ≤ h)
    (agree : ∀ j, 2 ≤ j → j < h → (a+j ∈ S ↔ a+j ∈ T)) :
    let x : ℤ := ↑(k+1)
    let m : ℤ := 2^(a+2)
    let z := x + m*(2^(2*r+1)-x*(x+1))
    (z.natAbs:ℚ) ≤ 14 + 4*((k:ℚ)+1)/2^h := by
  have he := compare hs ht hk ls lt gap lo hi eq
  let X : ℚ := k+1
  let u : ℚ := 2^(a+1)*(X*(X+1)-2^(2*r+1))
  let v : ℚ := X*2^(a+1)*(mass S-mass T)
  have eqX : X+1 = (k:ℚ)+2 := by unfold X; ring
  have hu : 0 ≤ u := by
    have hit : (2:ℚ)^(2*r+1) ≤ (k+1)*(k+2) := by exact_mod_cast hi
    unfold u
    rw [eqX]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hit)
  have hd : |u-v| ≤ 7 := by unfold u; rw [eqX]; exact he
  have hg : abs (abs (2*v) - X) ≤ 4*X/2^h :=
    binary ls lt as' at' hh agree eq (by unfold X; positivity)
  have hf : abs (2*u - abs (2*v)) ≤ 14 := by
    have h := abs_abs_sub_abs_le (2*u) (2*v)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*u), ← mul_sub, abs_mul (2:ℚ) (u-v), abs_of_pos (by norm_num : (0:ℚ)<2)] at h
    linarith
  have hw : |X - 2*u| ≤ 14 + 4*X/2^h := by
    rw [abs_sub_comm]
    exact (abs_sub_le (2*u) (abs (2*v)) X).trans (add_le_add hf hg)
  dsimp only
  rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  unfold u X at hw
  ring_nf at hw ⊢
  exact hw

lemma convertWindow {k r z : ℕ} (hr : 200 ≤ r) (lo : (k+1)^2 < 2^(2*r+1))
    (hw : (z:ℚ) ≤ 14 + 4*((k:ℚ)+1)/2^(r+6-13*r/111)) :
    (4*(z+2))^111 ≤ 2^(13*r) := by
  let d := 13*r/111
  let h := r+6-d
  have he : d+h = r+6 := by unfold h d; omega
  have hx : k+1 ≤ 2*2^r := by
    have hl : (k+1)^2 < (2*2^r)^2 := by
      refine lo.trans_le ?_
      rw [pow_succ, mul_comm 2 r, pow_mul, mul_pow]
      nlinarith
    exact le_of_not_gt fun h => (not_le.mpr hl) (Nat.pow_le_pow_left h.le 2)
  have hx' : (k:ℚ)+1 ≤ 2*2^r := by exact_mod_cast hx
  have hpow : (2:ℚ)^d*2^h = 2^r*64 := by rw [← pow_add, he, pow_add]; norm_num
  have hu : 4*((k:ℚ)+1)/2^h ≤ 2^d/8 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)<2^h)).mpr
    linarith only [hpow,hx']
  have hl : (128:ℚ) ≤ 2^d := by
    exact le_trans (by norm_num : (128:ℚ) ≤ 2^7) (pow_le_pow_right₀ (by norm_num) (by unfold d; omega))
  have he' : 4*((z:ℚ)+2) ≤ 2^d := by
    change (z:ℚ) ≤ 14 + 4*((k:ℚ)+1)/2^h at hw
    linarith
  have he'' : 4*(z+2) ≤ 2^d := by exact_mod_cast he'
  refine (Nat.pow_le_pow_left he'' 111).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold d; omega)

end DyadicGap

theorem OMA.solution : OMA.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k a r S T hk _ _ hs ht has hat ls lt gap lo up _ _ hi hr agree eq
  have hk' : 32 ≤ k := by
    have h1 : 2^12 ≤ (2:ℕ)^(2*r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_contra! no
    have h2 := Nat.pow_le_pow_left (show k+2 ≤ 34 by omega) 2
    omega
  exact DyadicGap.convertWindow hr lo
    (DyadicGap.window hs ht hk' ls lt has hat gap lo hi eq
      (h:=r+6-13*r/111) (by omega) (fun j hj h => agree j hj (by omega)))
