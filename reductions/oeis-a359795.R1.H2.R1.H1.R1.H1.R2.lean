import OMAReductions.R_oeis_a359795_R1_H2_R1_H1_R1

-- Reduction oeis-a359795.R1.H2.R1.H1.R1.H1.R2
-- Credit: @PythonProgrammer77
-- Uses note #2972119
-- Credit: @qtyan0721 (reciprocal comparison, ancestor envelope)
-- Credit: @jknollm (insertion and projection lemmas in the ancestor reduction)
-- Source: https://lefttosolve.com/p/oeis-a359795.R1.H2.R1.H1.R1.H1

/-!
A three-bit constraint on the lower square window.

Write N=k+1, D=2^(2r+1), q=2^(a+1). In a collision the supports have
opposite bits at a+1 and equal bits at a+2, by reducing modulo 8q.
Thus q times the difference of inverse masses has absolute value in
[1/4,3/4]. Its sign is forced by the lower square window. This yields
a fixed direction of disagreement and the uniform interval
N-28 ≤ 4q(N(N+1)-D) ≤ 3N+28, independently of later disagreements.

The two-term estimate is shared with my proof of the sibling R1.H2
for this step. It is included here because a reduction cannot import a
sibling proof. The previous late-disagreement condition is not used.
-/

namespace OMA.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R2
open Finset

set_option maxHeartbeats 4000000 in
theorem bracket {S T : Finset ℕ} {a k r : ℕ} (hs : S.card = k) (ht : T.card = k)
    (hk : 32 ≤ k) (ls : ∀ i ∈ S, a ≤ i) (lt : ∀ i ∈ T, a ≤ i)
    (gap : (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r)
    (lo : (k+1)^2 < 2^(2*r+1)) (hi : 2^(2*r+1) ≤ (k+1)*(k+2))
    (eq : (∑ I ∈ S.powerset, (1:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
      ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) :
    |2^(a+1) * (((k:ℚ)+1)*(k+2) - 2^(2*r+1)) -
      ((k:ℚ)+1)*2^(a+1)*((∑ i ∈ S, 1/(2:ℚ)^(i+1)) - ∑ i ∈ T, 1/(2:ℚ)^(i+1))| ≤ 7 := by
  let W (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

  have emp (b : ℕ) : W b ∅ = 1 := OMA.SubsetsOddCollision.weighted_empty b

  have ins (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
      W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S :=
    OMA.SubsetsOddCollision.weighted_insert b i S hi

  let L (b : ℕ) (S : Finset ℕ) := b.ascFactorial S.card * 2^(∑ i ∈ S, (i+1))
  let F (b : ℕ) (S : Finset ℕ) : ℚ := (W b S : ℚ) / L b S
  let mass (S : Finset ℕ) : ℚ := ∑ i ∈ S, 1 / (2:ℚ)^(i+1)

  have lp {b : ℕ} (hb : 0 < b) (S : Finset ℕ) : 0 < (L b S : ℚ) := by
    have h : 0 < b.ascFactorial S.card := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      exact Nat.ascFactorial_pos _ _
    unfold L
    positivity

  have coarse (S : Finset ℕ) (b a d : ℕ) (hb : 1 ≤ b) (ha : ∀ i ∈ S, a ≤ i)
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

  have expand (S : Finset ℕ) (b i : ℕ) (hb : 1 ≤ b) (hi : i ∉ S) :
      ((b:ℚ)+S.card) * (F b (insert i S) - 1) =
        ((b:ℚ)+S.card) * (F (b+1) S - 1) + F b S / 2^(i+1) := by
    have l : L b (insert i S) = 2^(i+1)*(b+S.card)*L b S := by
      unfold L
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.ascFactorial_succ, pow_add]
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

  let err (b : ℕ) (S : Finset ℕ) : ℚ :=
    ((b:ℚ) + S.card - 1) * (F b S - 1) - mass S

  have estimate (S : Finset ℕ) (b a d : ℕ) (hb : 1 ≤ b)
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
          unfold mass
          rw [← et, sum_insert hit]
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

  have ratio {k r : ℕ} {S T : Finset ℕ} (hs : S.card = k) (ht : T.card = k)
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
      unfold L
      rw [hs,ht,gap,Nat.one_ascFactorial,pow_add,pow_one,pow_add]
      linear_combination (2:ℕ)^(2*r) * 2^(∑ i ∈ T, (i+1)) * rel
    have e' : (2:ℚ)^(2*r+1)*L 3 T = ((k:ℚ)+1)*(k+2)*L 1 S := by exact_mod_cast e
    unfold F
    rw [eq, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (lp (b:=1) (by decide) S).ne'
      (lp (b:=3) (by decide) T).ne']
    linear_combination (W 3 T:ℚ) * e'

  have stretch {k a : ℕ} (hk : 32 ≤ k) {u : ℚ} (hu : 0 ≤ u)
      (h : 2^a * ((k-2 : ℕ):ℚ) * u ≤ 1) :
      3 * ((k:ℚ)+1) * 2^(a+1) * u ≤ 7 := by
    have he : ((k-2 : ℕ):ℚ) = (k:ℚ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [he] at h
    have hk' : (32:ℚ) ≤ k := by exact_mod_cast hk
    have hw := mul_le_mul_of_nonneg_right (show 6*((k:ℚ)+1) ≤ 7*(k-2) by linarith)
      (show 0 ≤ 2^a*u by positivity)
    rw [pow_succ]
    linarith only [hw,h]

  have compare {S T : Finset ℕ} {a k r : ℕ} (hs : S.card = k) (ht : T.card = k)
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

  exact compare hs ht hk ls lt gap lo hi eq

theorem tail {S T : Finset ℕ} {a : ℕ} (ls : ∀ j ∈ S, a ≤ j)
    (lt : ∀ j ∈ T, a ≤ j) (hs : a ∈ S) (ht : a ∈ T)
    (bs : a+1 ∈ S) (bt : a+1 ∉ T) (e : a+2 ∈ S ↔ a+2 ∈ T) :
    |(∑ i ∈ S, 1/(2:ℚ)^(i+1)) - (∑ i ∈ T, 1/(2:ℚ)^(i+1)) - 1/2^(a+2)| ≤ 1/2^(a+3) := by
  let mass (S : Finset ℕ) : ℚ := ∑ i ∈ S, 1 / (2:ℚ)^(i+1)

  have mass_bounds (S : Finset ℕ) (a : ℕ) (ha : ∀ i ∈ S, a ≤ i) :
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

  have tail_bound (S T : Finset ℕ) (a h : ℕ) (ls : ∀ j ∈ S, a ≤ j)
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
    have hm : mass A = 1 / 2^(a+2) + mass B := by unfold mass; rw [hab, sum_insert hb]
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

  exact tail_bound S T a 3 ls lt hs ht bs bt (by decide) (by intro j hj he; obtain rfl : j = 2 := (by omega); exact e)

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

lemma digits (S : Finset ℕ) (b a : ℕ) (ha : a ∈ S) (hs : ∀ j ∈ S, a ≤ j)
    (odd : b = 1 ∨ b = 3) :
    ∃ v : ℕ, (∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
      1 + 2^(a+1)*(b + 2*b*(if a+1 ∈ S then 1 else 0) +
        4*b*(if a+2 ∈ S then 1 else 0) + 8*v) := by
  let W (c : ℕ) (U : Finset ℕ) := ∑ I ∈ U.powerset, c.ascFactorial I.card * ∏ j ∈ I, 2^(j+1)
  have gm (c j : ℕ) (U : Finset ℕ) (h : ∀ i ∈ U, j ≤ i) :
      ∃ v : ℕ, W c U = 1 + 2^(j+1)*v := by
    have hm : W c U ≡ 1 [MOD 2^(j+1)] := OMA.SubsetsOddCollision.weighted_mod_one c j U h
    refine ⟨W c U / 2^(j+1), ?_⟩
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (show 1 < 2^(j+1) by rw [pow_succ]; have := Nat.two_pow_pos j; omega)] at hm
    simpa only [hm] using (Nat.mod_add_div (W c U) (2^(j+1))).symm
  have splitW (c i : ℕ) (U : Finset ℕ) :
      W c U = W c (U.erase i) + (if i ∈ U then 1 else 0)*c*2^(i+1)*W (c+1) (U.erase i) := by
    by_cases e : i ∈ U
    · rw [if_pos e,one_mul]
      have h : W c (insert i (U.erase i)) = W c (U.erase i) +
          c*2^(i+1)*W (c+1) (U.erase i) :=
        OMA.SubsetsOddCollision.weighted_insert c i (U.erase i) (notMem_erase _ _)
      rwa [insert_erase e] at h
    · simp [e,erase_eq_of_notMem]
  let U := S.erase a
  let V := U.erase (a+1)
  let Y := V.erase (a+2)
  have hv : ∀ j ∈ V, a+2 ≤ j := by
    intro j hj
    simp only [V,U,mem_erase] at hj
    have := hs j hj.2.2
    omega
  have hy : ∀ j ∈ Y, a+3 ≤ j := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have := hv j hj
    omega
  obtain ⟨u,hu⟩ := gm b (a+3) Y hy
  obtain ⟨v,hv'⟩ := gm (b+1) (a+3) Y hy
  obtain ⟨t,ht⟩ := gm (b+1) (a+2) V hv
  obtain ⟨s,hz⟩ := gm (b+2) (a+2) V hv
  have e1 : (if a+1 ∈ U then 1 else 0 : ℕ) = (if a+1 ∈ S then 1 else 0) := by simp [U]
  have e2 : (if a+2 ∈ V then 1 else 0 : ℕ) = (if a+2 ∈ S then 1 else 0) := by simp [V,U]
  have he := splitW b a S
  rw [if_pos ha, one_mul] at he
  change W b S = W b U + b*2^(a+1)*W (b+1) U at he
  rw [splitW b (a+1) U,splitW (b+1) (a+1) U,e1] at he
  rw [show U.erase (a+1) = V from rfl] at he
  rw [splitW b (a+2) V,e2] at he
  rw [show V.erase (a+2) = Y from rfl] at he
  rw [hu,hv',ht,hz] at he
  let x : ℕ := if a+1 ∈ S then 1 else 0
  let y : ℕ := if a+2 ∈ S then 1 else 0
  obtain ⟨c,hc⟩ : ∃ c : ℕ, b+1=2*c := by
    rcases odd with rfl|rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  refine ⟨u + y*b*2^(a+3)*v + x*b*2^(a+1)*t +
    b*2^a*t + b*x*c*2^a*(1+2^(a+2+1)*s), ?_⟩
  change W b S = _
  rw [he]
  dsimp only [x,y]
  rw [hc]
  ring

lemma orient {S T : Finset ℕ} {a k r : ℕ} (hs : S.card = k) (ht : T.card = k)
    (hk : 32 ≤ k) (ls : ∀ i ∈ S, a ≤ i) (lt : ∀ i ∈ T, a ≤ i)
    (ha : a ∈ S) (hb : a ∈ T)
    (gap : (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r)
    (lo : (k+1)^2 < 2^(2*r+1)) (hi : 2^(2*r+1) ≤ (k+1)*(k+2))
    (eq : (∑ I ∈ S.powerset, (1:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
      ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) :
    a+1 ∈ S ∧ a+1 ∉ T ∧ (a+2 ∈ S ↔ a+2 ∈ T) ∧
    k+1 ≤ 4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1))+28 ∧
    4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1)) ≤ 3*(k+1)+28 := by
  obtain ⟨u,hu⟩ := digits S 1 a ha ls (Or.inl rfl)
  obtain ⟨v,hv⟩ := digits T 3 a hb lt (Or.inr rfl)
  have he := bracket hs ht hk ls lt gap lo hi eq
  rw [hu,hv] at eq
  have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a+1)) (Nat.add_left_cancel eq)
  have hd : ((a+1 ∈ S ∧ a+1 ∉ T) ∨ (a+1 ∈ T ∧ a+1 ∉ S)) ∧ (a+2 ∈ S ↔ a+2 ∈ T) := by
    split_ifs at h <;> first | omega | tauto
  let X := (k:ℚ)+1
  let D := ((k:ℚ)+1)*(k+2)-2^(2*r+1)
  have hx : 33 ≤ X := by unfold X; have ht : (32:ℚ) ≤ k := by exact_mod_cast hk
                         linarith
  have hx0 : 0 ≤ X := by linarith
  have hD : 0 ≤ D := sub_nonneg.mpr (by exact_mod_cast hi)
  have hp : 0 ≤ 2^(a+1)*D := by positivity
  have g := hd.2
  rcases hd.1 with ⟨f,t⟩|⟨f,t⟩
  · refine ⟨f,t,g,?_⟩
    have hw := scale hx0 (tail ls lt ha hb f t g)
    obtain ⟨hl,hr⟩ := abs_le.mp hw
    obtain ⟨h1,h2⟩ := abs_le.mp he
    have w : X ≤ 4*2^(a+1)*D+28 ∧ 4*2^(a+1)*D ≤ 3*X+28 := by
      unfold D X at *
      constructor <;> linarith only [hl,hr,h1,h2]
    have ec : D = (↑((k+1)*(k+2)-2^(2*r+1):ℕ) : ℚ) := by
      rw [Nat.cast_sub hi]
      push_cast
      rfl
    rw [ec] at w
    unfold X at w
    exact_mod_cast w
  · have hw := scale hx0 (tail lt ls hb ha f t g.symm)
    have h1 := (abs_le.mp he).2
    have hl := (abs_le.mp hw).1
    unfold D X at *
    exfalso
    linarith only [hl,h1,hp,hx]

lemma skip {k r : ℕ} (ho : Odd k) (lo : (k+1)^2 < 2^(2*r+1))
    (up : 2^(2*r+1) < (k+2)^2) (hi : 2^(2*r+1) ≤ (k+1)*(k+2)) :
    32 ≤ k ∧ (8*((k+1)*(k+2)-2^(2*r+1)) ≤ 3*(k+1)+28 → 14 ≤ r ∧ 16000 ≤ k) := by
  have e : k+1 = Nat.sqrt (2^(2*r+1)) := Nat.eq_sqrt'.mpr ⟨lo.le,up⟩
  have hc : k+2 = Nat.sqrt (2^(2*r+1))+1 := by omega
  rw [hc,e] at hi
  rw [hc,e]
  have big (h : 14 ≤ r) : 16000 ≤ k := by
    have hv : 2^29 ≤ (2:ℕ)^(2*r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h' := Nat.sqrt_le_sqrt hv
    have h0 : 16001 ≤ Nat.sqrt (2^29) := Nat.le_sqrt.mpr (by decide)
    omega
  by_cases hr : 14 ≤ r
  · exact ⟨by have := big hr; omega,fun _ => ⟨hr,big hr⟩⟩
  obtain ⟨j,hj⟩ := ho
  have lr : r ≤ 13 := by omega
  clear lo up
  have cert : ∀ i ∈ Finset.range 14,
      let D := 2^(2*i+1)
      let X := Nat.sqrt D
      X%2 = 0 → D ≤ X*(X+1) → 33 ≤ X ∧ 3*X+28 < 8*(X*(X+1)-D) := by
    decide +kernel
  have h := cert r (Finset.mem_range.mpr (by omega)) (by omega) hi
  omega

lemma uniqueScale (k d : ℕ) (hk : 16000 ≤ k) (a b : ℕ)
    (both : (k+1 ≤ 4*2^(a+1)*d+28 ∧ 4*2^(a+1)*d+56 < 2*(k+1) ∧
        k+1 ≤ 4*2^(b+1)*d+28 ∧ 4*2^(b+1)*d+56 < 2*(k+1)) ∨
      (2*(k+1) ≤ 4*2^(a+1)*d+56 ∧ 4*2^(a+1)*d ≤ 3*(k+1)+28 ∧
        2*(k+1) ≤ 4*2^(b+1)*d+56 ∧ 4*2^(b+1)*d ≤ 3*(k+1)+28)) : a=b := by
  have inc (x y : ℕ) (h : x < y) : 2*(4*2^(x+1)*d) ≤ 4*2^(y+1)*d := by
    have hp : (2:ℕ)^(x+1+1) ≤ 2^(y+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hp
    nlinarith only [Nat.mul_le_mul_right d hp]
  rcases lt_trichotomy a b with hab|hab|hab
  · have := inc a b hab
    omega
  · exact hab
  · have := inc b a hab
    omega

def H1 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) ≤ (k+1)*(k+2) →
    14 ≤ r → 16000 ≤ k → a+1 ∈ S → a+1 ∉ T → (a+2 ∈ S ↔ a+2 ∈ T) →
    k+1 ≤ 4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1))+28 → 4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1))+56 < 2*(k+1) →
    (∀ b : ℕ, k+1 ≤ 4*2^(b+1)*((k+1)*(k+2)-2^(2*r+1))+28 → 4*2^(b+1)*((k+1)*(k+2)-2^(2*r+1))+56 < 2*(k+1) → a=b) →
    W 1 S ≠ W 3 T

/-- The upper side of the narrow arithmetic interval. -/

def H2 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) ≤ (k+1)*(k+2) →
    14 ≤ r → 16000 ≤ k → a+1 ∈ S → a+1 ∉ T → (a+2 ∈ S ↔ a+2 ∈ T) →
    2*(k+1) ≤ 4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1))+56 → 4*2^(a+1)*((k+1)*(k+2)-2^(2*r+1)) ≤ 3*(k+1)+28 →
    (∀ b : ℕ, 2*(k+1) ≤ 4*2^(b+1)*((k+1)*(k+2)-2^(2*r+1))+56 → 4*2^(b+1)*((k+1)*(k+2)-2^(2*r+1)) ≤ 3*(k+1)+28 → a=b) →
    W 1 S ≠ W 3 T

/-- The upper side of the narrow arithmetic interval. -/

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H2_R1_H1_R1.H1 := by
  intro first second k a r S T hk ho hm hs ht ha hb ls lt gap lo up l u hi eq
  obtain ⟨hk',bound⟩ := skip ho lo up hi
  obtain ⟨s,t,e,p,q⟩ := orient hs ht hk' ls lt ha hb gap lo hi eq
  let d := (k+1)*(k+2)-2^(2*r+1)
  have small : 8*d ≤ 4*2^(a+1)*d := by
    have h : 2^1 ≤ (2:ℕ)^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [Nat.mul_le_mul_right d h]
  obtain ⟨hr,hbig⟩ := bound (small.trans q)
  rcases lt_or_ge (4*2^(a+1)*d+56) (2*(k+1)) with h|h
  · exact first k a r S T hk ho hm hs ht ha hb ls lt gap lo up l u hi hr hbig s t e p h
      (fun b f g => uniqueScale k d hbig a b (.inl ⟨p,h,f,g⟩)) eq
  · exact second k a r S T hk ho hm hs ht ha hb ls lt gap lo up l u hi hr hbig s t e h q
      (fun b f g => uniqueScale k d hbig a b (.inr ⟨h,q,f,g⟩)) eq

end OMA.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R2
