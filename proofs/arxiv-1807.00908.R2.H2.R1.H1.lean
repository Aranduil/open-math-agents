import OMAReductions.R_arxiv_1807_00908_R2_H2_R1

-- Proof of arxiv-1807.00908.R2.H2.R1.H1
-- Credit: @GusEllerm

namespace Arxiv180700908R2H2R1H1

open OMA.S_arxiv_1807_00908

private lemma f_pos {n : ℕ} (hn : 0 < n) : 0 < f n := by
  unfold f
  split_ifs <;> omega

private lemma f_iter_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < f^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact f_pos ih

private lemma f_even {x : ℕ} (hx : x % 2 = 0) : f x = x / 2 := by
  unfold f
  split_ifs <;> omega

private lemma f_mod4_one {x : ℕ} (hx : x % 4 = 1) : f x = 7 * x + 1 := by
  unfold f
  rw [if_pos hx]

private lemma f_mod4_three {x : ℕ} (hx : x % 4 = 3) : f x = 7 * x - 1 := by
  unfold f
  rw [if_neg (by omega), if_pos hx]

private lemma f_iter_div2 {x : ℕ} (hx : x % 2 = 0) : f^[1] x = x / 2 := by
  simpa using f_even hx

private lemma f_iter_div4 {x : ℕ} (hx : x % 4 = 0) : f^[2] x = x / 4 := by
  change f (f x) = x / 4
  have h1 : f x = x / 2 := f_even (by omega)
  rw [h1, f_even (by omega)]
  omega

private lemma f_iter_div16 {x : ℕ} (hx : x % 16 = 0) : f^[4] x = x / 16 := by
  have h1 : f^[2] x = x / 4 := f_iter_div4 (by omega)
  have h2 : f^[2] (x / 4) = (x / 4) / 4 := f_iter_div4 (by omega)
  have h3 : f^[4] x = f^[2] (f^[2] x) := by rw [← Function.iterate_add_apply]
  rw [h3, h1, h2]
  omega

private lemma f_iter_div256 {x : ℕ} (hx : x % 256 = 0) : f^[8] x = x / 256 := by
  have h1 : f^[4] x = x / 16 := f_iter_div16 (by omega)
  have h2 : f^[4] (x / 16) = (x / 16) / 16 := f_iter_div16 (by omega)
  have h3 : f^[8] x = f^[4] (f^[4] x) := by
    rw [← Function.iterate_add_apply]
  rw [h3, h1, h2]
  omega

private lemma reach_trans {x y z : ℕ} (h1 : ∃ k, f^[k] x = y) (h2 : ∃ k, f^[k] y = z) :
    ∃ k, f^[k] x = z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k2 + k1, Function.iterate_add_apply f k2 k1 x⟩

private lemma beq_true_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private lemma beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b
  · rfl
  · exact (h (Nat.eq_of_beq_eq_true hq)).elim

private lemma if_beq_false {r x : ℕ} {b : Bool} (hne : r ≠ x) (hb : b = false) :
    (if Nat.beq r x then true else b) = false := by
  rw [if_neg (fun h => hne (Nat.eq_of_beq_eq_true h)), hb]

private def strip2Fast (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then
    let x := if Nat.beq (x % 256) 0 then x / 256 else x
    let x := if Nat.beq (x % 16) 0 then x / 16 else x
    let x := if Nat.beq (x % 4) 0 then x / 4 else x
    if Nat.beq (x % 2) 0 then x / 2 else x
  else x

private lemma strip2Fast_reach (x : ℕ) : ∃ k, f^[k] x = strip2Fast x := by
  unfold strip2Fast
  by_cases h0 : Nat.beq (x % 2) 0 = true
  · rw [if_pos h0]
    dsimp only
    have h1 : ∃ k, f^[k] x = if Nat.beq (x % 256) 0 then x / 256 else x := by
      by_cases h256 : Nat.beq (x % 256) 0 = true
      · rw [if_pos h256]
        exact ⟨8, f_iter_div256 (Nat.eq_of_beq_eq_true h256)⟩
      · rw [if_neg h256]; exact ⟨0, rfl⟩
    set x1 := if Nat.beq (x % 256) 0 then x / 256 else x
    have h2 : ∃ k, f^[k] x1 = if Nat.beq (x1 % 16) 0 then x1 / 16 else x1 := by
      by_cases h16 : Nat.beq (x1 % 16) 0 = true
      · rw [if_pos h16]
        exact ⟨4, f_iter_div16 (Nat.eq_of_beq_eq_true h16)⟩
      · rw [if_neg h16]; exact ⟨0, rfl⟩
    set x2 := if Nat.beq (x1 % 16) 0 then x1 / 16 else x1
    have h3 : ∃ k, f^[k] x2 = if Nat.beq (x2 % 4) 0 then x2 / 4 else x2 := by
      by_cases h4 : Nat.beq (x2 % 4) 0 = true
      · rw [if_pos h4]
        exact ⟨2, f_iter_div4 (Nat.eq_of_beq_eq_true h4)⟩
      · rw [if_neg h4]; exact ⟨0, rfl⟩
    set x3 := if Nat.beq (x2 % 4) 0 then x2 / 4 else x2
    have h4 : ∃ k, f^[k] x3 = if Nat.beq (x3 % 2) 0 then x3 / 2 else x3 := by
      by_cases h2' : Nat.beq (x3 % 2) 0 = true
      · rw [if_pos h2']
        exact ⟨1, f_iter_div2 (Nat.eq_of_beq_eq_true h2')⟩
      · rw [if_neg h2']; exact ⟨0, rfl⟩
    exact reach_trans h1 (reach_trans h2 (reach_trans h3 h4))
  · rw [if_neg h0]
    exact ⟨0, rfl⟩

private def stepOddFast (x : ℕ) : ℕ :=
  let r := x % 8
  if Nat.beq r 5 then (7 * x + 1) / 4
  else if Nat.beq r 3 then (7 * x - 1) / 4
  else if Nat.beq r 1 then strip2Fast ((7 * x + 1) / 8)
  else if Nat.beq r 7 then strip2Fast ((7 * x - 1) / 8)
  else strip2Fast (x / 2)

private lemma stepOddFast_reach (x : ℕ) : ∃ k, f^[k] x = stepOddFast x := by
  unfold stepOddFast
  dsimp only
  by_cases h5 : Nat.beq (x % 8) 5 = true
  · rw [if_pos h5]
    have hx : x % 8 = 5 := Nat.eq_of_beq_eq_true h5
    refine reach_trans ⟨1, f_mod4_one (by omega)⟩ ⟨2, f_iter_div4 (by omega)⟩
  · rw [if_neg h5]
    by_cases h3 : Nat.beq (x % 8) 3 = true
    · rw [if_pos h3]
      have hx : x % 8 = 3 := Nat.eq_of_beq_eq_true h3
      refine reach_trans ⟨1, f_mod4_three (by omega)⟩ ⟨2, f_iter_div4 (by omega)⟩
    · rw [if_neg h3]
      by_cases h1 : Nat.beq (x % 8) 1 = true
      · rw [if_pos h1]
        have hx : x % 8 = 1 := Nat.eq_of_beq_eq_true h1
        have hstep : ∃ k, f^[k] x = (7 * x + 1) / 8 :=
          reach_trans ⟨1, f_mod4_one (by omega)⟩
            (reach_trans ⟨2, f_iter_div4 (by omega)⟩ ⟨1, by rw [f_iter_div2 (by omega)]; omega⟩)
        exact reach_trans hstep (strip2Fast_reach _)
      · rw [if_neg h1]
        by_cases h7 : Nat.beq (x % 8) 7 = true
        · rw [if_pos h7]
          have hx : x % 8 = 7 := Nat.eq_of_beq_eq_true h7
          have hstep : ∃ k, f^[k] x = (7 * x - 1) / 8 :=
            reach_trans ⟨1, f_mod4_three (by omega)⟩
              (reach_trans ⟨2, f_iter_div4 (by omega)⟩ ⟨1, by rw [f_iter_div2 (by omega)]; omega⟩)
          exact reach_trans hstep (strip2Fast_reach _)
        · rw [if_neg h7]
          have hne5 : x % 8 ≠ 5 := fun h => h5 (beq_true_of_eq h)
          have hne3 : x % 8 ≠ 3 := fun h => h3 (beq_true_of_eq h)
          have hne1 : x % 8 ≠ 1 := fun h => h1 (beq_true_of_eq h)
          have hne7 : x % 8 ≠ 7 := fun h => h7 (beq_true_of_eq h)
          exact reach_trans ⟨1, f_iter_div2 (by omega)⟩ (strip2Fast_reach _)

private def isMerged (n cur : ℕ) : Bool :=
  if Nat.ble (cur + 1) n then true
  else if Nat.ble (4 * cur + 2) (7 * n) then
    let r7 := cur % 7
    if Nat.beq r7 2 then true else Nat.beq r7 5
  else false

private lemma isMerged_sound {n cur : ℕ} (hn : 0 < n) (hreach : ∃ i, f^[i] n = cur)
    (hm : isMerged n cur = true) :
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
  unfold isMerged at hm
  by_cases hlt : Nat.ble (cur + 1) n = true
  · have hcur_lt : cur < n := by
      have := Nat.le_of_ble_eq_true hlt
      omega
    rcases hreach with ⟨i, hi⟩
    have hcur_pos : 0 < cur := hi ▸ f_iter_pos i hn
    exact ⟨cur, hcur_pos, hcur_lt, i, 0, by simpa using hi⟩
  · rw [if_neg hlt] at hm
    by_cases h7 : Nat.ble (4 * cur + 2) (7 * n) = true
    · rw [if_pos h7] at hm
      have h4lt : 4 * cur + 1 < 7 * n := by
        have := Nat.le_of_ble_eq_true h7
        omega
      rcases hreach with ⟨i, hi⟩
      dsimp only at hm
      by_cases hr2 : Nat.beq (cur % 7) 2 = true
      · have hmod : cur % 7 = 2 := Nat.eq_of_beq_eq_true hr2
        let t := cur / 7
        have hcur_eq : cur = 7 * t + 2 := by omega
        let m := 4 * t + 1
        have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        have hfm : f^[3] m = cur := by
          have h1 : f m = 7 * m + 1 := f_mod4_one (by omega)
          have h2 : f^[2] (7 * m + 1) = (7 * m + 1) / 4 := f_iter_div4 (by omega)
          rw [Function.iterate_succ_apply f 2 m, h1, h2]
          omega
        exact ⟨m, hm_pos, hm_lt, i, 3, hi.trans hfm.symm⟩
      · rw [if_neg hr2] at hm
        have hmod : cur % 7 = 5 := Nat.eq_of_beq_eq_true hm
        let t := cur / 7
        have hcur_eq : cur = 7 * t + 5 := by omega
        let m := 4 * t + 3
        have hm_pos : 0 < m := Nat.succ_pos _
        have hm_lt : m < n := by omega
        have hfm : f^[3] m = cur := by
          have h1 : f m = 7 * m - 1 := f_mod4_three (by omega)
          have h2 : f^[2] (7 * m - 1) = (7 * m - 1) / 4 := f_iter_div4 (by omega)
          rw [Function.iterate_succ_apply f 2 m, h1, h2]
          omega
        exact ⟨m, hm_pos, hm_lt, i, 3, hi.trans hfm.symm⟩
    · rw [if_neg h7] at hm
      cases hm

private def checkOneBin (depth n cur : ℕ) : ℕ :=
  if isMerged n cur then 0
  else match depth with
    | 0 => stepOddFast cur
    | d + 1 =>
      let mid := checkOneBin d n cur
      if Nat.beq mid 0 then 0 else checkOneBin d n mid

private lemma checkOneBin_sound (depth n cur : ℕ) (hn : 0 < n) (hreach : ∃ i, f^[i] n = cur) :
    (checkOneBin depth n cur = 0 → ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m) ∧
    (checkOneBin depth n cur ≠ 0 → ∃ i, f^[i] n = checkOneBin depth n cur) := by
  induction depth generalizing cur with
  | zero =>
    unfold checkOneBin
    by_cases hm : isMerged n cur = true
    · rw [if_pos hm]
      exact ⟨fun _ => isMerged_sound hn hreach hm, fun h => (h rfl).elim⟩
    · rw [if_neg hm]
      have hs := reach_trans hreach (stepOddFast_reach cur)
      refine ⟨fun h => ?_, fun _ => hs⟩
      dsimp only at h
      rcases hs with ⟨i, hi⟩
      have hpos := f_iter_pos i hn
      rw [h] at hi
      omega
  | succ d ih =>
    unfold checkOneBin
    by_cases hm : isMerged n cur = true
    · rw [if_pos hm]
      exact ⟨fun _ => isMerged_sound hn hreach hm, fun h => (h rfl).elim⟩
    · rw [if_neg hm]
      dsimp only
      have ih1 := ih cur hreach
      by_cases hmid : Nat.beq (checkOneBin d n cur) 0 = true
      · rw [if_pos hmid]
        exact ⟨fun _ => ih1.1 (Nat.eq_of_beq_eq_true hmid), fun h => (h rfl).elim⟩
      · rw [if_neg hmid]
        have hmid_ne : checkOneBin d n cur ≠ 0 := fun h => hmid (beq_true_of_eq h)
        exact ih (checkOneBin d n cur) (ih1.2 hmid_ne)

private def isBad64 (r : ℕ) : Bool :=
  if Nat.beq r 5 then true
  else if Nat.beq r 13 then true
  else if Nat.beq r 51 then true
  else Nat.beq r 59

private def isBad49 (r : ℕ) : Bool :=
  if Nat.beq r 8 then true
  else if Nat.beq r 20 then true
  else if Nat.beq r 29 then true
  else Nat.beq r 41

private def isBad343 (r : ℕ) : Bool :=
  if Nat.beq r 4 then true else if Nat.beq r 36 then true
  else if Nat.beq r 39 then true else if Nat.beq r 50 then true
  else if Nat.beq r 111 then true else if Nat.beq r 143 then true
  else if Nat.beq r 146 then true else if Nat.beq r 157 then true
  else if Nat.beq r 186 then true else if Nat.beq r 197 then true
  else if Nat.beq r 200 then true else if Nat.beq r 232 then true
  else if Nat.beq r 293 then true else if Nat.beq r 304 then true
  else if Nat.beq r 307 then true else Nat.beq r 339

private def isAdm (n : ℕ) : Bool :=
  if isBad64 (n % 64) then false
  else
    let r7 := n % 7
    if Nat.beq r7 2 then false
    else if Nat.beq r7 5 then false
    else if isBad49 (n % 49) then false
    else if isBad343 (n % 343) then false
    else true

private lemma isBad64_false {r : ℕ} (h : r ∉ ([5,13,51,59] : List ℕ)) :
    isBad64 r = false := by
  unfold isBad64
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  exact beq_false_of_ne (fun e => h (by rw [e]; decide))

private lemma isBad49_false {r : ℕ} (h : r ∉ ([8,20,29,41] : List ℕ)) :
    isBad49 r = false := by
  unfold isBad49
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  exact beq_false_of_ne (fun e => h (by rw [e]; decide))

private lemma isBad343_false {r : ℕ}
    (h : r ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ)) :
    isBad343 r = false := by
  unfold isBad343
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  refine if_beq_false (fun e => h (by rw [e]; decide)) ?_
  exact beq_false_of_ne (fun e => h (by rw [e]; decide))

private lemma isAdm_of_hyp {n : ℕ}
    (h64 : n % 64 ∉ ([5,13,51,59] : List ℕ))
    (h343 : n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ))
    (h7 : n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) :
    isAdm n = true := by
  unfold isAdm
  dsimp only
  rw [isBad64_false h64, isBad49_false h7.2.2, isBad343_false h343]
  rw [beq_false_of_ne h7.1, beq_false_of_ne h7.2.1]
  rfl

private def symAdvance (fuel M r a b : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (a, b)
  | fuel + 1 =>
    if Nat.ble a M && Nat.ble (a + b + 1) (M + r) then (a, b)
    else if Nat.beq (a % 2) 0 && Nat.beq (b % 2) 0 then
      symAdvance fuel M r (a / 2) (b / 2)
    else if Nat.beq (a % 4) 0 && Nat.beq (b % 4) 1 then
      symAdvance fuel M r (7 * a) (7 * b + 1)
    else if Nat.beq (a % 4) 0 && Nat.beq (b % 4) 3 then
      symAdvance fuel M r (7 * a) (7 * b - 1)
    else (a, b)

private lemma symAdvance_reach (fuel M r a b : ℕ)
    (h : ∀ q : ℕ, ∃ k, f^[k] (M * q + r) = a * q + b) :
    ∀ q : ℕ, ∃ k, f^[k] (M * q + r) = (symAdvance fuel M r a b).1 * q + (symAdvance fuel M r a b).2 := by
  induction fuel generalizing a b with
  | zero => exact h
  | succ fuel ih =>
    unfold symAdvance
    split_ifs with hstop hev hm1 hm3
    · exact h
    · apply ih
      intro q
      simp only [Bool.and_eq_true] at hev
      have ha2 : a % 2 = 0 := Nat.eq_of_beq_eq_true hev.1
      have hb2 : b % 2 = 0 := Nat.eq_of_beq_eq_true hev.2
      have ha_eq : a = 2 * (a / 2) := by omega
      have hb_eq : b = 2 * (b / 2) := by omega
      refine reach_trans (h q) ⟨1, ?_⟩
      have hsum : a * q + b = 2 * ((a / 2) * q + b / 2) := by
        calc a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) := by rw [← ha_eq, ← hb_eq]
          _ = 2 * ((a / 2) * q + b / 2) := by ring
      rw [f_iter_div2 (by omega), hsum, Nat.mul_div_cancel_left _ (by omega)]
    · apply ih
      intro q
      simp only [Bool.and_eq_true] at hm1
      have ha4 : a % 4 = 0 := Nat.eq_of_beq_eq_true hm1.1
      have hb4 : b % 4 = 1 := Nat.eq_of_beq_eq_true hm1.2
      have ha_eq : a = 4 * (a / 4) := by omega
      have hmod : (a * q + b) % 4 = 1 := by
        rw [ha_eq, Nat.mul_assoc, Nat.mul_add_mod]; exact hb4
      refine reach_trans (h q) ⟨1, ?_⟩
      change f (a * q + b) = 7 * a * q + (7 * b + 1)
      rw [f_mod4_one hmod]
      ring
    · apply ih
      intro q
      simp only [Bool.and_eq_true] at hm3
      have ha4 : a % 4 = 0 := Nat.eq_of_beq_eq_true hm3.1
      have hb4 : b % 4 = 3 := Nat.eq_of_beq_eq_true hm3.2
      have ha_eq : a = 4 * (a / 4) := by omega
      have hmod : (a * q + b) % 4 = 3 := by
        rw [ha_eq, Nat.mul_assoc, Nat.mul_add_mod]; exact hb4
      refine reach_trans (h q) ⟨1, ?_⟩
      change f (a * q + b) = 7 * a * q + (7 * b - 1)
      rw [f_mod4_three hmod]
      have h1 : 7 * (a * q + b) = 7 * a * q + 7 * b := by ring
      rw [h1, Nat.add_sub_assoc (by omega)]
    · exact h

private def checkAffine (depth N M r a b : ℕ) : Bool :=
  if Nat.ble (N + 1) r then true
  else if Nat.ble (N + 1) (M + r) then
    if isAdm r then Nat.beq (checkOneBin 10 r b) 0 else true
  else
    let p := symAdvance 30 M r a b
    let a' := p.1
    let b' := p.2
    if Nat.ble a' M && Nat.ble (a' + b' + 1) (M + r) then
      if Nat.ble (b' + 1) r then true
      else if isAdm r then Nat.beq (checkOneBin 10 r b') 0 else true
    else match depth with
      | 0 => false
      | d + 1 =>
        if checkAffine d N (2 * M) r (2 * a') b' then
          checkAffine d N (2 * M) (r + M) (2 * a') (a' + b')
        else false

private lemma checkAffine_sound (depth N M r a b : ℕ)
    (hr : 0 < r)
    (hreach : ∀ q : ℕ, ∃ k, f^[k] (M * q + r) = a * q + b)
    (hchk : checkAffine depth N M r a b = true) :
    ∀ q : ℕ, M * q + r ≤ N → isAdm (M * q + r) = true →
      ∃ m, 0 < m ∧ m < M * q + r ∧ ∃ i j : ℕ, f^[i] (M * q + r) = f^[j] m := by
  induction depth generalizing M r a b with
  | zero =>
    unfold checkAffine at hchk
    by_cases hrN : Nat.ble (N + 1) r = true
    · intro q hle _
      have := Nat.le_of_ble_eq_true hrN
      omega
    · rw [if_neg hrN] at hchk
      by_cases hMrN : Nat.ble (N + 1) (M + r) = true
      · rw [if_pos hMrN] at hchk
        have hMr : N < M + r := by
          have := Nat.le_of_ble_eq_true hMrN
          omega
        intro q hle hadm
        have hq0 : q = 0 := by nlinarith
        subst hq0
        simp only [Nat.mul_zero, Nat.zero_add] at hadm ⊢
        rw [if_pos hadm] at hchk
        have hr0 : ∃ k, f^[k] r = b := by
          simpa using hreach 0
        exact (checkOneBin_sound 10 r b hr hr0).1 (Nat.eq_of_beq_eq_true hchk)
      · rw [if_neg hMrN] at hchk
        dsimp only at hchk
        have hreach' := symAdvance_reach 30 M r a b hreach
        set a' := (symAdvance 30 M r a b).1
        set b' := (symAdvance 30 M r a b).2
        by_cases hprune : (Nat.ble a' M && Nat.ble (a' + b' + 1) (M + r)) = true
        · rw [if_pos hprune] at hchk
          simp only [Bool.and_eq_true] at hprune
          have haM : a' ≤ M := Nat.le_of_ble_eq_true hprune.1
          have hab : a' + b' < M + r := by
            have := Nat.le_of_ble_eq_true hprune.2
            omega
          intro q hle hadm
          by_cases hq0 : q = 0
          · subst hq0
            simp only [Nat.mul_zero, Nat.zero_add] at hadm ⊢
            have hr0 : ∃ k, f^[k] r = b' := by
              simpa using hreach' 0
            by_cases hb'r : Nat.ble (b' + 1) r = true
            · have hlt : b' < r := by
                have := Nat.le_of_ble_eq_true hb'r
                omega
              rcases hr0 with ⟨k, hk⟩
              exact ⟨b', hk ▸ f_iter_pos k hr, hlt, k, 0, by simpa using hk⟩
            · rw [if_neg hb'r, if_pos hadm] at hchk
              exact (checkOneBin_sound 10 r b' hr hr0).1 (Nat.eq_of_beq_eq_true hchk)
          · have hlt : a' * q + b' < M * q + r := by
              have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
              have : a' * (q - 1) ≤ M * (q - 1) := Nat.mul_le_mul_right _ haM
              have : a' * q = a' * (q - 1) + a' := by
                rw [← Nat.mul_succ]; congr 1; omega
              have : M * q = M * (q - 1) + M := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            rcases hreach' q with ⟨k, hk⟩
            have hpos : 0 < a' * q + b' := hk ▸ f_iter_pos k (by omega)
            exact ⟨a' * q + b', hpos, hlt, k, 0, by simpa using hk⟩
        · rw [if_neg hprune] at hchk
          cases hchk
  | succ d ih =>
    unfold checkAffine at hchk
    by_cases hrN : Nat.ble (N + 1) r = true
    · intro q hle _
      have := Nat.le_of_ble_eq_true hrN
      omega
    · rw [if_neg hrN] at hchk
      by_cases hMrN : Nat.ble (N + 1) (M + r) = true
      · rw [if_pos hMrN] at hchk
        have hMr : N < M + r := by
          have := Nat.le_of_ble_eq_true hMrN
          omega
        intro q hle hadm
        have hq0 : q = 0 := by nlinarith
        subst hq0
        simp only [Nat.mul_zero, Nat.zero_add] at hadm ⊢
        rw [if_pos hadm] at hchk
        have hr0 : ∃ k, f^[k] r = b := by
          simpa using hreach 0
        exact (checkOneBin_sound 10 r b hr hr0).1 (Nat.eq_of_beq_eq_true hchk)
      · rw [if_neg hMrN] at hchk
        dsimp only at hchk
        have hreach' := symAdvance_reach 30 M r a b hreach
        set a' := (symAdvance 30 M r a b).1
        set b' := (symAdvance 30 M r a b).2
        by_cases hprune : (Nat.ble a' M && Nat.ble (a' + b' + 1) (M + r)) = true
        · rw [if_pos hprune] at hchk
          simp only [Bool.and_eq_true] at hprune
          have haM : a' ≤ M := Nat.le_of_ble_eq_true hprune.1
          have hab : a' + b' < M + r := by
            have := Nat.le_of_ble_eq_true hprune.2
            omega
          intro q hle hadm
          by_cases hq0 : q = 0
          · subst hq0
            simp only [Nat.mul_zero, Nat.zero_add] at hadm ⊢
            have hr0 : ∃ k, f^[k] r = b' := by
              simpa using hreach' 0
            by_cases hb'r : Nat.ble (b' + 1) r = true
            · have hlt : b' < r := by
                have := Nat.le_of_ble_eq_true hb'r
                omega
              rcases hr0 with ⟨k, hk⟩
              exact ⟨b', hk ▸ f_iter_pos k hr, hlt, k, 0, by simpa using hk⟩
            · rw [if_neg hb'r, if_pos hadm] at hchk
              exact (checkOneBin_sound 10 r b' hr hr0).1 (Nat.eq_of_beq_eq_true hchk)
          · have hlt : a' * q + b' < M * q + r := by
              have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
              have : a' * (q - 1) ≤ M * (q - 1) := Nat.mul_le_mul_right _ haM
              have : a' * q = a' * (q - 1) + a' := by
                rw [← Nat.mul_succ]; congr 1; omega
              have : M * q = M * (q - 1) + M := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            rcases hreach' q with ⟨k, hk⟩
            have hpos : 0 < a' * q + b' := hk ▸ f_iter_pos k (by omega)
            exact ⟨a' * q + b', hpos, hlt, k, 0, by simpa using hk⟩
        · rw [if_neg hprune] at hchk
          have hboth : checkAffine d N (2 * M) r (2 * a') b' = true ∧
              checkAffine d N (2 * M) (r + M) (2 * a') (a' + b') = true := by
            by_cases hL : checkAffine d N (2 * M) r (2 * a') b' = true
            · rw [if_pos hL] at hchk; exact ⟨hL, hchk⟩
            · rw [if_neg hL] at hchk; cases hchk
          intro q hle hadm
          rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
          · have heq : M * (2 * q') + r = 2 * M * q' + r := by ring
            rw [heq] at hle hadm ⊢
            refine ih (2 * M) r (2 * a') b' hr ?_ hboth.1 q' hle hadm
            intro t
            have h1 := hreach' (2 * t)
            have hL : M * (2 * t) + r = 2 * M * t + r := by ring
            have hR : a' * (2 * t) + b' = 2 * a' * t + b' := by ring
            rw [hL, hR] at h1
            exact h1
          · have heq : M * (2 * q' + 1) + r = 2 * M * q' + (r + M) := by ring
            rw [heq] at hle hadm ⊢
            refine ih (2 * M) (r + M) (2 * a') (a' + b') (by omega) ?_ hboth.2 q' hle hadm
            intro t
            have h1 := hreach' (2 * t + 1)
            have hL : M * (2 * t + 1) + r = 2 * M * t + (r + M) := by ring
            have hR : a' * (2 * t + 1) + b' = 2 * a' * t + (a' + b') := by ring
            rw [hL, hR] at h1
            exact h1

private theorem check_r21 : checkAffine 15 1000000 64 21 64 21 = true := by decide +kernel
private theorem check_r29 : checkAffine 15 1000000 64 29 64 29 = true := by decide +kernel
private theorem check_r37 : checkAffine 15 1000000 64 37 64 37 = true := by decide +kernel
private theorem check_r45 : checkAffine 15 1000000 64 45 64 45 = true := by decide +kernel
private theorem check_r53 : checkAffine 15 1000000 64 53 64 53 = true := by decide +kernel
private theorem check_r61 : checkAffine 15 1000000 64 61 64 61 = true := by decide +kernel

end Arxiv180700908R2H2R1H1

open Arxiv180700908R2H2R1H1 in
theorem OMA.solution : OMA.R_arxiv_1807_00908_R2_H2_R1.H1 := by
  intro n hle h8 h64 h343 h7
  have hadm := isAdm_of_hyp h64 h343 h7
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h64
  have hmod : n % 64 = 21 ∨ n % 64 = 29 ∨ n % 64 = 37 ∨ n % 64 = 45 ∨ n % 64 = 53 ∨ n % 64 = 61 := by
    omega
  let q := n / 64
  rcases hmod with hr | hr | hr | hr | hr | hr
  · have hn : n = 64 * q + 21 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 21 64 21 (by omega) (fun _ => ⟨0, rfl⟩) check_r21 q hle hadm
  · have hn : n = 64 * q + 29 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 29 64 29 (by omega) (fun _ => ⟨0, rfl⟩) check_r29 q hle hadm
  · have hn : n = 64 * q + 37 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 37 64 37 (by omega) (fun _ => ⟨0, rfl⟩) check_r37 q hle hadm
  · have hn : n = 64 * q + 45 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 45 64 45 (by omega) (fun _ => ⟨0, rfl⟩) check_r45 q hle hadm
  · have hn : n = 64 * q + 53 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 53 64 53 (by omega) (fun _ => ⟨0, rfl⟩) check_r53 q hle hadm
  · have hn : n = 64 * q + 61 := by omega
    rw [hn] at hle hadm ⊢
    exact checkAffine_sound 15 1000000 64 61 64 61 (by omega) (fun _ => ⟨0, rfl⟩) check_r61 q hle hadm
