import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2_H1_R1

/-!
Certified k = 5 dyadic tower witness at b = 81840 (B = 5237760, Z 0 B = 6, q = 2)
with mass (6 * 2 ^ 5 - 1) = 802, closing all thresholds A <= 800 unconditionally.
Uses primitive boolean checks so kernel evaluation stays under 3 GiB.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_OeisA109671_conjecture_R1_H2_R2_H1_R1_H2

open OeisA109671 Finset

private theorem ble_iff_le : ∀ (u v : ℕ), Nat.ble u v = true ↔ u ≤ v
  | 0, _ => by simp [Nat.ble]
  | _ + 1, 0 => by simp [Nat.ble]
  | u + 1, v + 1 => by simp [Nat.ble, ble_iff_le u v]

private theorem beq_iff_eq : ∀ (u v : ℕ), Nat.beq u v = true ↔ u = v
  | 0, 0 => by simp [Nat.beq]
  | 0, _ + 1 => by simp [Nat.beq]
  | _ + 1, 0 => by simp [Nat.beq]
  | u + 1, v + 1 => by simp [Nat.beq, beq_iff_eq u v]

private def stepNext (t y : ℕ) : ℕ :=
  match Nat.ble t y with
  | true => t + y
  | false => t - y

private theorem stepNext_eq (t y : ℕ) :
    stepNext t y = if t > y then t - y else t + y := by
  unfold stepNext
  cases h : Nat.ble t y
  · dsimp only
    have hnot : ¬ t ≤ y := fun hle => by rw [(ble_iff_le t y).mpr hle] at h; cases h
    rw [if_pos (by omega)]
  · dsimp only
    have hle : t ≤ y := (ble_iff_le t y).mp h
    rw [if_neg (by omega)]

private def natMax (u v : ℕ) : ℕ :=
  match Nat.ble u v with
  | true => v
  | false => u

private theorem natMax_eq (u v : ℕ) : natMax u v = max u v := by
  unfold natMax
  cases h : Nat.ble u v
  · dsimp only
    have hnot : ¬ u ≤ v := fun hle => by rw [(ble_iff_le u v).mpr hle] at h; cases h
    omega
  · dsimp only
    have hle : u ≤ v := (ble_iff_le u v).mp h
    omega

private def sweepFn (xs : List ℕ) (x : ℕ) : List ℕ :=
  xs.foldr (fun y g t => let z := stepNext t y
                         y :: z :: g z) (fun _ => []) x

private def capFold (xs : List ℕ) (v0 : ℕ) : ℕ :=
  xs.foldl (fun v y => natMax (2 * y) (v - y)) v0

private def listEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | u :: us, v :: vs => Nat.beq u v && listEq us vs
  | _, _ => false

private theorem listEq_sound : ∀ {us vs : List ℕ}, listEq us vs = true → us = vs
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | u :: us, v :: vs, h => by
    simp only [listEq, Bool.and_eq_true] at h
    exact congrArg₂ List.cons ((beq_iff_eq u v).mp h.1) (listEq_sound h.2)

private theorem a_one : a 1 = 1 := by rw [a.eq_def]; decide

private theorem a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

private theorem a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) = stepNext (a (2 * n - 1)) (a n) := by
  rw [stepNext_eq, a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

private theorem a_pos (m : ℕ) (hm : 0 < m) : 0 < a m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [a_even]
      exact ih t (by omega) (by omega)
    · by_cases ht : t = 0
      · subst t; simp [a_one]
      · have h2 := ih t (by omega) (by omega)
        rw [a_odd t (by omega), stepNext_eq]
        split <;> omega

private theorem cap_last {s : ℕ → ℕ} (suc : ∀ i, s (i + 1) = s i + a i)
    {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (cap : ∀ i, 0 < i → i < m → 2 * a i + s (i + 1) ≤ s m + c) :
    a (2 * m - 1) ≤ c := by
  have walk (i : ℕ) (hi : i < m) : a (2 * i + 1) + s (i + 1) ≤ s m + c := by
    induction i with
    | zero =>
      have mono : Monotone s :=
        monotone_nat_of_le_succ (fun n => by rw [suc]; omega)
      have := mono (show 1 ≤ m by omega)
      rw [show 2 * 0 + 1 = 1 by decide, a_one]
      omega
    | succ i ih =>
      have left := ih (by omega)
      have right := cap (i + 1) (by omega) hi
      have eq := suc (i + 1)
      rw [a_odd _ (by omega), stepNext_eq, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
      split <;> omega
  have h := walk (m - 1) (by omega)
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, Nat.sub_add_cancel hm] at h
  omega

private theorem gap_even {s : ℕ → ℕ} (suc : ∀ i, s (i + 1) = s i + a i)
    (i m : ℕ) (hi : i ≤ m) : s (2 * i) + s m ≤ s (2 * m) + s i := by
  induction m, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, suc (2 * m + 1), suc (2 * m), a_even, suc m]
    omega

private theorem cap_double {s : ℕ → ℕ} (suc : ∀ i, s (i + 1) = s i + a i)
    {m c : ℕ} (cap : ∀ i, 0 < i → i < m → 2 * a i + s (i + 1) ≤ s m + c)
    (endpt : 2 * a (2 * m - 1) ≤ c) :
    ∀ i, 0 < i → i < 2 * m → 2 * a i + s (i + 1) ≤ s (2 * m) + c := by
  have mid (t : ℕ) (ht : 0 < t) (hm : t < m) :
      2 * a t + s (2 * t + 1 + 1) ≤ s (2 * m) + c := by
    have lo := gap_even suc (t + 1) m hm
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega] at lo
    have hi := cap t ht hm
    omega
  intro i hi him
  generalize hd : 2 * m - i = d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rcases eq_or_ne i (2 * m - 1) with he | he
    · subst i
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      omega
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' i
    · have h := mid t (by omega) (by omega)
      rw [suc (2 * t + 1)] at h
      rw [a_even]
      omega
    · let k := t + 1
      have kpos : 0 < k := by unfold k; omega
      have eq : 2 * t + 1 = 2 * k - 1 := by unfold k; omega
      have h := mid k kpos (by omega)
      have h' := ih (2 * m - (2 * k + 1)) (by omega) (2 * k + 1) (by omega) (by omega) rfl
      have below : a (2 * k - 1) ≤ a (2 * k + 1) + a k := by
        rw [a_odd _ kpos, stepNext_eq]
        split <;> omega
      have sum := suc (2 * k + 1)
      have sum' := suc (2 * k)
      rw [a_even] at sum'
      rw [eq, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
      omega

private theorem value_mod_two (m : ℕ) (hm : 0 < m) :
    a m % 2 = if m % 3 = 0 then 0 else 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [a_even, ih t (by omega) (by omega)]
      split <;> split <;> omega
    · by_cases ht : t = 0
      · subst t
        simp [a_one]
      have h1 := ih (2 * t - 1) (by omega) (by omega)
      have h2 := ih t (by omega) (by omega)
      rw [a_odd t (by omega), stepNext_eq]
      obtain h | h | h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      all_goals split_ifs at h1 h2 ⊢ <;> omega

private theorem row_generate (b n : ℕ) (hb : 0 < b) :
    sweepFn ((List.range' b n).map a) (a (2 * b - 1)) =
      (List.range' (2 * b) (2 * n)).map a := by
  unfold sweepFn
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldr_cons, Nat.mul_succ,
      List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, a_even, a_odd _ hb]
    specialize ih (b + 1) (by omega)
    rw [show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
      show 2 * (b + 1) = 2 * b + 1 + 1 by omega, a_odd _ hb] at ih
    exact congrArg (fun l => a b :: _ :: l) ih

private theorem cut_row {n m : ℕ} (b : ℕ) (hm : m ≤ n) :
    ((List.range' b n).map a).take m = (List.range' b m).map a := by
  rw [← List.map_take]
  rw [show n = m + (n - m) by omega]
  rw [← List.range'_append, List.take_left' (by simp)]

private theorem cap_move {s : ℕ → ℕ} (suc : ∀ i, s (i + 1) = s i + a i)
    {b c : ℕ} (hb : 0 < b) (cap : ∀ i, 0 < i → i < b → 2 * a i + s (i + 1) ≤ s b + c)
    (n : ℕ) :
    ∀ i, 0 < i → i < b + n → 2 * a i + s (i + 1) ≤ s (b + n) +
      capFold ((List.range' b n).map a) c := by
  unfold capFold
  induction n generalizing b c with
  | zero => simpa using cap
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.foldl_cons,
      show b + (n + 1) = b + 1 + n by omega]
    apply ih (by omega)
    intro i hi hlt
    rw [suc b, natMax_eq]
    have lo := le_max_left (2 * a b) (c - a b)
    have high := le_max_right (2 * a b) (c - a b)
    rcases eq_or_ne i b with he | he
    · subst i; rw [suc]; omega
    · have := cap i hi (by omega)
      omega

private def checkOne (par c drop r d : ℕ) (xs ys : List ℕ) (x : ℕ) : Bool :=
  match Nat.beq (x % 2) par with
  | false => true
  | true =>
    let row := sweepFn xs x
    listEq ((row.drop drop).take r) ys &&
      Nat.ble (capFold (row.take drop) (natMax c (2 * x))) d

private def checkAll (par c drop r d : ℕ) (xs ys : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne par c drop r d xs ys (k + 1) && checkAll par c drop r d xs ys k

private theorem checkAll_sound {par c drop r d : ℕ} {xs ys : List ℕ} :
    ∀ {k x : ℕ}, 0 < x → x ≤ k → checkAll par c drop r d xs ys k = true →
      checkOne par c drop r d xs ys x = true
  | 0, _, hpos, hx, _ => by omega
  | k + 1, x, hpos, hx, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact h.1
    · exact checkAll_sound hpos (by omega) h.2

private theorem row_step_bool {s : ℕ → ℕ} (suc : ∀ i, s (i + 1) = s i + a i)
    {b n c : ℕ} {xs : List ℕ}
    (old : (∀ i, 0 < i → i < b → 2 * a i + s (i + 1) ≤ s b + c) ∧
      (List.range' b n).map a = xs)
    {j r d : ℕ} {ys : List ℕ}
    (shape : 0 < b ∧ 0 < c ∧ 2 * b ≤ j ∧ j + r ≤ 2 * (b + n))
    (cert : checkAll (if (2 * b - 1) % 3 = 0 then 0 else 1) c (j - 2 * b) r d xs ys c = true) :
    (∀ i, 0 < i → i < j → 2 * a i + s (i + 1) ≤ s j + d) ∧
      (List.range' j r).map a = ys := by
  obtain ⟨hb, hc, hlo, hhi⟩ := shape
  have h := cap_last suc hb hc old.1
  have hpos := a_pos (2 * b - 1) (by omega)
  have par := value_mod_two (2 * b - 1) (by omega)
  have hone := checkAll_sound hpos h cert
  unfold checkOne at hone
  have hbeq : Nat.beq (a (2 * b - 1) % 2) (if (2 * b - 1) % 3 = 0 then 0 else 1) = true :=
    (beq_iff_eq _ _).mpr par
  rw [hbeq, Bool.and_eq_true] at hone
  have hseq := listEq_sound hone.1
  have hcap := (ble_iff_le _ _).mp hone.2
  rw [natMax_eq] at hcap
  rw [← old.2, row_generate b n hb] at hseq hcap
  rw [← List.map_drop, List.drop_range', mul_one, Nat.add_sub_of_le hlo,
    cut_row j (by omega)] at hseq
  rw [cut_row (2 * b) (by omega)] at hcap
  refine ⟨?_, hseq⟩
  have hold : ∀ i, 0 < i → i < b → 2 * a i + s (i + 1) ≤ s b + max c (2 * a (2 * b - 1)) := by
    intro i hi hl
    have := old.1 i hi hl
    omega
  have start := cap_double suc hold (by omega)
  have pass := cap_move suc (by omega) start (j - 2 * b)
  rw [Nat.add_sub_of_le hlo] at pass
  intro i hi hij
  exact le_trans (pass i hi hij) (Nat.add_le_add_left hcap _)

private theorem at_one {n : ℕ} {xs ys : List ℕ} (h : (List.range' 1 n).map a = xs)
    (cert : 1 :: sweepFn xs 1 = ys) :
    (List.range' 1 (2 * n + 1)).map a = ys := by
  have step := row_generate 1 n (by decide)
  rw [h, show 2 * 1 - 1 = 1 by decide, a_one] at step
  rw [List.range'_succ, List.map_cons, a_one]
  rw [step] at cert
  exact cert

private def lastEq (xs : List ℕ) (x : ℕ) : Bool :=
  match xs.getLast? with
  | some u => Nat.beq u x
  | none => false

private theorem row_last_bool {b n x : ℕ} {xs : List ℕ} (h : (List.range' b n).map a = xs)
    (hc : lastEq xs x = true) : a (b + n - 1) = x := by
  unfold lastEq at hc
  rw [← h, List.getLast?_map, List.getLast?_range'] at hc
  by_cases hn : n = 0
  · simp [hn] at hc
  · simp [hn] at hc
    exact hc

private def massFn (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc + a (t + 1)) n

private theorem massFn_eq (n : Nat) :
    massFn n = Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc + a (t + 1)) n :=
  rfl

private theorem mass_eq_foldl (n : ℕ) :
    massFn n = ((List.range' 1 n).map a).foldl (fun acc u => acc + u) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : massFn (n + 1) = massFn n + a (n + 1) := rfl
    rw [hm, ih, ← List.range'_append (s := 1) (m := n) (n := 1),
      List.map_append, List.foldl_append, List.range'_one, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    congr 2
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem prove_H2 : OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1.H2
  dsimp only
  rw [← massFn_eq (6 * 2 ^ 5 - 1)]
  let s : ℕ → ℕ := fun n => ∑ j ∈ range n, a j
  have suc : ∀ i, s (i + 1) = s i + a i := sum_range_succ a
  let Window (b n c : ℕ) (xs : List ℕ) : Prop :=
    (∀ i, 0 < i → i < b → 2 * a i + s (i + 1) ≤ s b + c) ∧ (List.range' b n).map a = xs
  let xs0 := [1, 1, 2]
  have init1 : (List.range' 1 1).map a = [1] := by simp [List.range'_succ, a_one]
  have hw0 : Window 1 3 1 xs0 :=
    ⟨by intro i hi h; omega, at_one init1 rfl⟩
  let u2 := 1 :: sweepFn xs0 1
  have r2 : (List.range' 1 7).map a = u2 := at_one hw0.2 rfl
  let u3 := 1 :: sweepFn u2 1
  have r3 : (List.range' 1 15).map a = u3 := at_one r2 rfl
  let u4 := 1 :: sweepFn u3 1
  have r4 : (List.range' 1 31).map a = u4 := at_one r3 rfl
  let u5 := 1 :: sweepFn u4 1
  have r5 : (List.range' 1 63).map a = u5 := at_one r4 rfl
  let u6 := 1 :: sweepFn u5 1
  have r6 : (List.range' 1 127).map a = u6 := at_one r5 rfl
  let u7 := 1 :: sweepFn u6 1
  have r7 : (List.range' 1 255).map a = u7 := at_one r6 rfl
  have hcut : u7.take 191 = (List.range' 1 191).map a := by
    rw [← r7]
    exact cut_row 1 (by decide)
  have hsum_b : Nat.beq ((u7.take 191).foldl (fun acc u => acc + u) 0) 802 = true := by
    decide +kernel
  have hsum : (u7.take 191).foldl (fun acc u => acc + u) 0 = 802 :=
    (beq_iff_eq _ _).mp hsum_b
  have hmass : 802 ≤ massFn (6 * 2 ^ 5 - 1) := by
    rw [show 6 * 2 ^ 5 - 1 = 191 by decide, mass_eq_foldl 191, ← hcut, hsum]
  let xs1 := ((sweepFn xs0 1).drop 1).take 2
  have hw1 : Window 3 2 2 xs1 := row_step_bool suc hw0 (by decide) (by decide +kernel)
  let xs2 := ((sweepFn xs1 1).drop 0).take 4
  have hw2 : Window 6 4 2 xs2 := row_step_bool suc hw1 (by decide) (by decide +kernel)
  let xs3 := ((sweepFn xs2 1).drop 0).take 8
  have hw3 : Window 12 8 2 xs3 := row_step_bool suc hw2 (by decide) (by decide +kernel)
  let xs4 := ((sweepFn xs3 1).drop 0).take 16
  have hw4 : Window 24 16 2 xs4 := row_step_bool suc hw3 (by decide) (by decide +kernel)
  let xs5 := ((sweepFn xs4 1).drop 0).take 32
  have hw5 : Window 48 32 2 xs5 := row_step_bool suc hw4 (by decide) (by decide +kernel)
  let xs6 : List ℕ := [3, 4, 1, 3, 2, 1, 3, 4, 5, 9, 4, 5, 1, 4]
  have hw6 : Window 146 14 3 xs6 := row_step_bool suc hw5 (by decide) (by decide +kernel)
  let xs7 := ((sweepFn xs6 2).drop 0).take 28
  have hw7 : Window 292 28 4 xs7 := row_step_bool suc hw6 (by decide) (by decide +kernel)
  let xs8 := ((sweepFn xs7 1).drop 12).take 44
  have hw8 : Window 596 44 3 xs8 := row_step_bool suc hw7 (by decide) (by decide +kernel)
  let xs9 := ((sweepFn xs8 2).drop 23).take 64
  have hw9 : Window 1215 64 2 xs9 := row_step_bool suc hw8 (by decide) (by decide +kernel)
  let xs10 := ((sweepFn xs9 1).drop 102).take 26
  have hw10 : Window 2532 26 2 xs10 := row_step_bool suc hw9 (by decide) (by decide +kernel)
  let xs11 := ((sweepFn xs10 1).drop 0).take 52
  have hw11 : Window 5064 52 2 xs11 := row_step_bool suc hw10 (by decide) (by decide +kernel)
  let xs12 := ((sweepFn xs11 1).drop 52).take 51
  have hw12 : Window 10180 51 8 xs12 := row_step_bool suc hw11 (by decide) (by decide +kernel)
  let xs13 : List ℕ := [3, 4, 3, 1, 6, 7, 5, 2, 1, 1, 2, 3, 3, 6, 3, 3, 6, 9, 1, 8, 5, 3, 2]
  have hw13 : Window 20438 23 3 xs13 := row_step_bool suc hw12 (by decide) (by decide +kernel)
  let xs14 := ((sweepFn xs13 2).drop 0).take 46
  have hw14 : Window 40876 46 4 xs14 := row_step_bool suc hw13 (by decide) (by decide +kernel)
  let xs15 := ((sweepFn xs14 1).drop 16).take 74
  have hw15 : Window 81768 74 5 xs15 := row_step_bool suc hw14 (by decide) (by decide +kernel)
  let xs16 := ((sweepFn xs15 1).drop 36).take 110
  have hw16 : Window 163572 110 2 xs16 := row_step_bool suc hw15 (by decide) (by decide +kernel)
  let xs17 := ((sweepFn xs16 1).drop 120).take 98
  have hw17 : Window 327264 98 6 xs17 := row_step_bool suc hw16 (by decide) (by decide +kernel)
  let xs18 : List ℕ := [5, 6, 7, 13, 8, 5, 15, 20, 5, 15, 10, 5, 3, 2, 7, 9, 2, 7, 5, 2, 1, 1, 4, 5, 3, 2, 1, 1, 4, 5, 5, 10, 3, 7, 2, 5, 1, 4, 1, 3, 6, 9, 7, 2, 7, 9, 14, 23, 5, 18, 9, 9, 2, 7, 7, 14, 1, 13, 6, 7, 1, 6, 5, 1, 2, 3]
  have hw18 : Window 654656 66 3 xs18 := row_step_bool suc hw17 (by decide) (by decide +kernel)
  let xs19 := ((sweepFn xs18 2).drop 44).take 86
  have hw19 : Window 1309356 86 2 xs19 := row_step_bool suc hw18 (by decide) (by decide +kernel)
  let xs20 := ((sweepFn xs19 1).drop 22).take 148
  have hw20 : Window 2618734 148 4 xs20 := row_step_bool suc hw19 (by decide) (by decide +kernel)
  let xs21 := ((sweepFn xs20 1).drop 258).take 36
  have hw21 : Window 5237726 36 9 xs21 := row_step_bool suc hw20 (by decide) (by decide +kernel)
  let xs22 := ((sweepFn xs21 2).drop 69).take 1
  have hw22 : Window 10475521 1 16 xs22 := row_step_bool suc hw21 (by decide) (by decide +kernel)
  have h40921 : a 40921 = 3 := row_last_bool hw14.2 (by decide +kernel)
  have hb2 : a (81840 + 2) = 3 := by
    rw [show 81840 + 2 = 2 * 40921 by decide, a_even]
    exact h40921
  have hexit : a (81840 * 2 ^ 7 + 1) = 3 * 2 + 1 := row_last_bool hw22.2 (by decide +kernel)
  have hi0 : a (81840 * 2 ^ 0 + 1) = 3 := row_last_bool hw15.2 (by decide +kernel)
  have hi1 : a (81840 * 2 ^ 1 + 1) = 3 := row_last_bool hw16.2 (by decide +kernel)
  have hi2 : a (81840 * 2 ^ 2 + 1) = 3 := row_last_bool hw17.2 (by decide +kernel)
  have hi3 : a (81840 * 2 ^ 3 + 1) = 3 := row_last_bool hw18.2 (by decide +kernel)
  have hi4 : a (81840 * 2 ^ 4 + 1) = 3 := row_last_bool hw19.2 (by decide +kernel)
  have hi5 : a (81840 * 2 ^ 5 + 1) = 3 := row_last_bool hw20.2 (by decide +kernel)
  have hi6 : a (81840 * 2 ^ 6 + 1) = 3 := row_last_bool hw21.2 (by decide +kernel)
  refine ⟨81840, hb2, ?_, hexit, hmass⟩
  intro i hi
  interval_cases i
  · exact hi0
  · exact hi1
  · exact hi2
  · exact hi3
  · exact hi4
  · exact hi5
  · exact hi6

end OMA.P_OeisA109671_conjecture_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1.H2 :=
  OMA.P_OeisA109671_conjecture_R1_H2_R2_H1_R1_H2.prove_H2
