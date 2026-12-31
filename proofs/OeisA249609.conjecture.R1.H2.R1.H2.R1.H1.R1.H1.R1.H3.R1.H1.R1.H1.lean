import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + n % 2 := by
  have hh := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) :
    (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def word (ds : List (Bool × ℕ)) (w t : ℕ) : ℕ :=
  ds.foldr (fun s v => (((v <<< w) + (if s.1 then (1 <<< w) - 1 else 0)) <<< t) + s.2) 0

private def parity : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 2 n).count 1 % 2
  | j + 1, n =>
    let width := 8 * 2 ^ j
    let high := n >>> width
    parity j (high ^^^ (n - (high <<< width)))

private theorem parity_eq (j n : ℕ) : parity j n = (Nat.digits 2 n).count 1 % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    let w := 8 * 2 ^ j
    have splitLow : n - ((n >>> w) <<< w) = n % 2 ^ w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have h := Nat.mod_add_div n (2 ^ w)
      omega
    change parity j ((n >>> w) ^^^ (n - ((n >>> w) <<< w))) = _
    rw [splitLow, Nat.shiftRight_eq_div_pow, ih, xor_weight]
    have h := count_ones_append (n / 2 ^ w) w (n % 2 ^ w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def appendDigit (w t : ℕ) (s : Bool × ℕ) (n : ℕ) : ℕ :=
  (((n <<< w) + (if s.1 then (1 <<< w) - 1 else 0)) <<< t) + s.2

private theorem append_size (w t : ℕ) (s : Bool × ℕ) (hs : s.2 < 2 ^ t) :
    appendDigit w t s 0 < 2 ^ (w + t) := by
  let f := if s.1 then (1 <<< w) - 1 else 0
  have hf : f < 2 ^ w := by
    have hp := Nat.two_pow_pos w
    cases e : s.1 <;> simp [f, e, Nat.shiftLeft_eq]
  have h := Nat.mul_le_mul_right (2 ^ t) (Nat.succ_le_of_lt hf)
  rw [Nat.succ_mul] at h
  change ((0 <<< w) + f) <<< t + s.2 < _
  simp only [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add, pow_add]
  omega

private theorem append_split (w t : ℕ) (s : Bool × ℕ) (n : ℕ) :
    appendDigit w t s n = n * 2 ^ (w + t) + appendDigit w t s 0 := by
  simp only [appendDigit, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add, pow_add]
  ring

private def advance (w t d st : ℕ) (s : Bool × ℕ) : ℕ :=
  let v := appendDigit w t s (st / 2)
  2 * (v % d) + ((st % 2 + parity 17 (v / d)) % 2)

private def goodState (d st n : ℕ) : Prop :=
  st / 2 = n % d ∧ st % 2 = (Nat.digits 2 (n / d)).count 1 % 2

private theorem advance_good (w t d st n : ℕ) (hd : 0 < d) (s : Bool × ℕ)
    (hc : s.2 < 2 ^ t) (hg : goodState d st n) :
    goodState d (advance w t d st s) (appendDigit w t s n) := by
  obtain ⟨hr, hp⟩ := hg
  let B := 2 ^ (w + t)
  let c := appendDigit w t s 0
  let v := (n % d) * B + c
  have hv : v / d < B := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have e := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at e
    have small : c < B := append_size w t s hc
    dsimp only [v]
    rw [Nat.mul_comm B d]
    omega
  have splitNum : appendDigit w t s n = v + (n / d * B) * d := by
    rw [append_split]
    change n * B + c = ((n % d) * B + c) + (n / d * B) * d
    conv_lhs => rw [← Nat.mod_add_div n d]
    ring
  have key : appendDigit w t s (st / 2) = v := by rw [hr, append_split]
  have remEq : (appendDigit w t s n) % d = v % d := by rw [splitNum, Nat.add_mul_mod_self_right]
  have quotEq : (appendDigit w t s n) / d = n / d * B + v / d := by
    rw [splitNum, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  have digits := count_ones_append (n / d) (w + t) (v / d) hv
  simp only [goodState, advance, key, remEq, quotEq, parity_eq, B, digits] at *
  omega

private def follows (w t d : ℕ) : List (Bool × ℕ) → List ℕ → ℕ → Bool
  | [], [], st => st % 2 == 0
  | s :: xs, y :: ys, st => (advance w t d st s == y) && follows w t d xs ys y
  | _, _, _ => false

private theorem follows_sound (w t d : ℕ) (hd : 0 < d) (xs : List (Bool × ℕ)) (ys : List ℕ)
    (st n : ℕ) (hg : goodState d st n) (hc : ∀ s ∈ xs, s.2 < 2 ^ t)
    (ok : follows w t d xs ys st = true) :
    (Nat.digits 2 ((xs.foldl (fun m s => appendDigit w t s m) n) / d)).count 1 % 2 = 0 := by
  induction xs generalizing ys st n with
  | nil =>
    cases ys with
    | nil =>
      have he : st % 2 = 0 := by simpa [follows] using ok
      exact hg.2.symm.trans he
    | cons => simp [follows] at ok
  | cons s xs ih =>
    cases ys with
    | nil => simp [follows] at ok
    | cons y ys =>
      simp only [follows, Bool.and_eq_true, beq_iff_eq] at ok
      have h := advance_good w t d st n hd s (hc _ List.mem_cons_self) hg
      rw [ok.1] at h
      exact ih ys y _ h (fun a ha => hc a (List.mem_cons_of_mem _ ha)) ok.2

private theorem digit_certificate (ds : List (Bool × ℕ)) (w t d : ℕ) (hd : 0 < d)
    (hc : ∀ s ∈ ds, s.2 < 2 ^ t) (ys : List ℕ) (ok : follows w t d ds.reverse ys 0 = true) :
    (Nat.digits 2 (word ds w t / d)).count 1 % 2 = 0 := by
  have h := follows_sound w t d hd ds.reverse ys 0 0 (by simp [goodState]) (by simpa using hc) ok
  simpa only [List.foldl_reverse, word, appendDigit] using h

private def ds21 : List (Bool × ℕ) :=
  [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232),
   (false, 13803759753640703999), (true, 24022556902268114432),
   (false, 8037811822645051775), (true, 33293508629471496032),
   (false, 1206647803780373359), (true, 36582154504257712592),
   (false, 63030812099294895), (true, 36883345847553591782),
   (false, 1307535010540394), (true, 36893352562236203702),
   (false, 11310276995380), (true, 36893487391307918732),
   (false, 40171771629), (true, 36893488145746822412),
   (false, 53327945), (true, 36893488147417846382),
   (false, 20614), (true, 36893488147419103022), (false, 0)]

private lemma step_low (v x B c : ℕ) :
    (((v * x + 0) * B + c : ℕ) : ℤ) = (v : ℤ) * ((x : ℤ) * B) + c := by
  push_cast; ring

private lemma step_high (v x B c : ℕ) (hx : 0 < x) :
    (((v * x + (x - 1)) * B + c : ℕ) : ℤ) = (v : ℤ) * ((x : ℤ) * B) + ((x : ℤ) * B - B + c) := by
  have hx1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := Nat.cast_sub hx
  push_cast [hx1]; ring

private lemma desc21_cast (n : ℕ) (hn : 20 ≤ n) :
    ((n.descFactorial 21 : ℕ) : ℤ) =
      (n : ℤ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) *
      (n - 7) * (n - 8) * (n - 9) * (n - 10) * (n - 11) * (n - 12) * (n - 13) *
      (n - 14) * (n - 15) * (n - 16) * (n - 17) * (n - 18) * (n - 19) * (n - 20) := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one, Nat.sub_zero]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega),
    Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_sub (show 8 ≤ n by omega),
    Nat.cast_sub (show 9 ≤ n by omega), Nat.cast_sub (show 10 ≤ n by omega),
    Nat.cast_sub (show 11 ≤ n by omega), Nat.cast_sub (show 12 ≤ n by omega),
    Nat.cast_sub (show 13 ≤ n by omega), Nat.cast_sub (show 14 ≤ n by omega),
    Nat.cast_sub (show 15 ≤ n by omega), Nat.cast_sub (show 16 ≤ n by omega),
    Nat.cast_sub (show 17 ≤ n by omega), Nat.cast_sub (show 18 ≤ n by omega),
    Nat.cast_sub (show 19 ≤ n by omega), Nat.cast_sub (show 20 ≤ n by omega)]
  ring

set_option maxRecDepth 20000 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 36893488147419103232) :
    ds21.foldr (fun s v => (v * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (v c : ℕ) := (v * x + 0) * B + c
  let high (v c : ℕ) := (v * x + (x - 1)) * B + c
  calc
    _ = low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 36893488147419103022) 20614) 36893488147417846382) 53327945) 36893488145746822412) 40171771629) 36893487391307918732) 11310276995380) 36893352562236203702) 1307535010540394) 36883345847553591782) 63030812099294895) 36582154504257712592) 1206647803780373359) 33293508629471496032) 8037811822645051775) 24022556902268114432) 13803759753640703999) 28140540110657503232) 2432902008176640000) 0 := rfl
    _ = _ := by
      apply Int.ofNat_inj.mp
      have hX : 20 ≤ x * B := by rw [hB]; omega
      rw [desc21_cast (x * B) hX, Nat.cast_mul]
      simp only [low, high]
      simp only [step_low, step_high _ _ _ _ hx]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      generalize ((x : ℤ) * (B : ℤ)) = X
      rw [hB]
      ring

private theorem assemble21 (w : ℕ) : word ds21 w 65 = (2 ^ (w + 65)).descFactorial 21 := by
  rw [pow_add]
  simpa only [word, ds21, Nat.shiftLeft_eq, Nat.one_mul] using
    falling21 (2 ^ w) (2 ^ 65) (Nat.two_pow_pos _) rfl

private theorem parity21_774569 :
    (Nat.digits 2 (word ds21 774504 65 / 194896477400625)).count 1 % 2 = 0 := by
  apply digit_certificate ds21 774504 65 194896477400625 (by decide) (by decide)
    [0, 160451779506755, 125213490057827, 315488753287837, 350648750823622,
     189912804811399, 36473797470384, 16838911645583, 316806007173394,
     6502798301143, 364191438660893, 256187136433878, 331808488652677,
     244003352514707, 276327555808390, 215201971436455, 290128011911548,
     321638434753500, 117229203314998, 352669816248750, 0, 0]
  decide +kernel

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro q hq hmem
  have hqmod : q % 9450 = q := Nat.mod_eq_of_lt (by omega)
  rw [hqmod] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hq239 : q = 239 := by omega
  subst hq239
  refine ⟨21, List.mem_range'_1.mpr ⟨by decide, ?_⟩, ?_⟩
  · have hpow : 2 ^ 5 ≤ 2 ^ (3240 * 239 + 209) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · have hfac : (21 : ℕ).factorial = 194896477400625 * 2 ^ 18 := by decide
    have hexp : 774504 + 65 = 3240 * 239 + 209 := by decide
    have hpar := parity21_774569
    rw [assemble21, hexp, Nat.descFactorial_eq_factorial_mul_choose, hfac, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 194896477400625)] at hpar
    have hscale := count_ones_append ((2 ^ (3240 * 239 + 209)).choose 21) 18 0 (by positivity)
    rw [Nat.mul_comm, Nat.add_zero] at hscale
    have h0 : (Nat.digits 2 0).count 1 = 0 := rfl
    rw [hscale, h0, Nat.add_zero] at hpar
    exact beq_iff_eq.mpr hpar
