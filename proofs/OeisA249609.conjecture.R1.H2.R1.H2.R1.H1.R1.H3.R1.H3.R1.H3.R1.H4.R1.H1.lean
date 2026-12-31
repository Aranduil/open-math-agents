import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and periodic column lemma
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/38c6bf9c1ee9694505f903e330ea02031188585c/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H4.R1.lean

/-!
# Even binary weights for residual Pascal rows

For i ≤ 300 the residue filter leaves 21 rows, with exponents from
18166145 through 1745021345. We prove the result for each entire
progression using columns 25 through 28. At most 28! bounds the sum
of absolute coefficients of each falling factorial. Thus 192 low bits
suffice after a borrow. The high runs are checked by division in blocks
of 2^22 bits and XOR folding. Each run has a separately verified
remainder and parity, keeping memory bounded. Finally periodic_column
lifts the checks to all translates by a common period.
-/

namespace PolarRows

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private def run (d a w : ℕ) : ℕ × ℕ := state d (a * 2 ^ w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2 ^ w)
    (hs : state d n = (r, p)) :
    state d (n * 2 ^ w + c) = ((r * 2 ^ w + c) % d, (p + wt ((r * 2 ^ w + c) / d)) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : wt (n / d) % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n / d * 2 ^ w)]
  have h := count_ones_append (n / d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b, p)) (k : run d b u = (c, q)) :
    run d a (w + u) = (c, (p + q) % 2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : wt ((b * 2 ^ u) / d) % 2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by
  simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n =>
    let k := 1 <<< j
    folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2 ^ (2 ^ j)) (2 ^ j) (n % 2 ^ (2 ^ j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def blocks22 (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 22 x)
  | j + 1, a, x =>
    let v := a * m
    blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]
      conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by
      simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj
    have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]
    congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / exp22) a 0
    let n := s.1 <<< (e % exp22)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22

private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by
  unfold twoPow22
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]
  unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 192 + s.2) 0

private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 192) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 192 + c) = (s, t)) :
    state d (word w ((b, c) :: xs)) = (s, (p + v + t) % 2) := by
  let B := 2 ^ w
  let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 192 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 192 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 192 + c) = _
  rw [h2, hs]
  congr 1
  omega


private abbrev Record := ℕ × ℕ × ℕ × ℕ × ℕ

private def Valid (o : Record) : Prop :=
  run o.1 o.2.1 o.2.2.1 = o.2.2.2

private def verify (o : Record) : Bool :=
  let d := o.1
  decide (0 < d) && decide (o.2.1 < d) &&
    decide (checkSegQM d (twoPow22 / d) (twoPow22 % d) o.2.1 o.2.2.1 = o.2.2.2)

private theorem verified {o : Record} (h : verify o = true) : Valid o := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact segmentQM h.1.1 h.1.2 h.2

private abbrev StepRef := ℕ

private def checkArc (orbs : List Record) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else if h : ref < orbs.length then
    let o := orbs[ref]
    if o.1 = d ∧ o.2.1 = a ∧ o.2.2.1 = w then some o.2.2.2 else none
  else none

private theorem checkArc_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) :
    run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha : a = 0
  · rw [if_pos ha] at h
    rw [ha, zeroRun]
    exact Option.some.inj h
  rw [if_neg ha] at h
  split at h
  · rename_i hr
    dsimp only at h
    split at h
    · rename_i he
      have ok := horbs orbs[ref] (List.getElem_mem hr)
      unfold Valid at ok
      rw [he.1, he.2.1, he.2.2, Option.some.inj h] at ok
      exact ok
    · cases h
  · cases h

private def checkStep (orbs : List Record) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) :
    Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 192) then
      let n := (z - b.toNat) * 2 ^ 192 + c
      some (n % d, (v + folded 8 (n / d)) % 2)
    else none

private theorem checkStep_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef}
    (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 192 ∧
      state d ((z - b.toNat) * 2 ^ 192 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩
    rw [harc] at h
    dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 192)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 192 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 8 (((z - b.toNat) * 2 ^ 192 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 192 + c) / d) % 2,
        checkArc_sound horbs harc, hcond.1, hcond.2, Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 8]
      exact hs2
    · rw [if_neg hcond] at h; cases h

private def checkSteps (orbs : List Record) (d w : ℕ) :
    List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) =>
      match checkStep orbs d w r b c ref with
      | none => none
      | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none

private theorem checkSteps_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ},
      checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by
    simp only [checkSteps, Option.some.injEq] at h
    rw [← h]
    simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩
      rw [hrec] at h
      dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩
        rw [hst] at h
        dsimp only at h
        injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq
        have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq
        subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast
        rw [hrw, ← hp, ← hvt]
        congr 1
        omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

private lemma valid_cons {o : Record} {os : List Record}
    (ho : Valid o) (hos : ∀ x ∈ os, Valid x) : ∀ x ∈ o :: os, Valid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private lemma valid_empty : ∀ x ∈ ([] : List Record), Valid x := fun _ h => nomatch h

private def twoPowMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | j + 1, w =>
    let x := twoPowMod d j (w / 2)
    (x * x * (if w % 2 = 0 then 1 else 2)) % d

private theorem twoPowMod_eq (d j w : ℕ) (hw : w < 2 ^ j) :
    twoPowMod d j w = 2 ^ w % d := by
  induction j generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w; rfl
  | succ j ih =>
    have hhalf : w / 2 < 2 ^ j := by rw [pow_succ] at hw; omega
    have hexp : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w / 2) * (if w % 2 = 0 then 1 else 2) := by
      conv_lhs => rw [show w = w / 2 + w / 2 + w % 2 by omega, pow_add, pow_add]
      rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h | h <;> simp [h]
    change (twoPowMod d j (w / 2) * twoPowMod d j (w / 2) *
      (if w % 2 = 0 then 1 else 2)) % d = _
    rw [ih _ hhalf, hexp]
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)

-- The coefficient lists start at the constant term. At each step the old
-- coefficient moves up one degree and also contributes at its old degree.
private def fallEval (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + X * fallEval X as

private def fallNext (j : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, a :: as => (c - j * a) :: fallNext j a as

private def fallCoeffs : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => fallNext (j : ℤ) 0 (fallCoeffs j)

private lemma fallNext_eval (X j c : ℤ) (as : List ℤ) :
    fallEval X (fallNext j c as) = c + (X - j) * fallEval X as := by
  induction as generalizing c with
  | nil => simp [fallNext, fallEval]
  | cons a as ih =>
    simp only [fallNext, fallEval, ih]
    ring

private lemma fallCoeffs_eval (n k : ℕ) (hk : k ≤ n) :
    fallEval (n : ℤ) (fallCoeffs k) = (n.descFactorial k : ℤ) := by
  induction k with
  | zero =>
    change fallEval (n : ℤ) (fallCoeffs 0) = ((1 : ℕ) : ℤ)
    simp [fallCoeffs, fallEval]
  | succ k ih =>
    have hkn : k ≤ n := by omega
    change fallEval (n : ℤ) (fallCoeffs (k + 1)) =
      (((n - k) * n.descFactorial k : ℕ) : ℤ)
    rw [fallCoeffs, fallNext_eval, zero_add, ih hkn, Nat.cast_mul, Nat.cast_sub hkn]

-- A block that borrows from the next coefficient has a full run of ones.
-- Restore the incoming borrow and remove the outgoing one. A final borrow
-- contributes a leading 1 even if the last stored block is negative.
private def fallDecode : ℤ → List (Bool × ℕ) → List ℤ
  | p, [] => if p = 0 then [] else [p]
  | p, (b, c) :: xs =>
    ((c : ℤ) + p - (b.toNat : ℤ) * ((2 ^ 192 : ℕ) : ℤ)) ::
      fallDecode (b.toNat : ℤ) xs

private lemma fallDecode_eval (w : ℕ) (p : ℤ) (xs : List (Bool × ℕ)) :
    fallEval ((2 ^ w * 2 ^ 192 : ℕ) : ℤ) (fallDecode p xs) = (word w xs : ℤ) + p := by
  induction xs generalizing p with
  | nil => by_cases h : p = 0 <;> simp [h, fallDecode, fallEval, word]
  | cons s xs ih =>
    rcases s with ⟨b, c⟩
    have pad : ((if b then 2 ^ w - 1 else 0 : ℕ) : ℤ) =
        (b.toNat : ℤ) * (((2 ^ w : ℕ) : ℤ) - 1) := by
      cases b <;> simp [Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ w from Nat.two_pow_pos w)]
    rw [fallDecode, fallEval, ih]
    change _ = ((((word w xs * 2 ^ w + (if b then 2 ^ w - 1 else 0)) * 2 ^ 192 + c : ℕ) : ℤ) + p)
    simp only [Nat.cast_add, Nat.cast_mul, pad]
    ring

private theorem expandCol (w k : ℕ) (xs : List (Bool × ℕ)) (hk : k ≤ 2 ^ 192)
    (h : fallDecode 0 xs = fallCoeffs k) :
    word w xs = (2 ^ (w + 192)).descFactorial k := by
  have hkn : k ≤ (2 : ℕ) ^ w * 2 ^ 192 :=
    hk.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w))
  have e := fallDecode_eval w 0 xs
  rw [h, fallCoeffs_eval _ _ hkn, add_zero] at e
  rw [pow_add]
  exact_mod_cast e.symm


/-- The column and the step are fixed for the whole progression. -/
def Covered (i p : ℕ) : Prop :=
  ∃ k : ℕ, 25 ≤ k ∧ k ≤ 28 ∧ 0 < p ∧ 3465 ∣ p ∧ p ∣ 212837625 ∧
    ∀ t : ℕ, OeisA249609.isEvil ((2 ^ (5918945 + 6123600 * (i + p*t))).choose k) = true

private def spec25 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 620448401733239439360000),
   (true, 6277101735386680763835789423207664073315139045745468112896),
   (false, 3925495373278097719295999),
   (true, 6277101735386680763835789423207662479540946305800916381696),
   (false, 2677503356427960382362623),
   (true, 6277101735386680763835789423207665092388263865278176752896),
   (false, 496910165055549644836799),
   (true, 6277101735386680763835789423207666270200449916801385224896),
   (false, 34218695959407148992879),
   (true, 6277101735386680763835789423207666409593979264795887662896),
   (false, 1014945527825214637299),
   (true, 6277101735386680763835789423207666415971584515727278639396),
   (false, 13990945200239106864),
   (true, 6277101735386680763835789423207666416101109244394964297896),
   (false, 92446911376173549),
   (true, 6277101735386680763835789423207666416102349743877712648396),
   (false, 290886679867134),
   (true, 6277101735386680763835789423207666416102355432272809532896),
   (false, 414908513799),
   (true, 6277101735386680763835789423207666416102355444452757670396),
   (false, 238810494),
   (true, 6277101735386680763835789423207666416102355444464030717896),
   (false, 42549),
   (true, 6277101735386680763835789423207666416102355444464034512596),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand25 (w : ℕ) :
    word w spec25 = (2 ^ (w + 192)).descFactorial 25 :=
  expandCol w 25 spec25 (by decide) (by decide +kernel)

private theorem period25 : 2 ^ 265228425000 ≡ 1 [MOD 3698160658676859375] := by
  change 2 ^ 265228425000 % 3698160658676859375 = 1 % 3698160658676859375
  rw [← twoPowMod_eq _ 51 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col25 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 3698160658676859375 (5918945 + 6123600*i - 192) spec25 refs = some (0, 0)) :
    Covered i 86625 := by
  have hs := checkSteps_sound ok (by decide : 0 < 3698160658676859375) hc
  have hp : wt (word (5918945 + 6123600*i - 192) spec25 / 3698160658676859375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand25, Nat.sub_add_cancel (show 192 ≤ 5918945 + 6123600*i by omega)] at hp
  refine ⟨25, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 265228425000) (d := 3698160658676859375) (z := 22)
    (ds := spec25) (by omega) (by decide) period25 (by decide +kernel) expand25 (by decide)).2
  rw [show (5918945 + 6123600 * (i + 86625 * t) - 192) % (265228425000 + 265228425000) + 192 =
      5918945 + 6123600 * i by omega]
  exact hp

private def spec26 : List (Bool × ℕ) :=
  [(false, 0),
   (true, 6277101735386680763835789423207650904892312113478050512896),
   (false, 59190128811701203599359999),
   (true, 6277101735386680763835789423207565935930807093302485712896),
   (false, 102339530601744675672575999),
   (true, 6277101735386680763835789423207595541957035606791357316096),
   (false, 35770355645907606826362623),
   (true, 6277101735386680763835789423207652669634137476537055832896),
   (false, 4144457803247115877036799),
   (true, 6277101735386680763835789423207665414733050931622660402896),
   (false, 196928100451110820242879),
   (true, 6277101735386680763835789423207666384220341069165521730396),
   (false, 4284218746244111474799),
   (true, 6277101735386680763835789423207666415621810885721300967771),
   (false, 45145946926994481864),
   (true, 6277101735386680763835789423207666416098798071610559959146),
   (false, 234961569422786049),
   (true, 6277101735386680763835789423207666416102342471710715970021),
   (false, 595667304367134),
   (true, 6277101735386680763835789423207666416102355421900096687896),
   (false, 696829576299),
   (true, 6277101735386680763835789423207666416102355444446787408021),
   (false, 333685494),
   (true, 6277101735386680763835789423207666416102355444464029654146),
   (false, 50049),
   (true, 6277101735386680763835789423207666416102355444464034512571),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand26 (w : ℕ) :
    word w spec26 = (2 ^ (w + 192)).descFactorial 26 :=
  expandCol w 26 spec26 (by decide) (by decide +kernel)

private theorem period26 : 2 ^ 3447969525000 ≡ 1 [MOD 48076088562799171875] := by
  change 2 ^ 3447969525000 % 48076088562799171875 = 1 % 48076088562799171875
  rw [← twoPowMod_eq _ 51 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col26 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 48076088562799171875 (5918945 + 6123600*i - 192) spec26 refs = some (0, 0)) :
    Covered i 1126125 := by
  have hs := checkSteps_sound ok (by decide : 0 < 48076088562799171875) hc
  have hp : wt (word (5918945 + 6123600*i - 192) spec26 / 48076088562799171875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand26, Nat.sub_add_cancel (show 192 ≤ 5918945 + 6123600*i by omega)] at hp
  refine ⟨26, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 3447969525000) (d := 48076088562799171875) (z := 23)
    (ds := spec26) (by omega) (by decide) period26 (by decide +kernel) expand26 (by decide)).2
  rw [show (5918945 + 6123600 * (i + 1126125 * t) - 192) % (3447969525000 + 3447969525000) + 192 =
      5918945 + 6123600 * i by omega]
  exact hp

private def spec27 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 403291461126605635584000000),
   (true, 6277101735386680763835789423206111961543207882184467152896),
   (false, 2671674589068831403868159999),
   (true, 6277101735386680763835789423204905108135161731734998736896),
   (false, 1945067308917524165279692799),
   (true, 6277101735386680763835789423206665512710242009013871887872),
   (false, 393178529313073708272042623),
   (true, 6277101735386680763835789423207544913731253051524252876096),
   (false, 30180059720580991603896799),
   (true, 6277101735386680763835789423207660294602439202741334088016),
   (false, 1025860474208872152587879),
   (true, 6277101735386680763835789423207666272830653666818623385596),
   (false, 16778377273555183648049),
   (true, 6277101735386680763835789423207666414448016265619444439281),
   (false, 137637641117332879364),
   (true, 6277101735386680763835789423207666416092689070805567521846),
   (false, 572253155704900799),
   (true, 6277101735386680763835789423207666416102326984360802424511),
   (false, 1182329687817134),
   (true, 6277101735386680763835789423207666416102355403782527704096),
   (false, 1145254303049),
   (true, 6277101735386680763835789423207666416102355444438111585151),
   (false, 460012994),
   (true, 6277101735386680763835789423207666416102355444464028352846),
   (false, 58499),
   (true, 6277101735386680763835789423207666416102355444464034512545),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand27 (w : ℕ) :
    word w spec27 = (2 ^ (w + 192)).descFactorial 27 :=
  expandCol w 27 spec27 (by decide) (by decide +kernel)

private theorem period27 : 2 ^ 93095177175000 ≡ 1 [MOD 1298054391195577640625] := by
  change 2 ^ 93095177175000 % 1298054391195577640625 = 1 % 1298054391195577640625
  rw [← twoPowMod_eq _ 51 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col27 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 1298054391195577640625 (5918945 + 6123600*i - 192) spec27 refs = some (0, 0)) :
    Covered i 30405375 := by
  have hs := checkSteps_sound ok (by decide : 0 < 1298054391195577640625) hc
  have hp : wt (word (5918945 + 6123600*i - 192) spec27 / 1298054391195577640625) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand27, Nat.sub_add_cancel (show 192 ≤ 5918945 + 6123600*i by omega)] at hp
  refine ⟨27, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 93095177175000) (d := 1298054391195577640625) (z := 23)
    (ds := spec27) (by omega) (by decide) period27 (by decide +kernel) expand27 (by decide)).2
  rw [show (5918945 + 6123600 * (i + 30405375 * t) - 192) % (93095177175000 + 93095177175000) + 192 =
      5918945 + 6123600 * i by omega]
  exact hp

private def spec28 : List (Bool × ℕ) :=
  [(false, 0),
   (true, 6277101735386680763835789423196777546651937092303266512896),
   (false, 42373564558110787183902719999),
   (true, 6277101735386680763835789423133976747638349434280026832896),
   (false, 77226989703299075087834111999),
   (true, 6277101735386680763835789423152388290794388579272447031296),
   (false, 28969458895980281319670568447),
   (true, 6277101735386680763835789423196049692418789018890526737024),
   (false, 3673742549077683082376236223),
   (true, 6277101735386680763835789423206730052118797364750947662496),
   (false, 195460557459107504515368559),
   (true, 6277101735386680763835789423207632596369635563193214215256),
   (false, 4894196422205298253024979),
   (true, 6277101735386680763835789423207665819814467280828664888246),
   (false, 61445535102359115635654),
   (true, 6277101735386680763835789423207666410731799955451456696426),
   (false, 398629729895941637714),
   (true, 6277101735386680763835789423207666416077238235601535200246),
   (false, 1340675942971287194),
   (true, 6277101735386680763835789423207666416102295061459231361866),
   (false, 2280730371654734),
   (true, 6277101735386680763835789423207666416102355372860661521746),
   (false, 1845173352164),
   (true, 6277101735386680763835789423207666416102355444425691234286),
   (false, 626334344),
   (true, 6277101735386680763835789423207666416102355444464026773346),
   (false, 67976),
   (true, 6277101735386680763835789423207666416102355444464034512518),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand28 (w : ℕ) :
    word w spec28 = (2 ^ (w + 192)).descFactorial 28 :=
  expandCol w 28 spec28 (by decide) (by decide +kernel)

private theorem period28 : 2 ^ 651666240225000 ≡ 1 [MOD 9086380738369043484375] := by
  change 2 ^ 651666240225000 % 9086380738369043484375 = 1 % 9086380738369043484375
  rw [← twoPowMod_eq _ 51 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col28 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 9086380738369043484375 (5918945 + 6123600*i - 192) spec28 refs = some (0, 0)) :
    Covered i 212837625 := by
  have hs := checkSteps_sound ok (by decide : 0 < 9086380738369043484375) hc
  have hp : wt (word (5918945 + 6123600*i - 192) spec28 / 9086380738369043484375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand28, Nat.sub_add_cancel (show 192 ≤ 5918945 + 6123600*i by omega)] at hp
  refine ⟨28, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 651666240225000) (d := 9086380738369043484375) (z := 25)
    (ds := spec28) (by omega) (by decide) period28 (by decide +kernel) expand28 (by decide)).2
  rw [show (5918945 + 6123600 * (i + 212837625 * t) - 192) % (651666240225000 + 651666240225000) + 192 =
      5918945 + 6123600 * i by omega]
  exact hp


private def data2_0 : Record := (48076088562799171875, 1, 18165953, 5055761274489988367, 1)

set_option maxRecDepth 4096 in
private def data2_0_cert : {o : Record // Valid o} :=
  ⟨data2_0, verified (by decide +kernel)⟩

private def data2_1 : Record := (48076088562799171875, 15424041234923746132, 18165953, 720767594651949569, 1)

set_option maxRecDepth 4096 in
private def data2_1_cert : {o : Record // Valid o} :=
  ⟨data2_1, verified (by decide +kernel)⟩

private def data2_2 : Record := (48076088562799171875, 349648187918394999, 18165953, 20963327032887445383, 1)

set_option maxRecDepth 4096 in
private def data2_2_cert : {o : Record // Valid o} :=
  ⟨data2_2, verified (by decide +kernel)⟩

private def data2_3 : Record := (48076088562799171875, 33901640100519737918, 18165953, 23234591872232299906, 1)

set_option maxRecDepth 4096 in
private def data2_3_cert : {o : Record // Valid o} :=
  ⟨data2_3, verified (by decide +kernel)⟩

private def data2_4 : Record := (48076088562799171875, 25791849860423257646, 18165953, 9771427426522179082, 0)

set_option maxRecDepth 4096 in
private def data2_4_cert : {o : Record // Valid o} :=
  ⟨data2_4, verified (by decide +kernel)⟩

private def data2_5 : Record := (48076088562799171875, 22267610324740133472, 18165953, 33480644312454679599, 1)

set_option maxRecDepth 4096 in
private def data2_5_cert : {o : Record // Valid o} :=
  ⟨data2_5, verified (by decide +kernel)⟩

private def data2_6 : Record := (48076088562799171875, 10873102294662575629, 18165953, 32706638864519629718, 0)

set_option maxRecDepth 4096 in
private def data2_6_cert : {o : Record // Valid o} :=
  ⟨data2_6, verified (by decide +kernel)⟩

private def data2_7 : Record := (48076088562799171875, 6193477934800893328, 18165953, 18090169897687634126, 1)

set_option maxRecDepth 4096 in
private def data2_7_cert : {o : Record // Valid o} :=
  ⟨data2_7, verified (by decide +kernel)⟩

private def data2_8 : Record := (48076088562799171875, 7205075468494134156, 18165953, 33746323194421066377, 0)

set_option maxRecDepth 4096 in
private def data2_8_cert : {o : Record // Valid o} :=
  ⟨data2_8, verified (by decide +kernel)⟩

private def data2_9 : Record := (48076088562799171875, 40432555968760001792, 18165953, 47391384292091075539, 0)

set_option maxRecDepth 4096 in
private def data2_9_cert : {o : Record // Valid o} :=
  ⟨data2_9, verified (by decide +kernel)⟩

private def data2_10 : Record := (48076088562799171875, 28583990520846061994, 18165953, 39551029867779073798, 1)

set_option maxRecDepth 4096 in
private def data2_10_cert : {o : Record // Valid o} :=
  ⟨data2_10, verified (by decide +kernel)⟩

private def data2_11 : Record := (48076088562799171875, 31278881794893598383, 18165953, 27326252261105151186, 0)

set_option maxRecDepth 4096 in
private def data2_11_cert : {o : Record // Valid o} :=
  ⟨data2_11, verified (by decide +kernel)⟩

private def data2_12 : Record := (48076088562799171875, 39313180179910301521, 18165953, 17570503304818171832, 1)

set_option maxRecDepth 4096 in
private def data2_12_cert : {o : Record // Valid o} :=
  ⟨data2_12, verified (by decide +kernel)⟩

private def data2_13 : Record := (48076088562799171875, 44961618959001134722, 18165953, 19535453894388997724, 0)

set_option maxRecDepth 4096 in
private def data2_13_cert : {o : Record // Valid o} :=
  ⟨data2_13, verified (by decide +kernel)⟩

private def data2_14 : Record := (48076088562799171875, 36685180037363748504, 18165953, 22110453104679699843, 0)

set_option maxRecDepth 4096 in
private def data2_14_cert : {o : Record // Valid o} :=
  ⟨data2_14, verified (by decide +kernel)⟩

private def data2_15 : Record := (48076088562799171875, 8450884920434549078, 18165953, 48002834489281841251, 0)

set_option maxRecDepth 4096 in
private def data2_15_cert : {o : Record // Valid o} :=
  ⟨data2_15, verified (by decide +kernel)⟩

private def data2_16 : Record := (48076088562799171875, 5062734164489687651, 18165953, 35628815714482196542, 1)

set_option maxRecDepth 4096 in
private def data2_16_cert : {o : Record // Valid o} :=
  ⟨data2_16, verified (by decide +kernel)⟩

private def data2_17 : Record := (48076088562799171875, 18908329878855042507, 18165953, 22363664976810234819, 1)

set_option maxRecDepth 4096 in
private def data2_17_cert : {o : Record // Valid o} :=
  ⟨data2_17, verified (by decide +kernel)⟩

private def data2_18 : Record := (48076088562799171875, 12698761347673793874, 18165953, 18454510280127941883, 0)

set_option maxRecDepth 4096 in
private def data2_18_cert : {o : Record // Valid o} :=
  ⟨data2_18, verified (by decide +kernel)⟩

private def data2_19 : Record := (48076088562799171875, 12259618045041608793, 18165953, 44607051203114364156, 1)

set_option maxRecDepth 4096 in
private def data2_19_cert : {o : Record // Valid o} :=
  ⟨data2_19, verified (by decide +kernel)⟩

private def data2_20 : Record := (48076088562799171875, 41603862229120080900, 18165953, 40229931327113405925, 0)

set_option maxRecDepth 4096 in
private def data2_20_cert : {o : Record // Valid o} :=
  ⟨data2_20, verified (by decide +kernel)⟩

private def data2_21 : Record := (48076088562799171875, 18831435128782924500, 18165953, 17144628437742775875, 0)

set_option maxRecDepth 4096 in
private def data2_21_cert : {o : Record // Valid o} :=
  ⟨data2_21, verified (by decide +kernel)⟩

private def data2_22 : Record := (48076088562799171875, 7110392233893322500, 18165953, 452673263870060625, 1)

set_option maxRecDepth 4096 in
private def data2_22_cert : {o : Record // Valid o} :=
  ⟨data2_22, verified (by decide +kernel)⟩

private def data2_23 : Record := (48076088562799171875, 38460139423181004375, 18165953, 9868706842348777500, 1)

set_option maxRecDepth 4096 in
private def data2_23_cert : {o : Record // Valid o} :=
  ⟨data2_23, verified (by decide +kernel)⟩

private def data2_24 : Record := (48076088562799171875, 22188963952061156250, 18165953, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data2_24_cert : {o : Record // Valid o} :=
  ⟨data2_24, verified (by decide +kernel)⟩

private def runs2 : List Record := [data2_0, data2_1, data2_2, data2_3, data2_4, data2_5, data2_6, data2_7, data2_8, data2_9, data2_10, data2_11, data2_12, data2_13, data2_14, data2_15, data2_16, data2_17, data2_18, data2_19, data2_20, data2_21, data2_22, data2_23, data2_24]

private lemma cert2 : ∀ o ∈ runs2, Valid o :=
  valid_cons (o := data2_0) data2_0_cert.property (
    valid_cons (o := data2_1) data2_1_cert.property (
    valid_cons (o := data2_2) data2_2_cert.property (
    valid_cons (o := data2_3) data2_3_cert.property (
    valid_cons (o := data2_4) data2_4_cert.property (
    valid_cons (o := data2_5) data2_5_cert.property (
    valid_cons (o := data2_6) data2_6_cert.property (
    valid_cons (o := data2_7) data2_7_cert.property (
    valid_cons (o := data2_8) data2_8_cert.property (
    valid_cons (o := data2_9) data2_9_cert.property (
    valid_cons (o := data2_10) data2_10_cert.property (
    valid_cons (o := data2_11) data2_11_cert.property (
    valid_cons (o := data2_12) data2_12_cert.property (
    valid_cons (o := data2_13) data2_13_cert.property (
    valid_cons (o := data2_14) data2_14_cert.property (
    valid_cons (o := data2_15) data2_15_cert.property (
    valid_cons (o := data2_16) data2_16_cert.property (
    valid_cons (o := data2_17) data2_17_cert.property (
    valid_cons (o := data2_18) data2_18_cert.property (
    valid_cons (o := data2_19) data2_19_cert.property (
    valid_cons (o := data2_20) data2_20_cert.property (
    valid_cons (o := data2_21) data2_21_cert.property (
    valid_cons (o := data2_22) data2_22_cert.property (
    valid_cons (o := data2_23) data2_23_cert.property (
    valid_cons (o := data2_24) data2_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row2 : Covered 2 1126125 :=
  col26 2 (by decide) runs2 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert2 (by decide +kernel)


private def data16_0 : Record := (3698160658676859375, 1, 103896353, 3128131168209860117, 1)

set_option maxRecDepth 4096 in
private def data16_0_cert : {o : Record // Valid o} :=
  ⟨data16_0, verified (by decide +kernel)⟩

private def data16_1 : Record := (3698160658676859375, 502857876821349782, 103896353, 1006228182720663244, 1)

set_option maxRecDepth 4096 in
private def data16_1_cert : {o : Record // Valid o} :=
  ⟨data16_1, verified (by decide +kernel)⟩

private def data16_2 : Record := (3698160658676859375, 548715909401143424, 103896353, 1144057827912639358, 0)

set_option maxRecDepth 4096 in
private def data16_2_cert : {o : Record // Valid o} :=
  ⟨data16_2, verified (by decide +kernel)⟩

private def data16_3 : Record := (3698160658676859375, 1164715109653990768, 103896353, 95882239018868606, 1)

set_option maxRecDepth 4096 in
private def data16_3_cert : {o : Record // Valid o} :=
  ⟨data16_3, verified (by decide +kernel)⟩

private def data16_4 : Record := (3698160658676859375, 67210143480462846, 103896353, 1860408712274837982, 1)

set_option maxRecDepth 4096 in
private def data16_4_cert : {o : Record // Valid o} :=
  ⟨data16_4, verified (by decide +kernel)⟩

private def data16_5 : Record := (3698160658676859375, 498894233295507747, 103896353, 3483587267687123274, 0)

set_option maxRecDepth 4096 in
private def data16_5_cert : {o : Record // Valid o} :=
  ⟨data16_5, verified (by decide +kernel)⟩

private def data16_6 : Record := (3698160658676859375, 2804071036343036554, 103896353, 3201270013168904318, 1)

set_option maxRecDepth 4096 in
private def data16_6_cert : {o : Record // Valid o} :=
  ⟨data16_6, verified (by decide +kernel)⟩

private def data16_7 : Record := (3698160658676859375, 3137365907557495553, 103896353, 3395449812792950326, 0)

set_option maxRecDepth 4096 in
private def data16_7_cert : {o : Record // Valid o} :=
  ⟨data16_7, verified (by decide +kernel)⟩

private def data16_8 : Record := (3698160658676859375, 1169959452431724356, 103896353, 612655810637034652, 0)

set_option maxRecDepth 4096 in
private def data16_8_cert : {o : Record // Valid o} :=
  ⟨data16_8, verified (by decide +kernel)⟩

private def data16_9 : Record := (3698160658676859375, 2288718131441273317, 103896353, 2856695485596676214, 0)

set_option maxRecDepth 4096 in
private def data16_9_cert : {o : Record // Valid o} :=
  ⟨data16_9, verified (by decide +kernel)⟩

private def data16_10 : Record := (3698160658676859375, 970003743632519919, 103896353, 3379363774569639273, 1)

set_option maxRecDepth 4096 in
private def data16_10_cert : {o : Record // Valid o} :=
  ⟨data16_10, verified (by decide +kernel)⟩

private def data16_11 : Record := (3698160658676859375, 788830550443333983, 103896353, 234023298966846636, 0)

set_option maxRecDepth 4096 in
private def data16_11_cert : {o : Record // Valid o} :=
  ⟨data16_11, verified (by decide +kernel)⟩

private def data16_12 : Record := (3698160658676859375, 2612544133081637221, 103896353, 1050686199566692982, 0)

set_option maxRecDepth 4096 in
private def data16_12_cert : {o : Record // Valid o} :=
  ⟨data16_12, verified (by decide +kernel)⟩

private def data16_13 : Record := (3698160658676859375, 561576566574525497, 103896353, 2627854893019028149, 0)

set_option maxRecDepth 4096 in
private def data16_13_cert : {o : Record // Valid o} :=
  ⟨data16_13, verified (by decide +kernel)⟩

private def data16_14 : Record := (3698160658676859375, 1618750610933771804, 103896353, 739747598587194193, 1)

set_option maxRecDepth 4096 in
private def data16_14_cert : {o : Record // Valid o} :=
  ⟨data16_14, verified (by decide +kernel)⟩

private def data16_15 : Record := (3698160658676859375, 1070616027151400428, 103896353, 2049469610070851951, 0)

set_option maxRecDepth 4096 in
private def data16_15_cert : {o : Record // Valid o} :=
  ⟨data16_15, verified (by decide +kernel)⟩

private def data16_16 : Record := (3698160658676859375, 1267340732075721726, 103896353, 2177501475723755067, 0)

set_option maxRecDepth 4096 in
private def data16_16_cert : {o : Record // Valid o} :=
  ⟨data16_16, verified (by decide +kernel)⟩

private def data16_17 : Record := (3698160658676859375, 1025503193152774782, 103896353, 1726260209978278869, 0)

set_option maxRecDepth 4096 in
private def data16_17_cert : {o : Record // Valid o} :=
  ⟨data16_17, verified (by decide +kernel)⟩

private def data16_18 : Record := (3698160658676859375, 1951468624229803299, 103896353, 576805894554907233, 0)

set_option maxRecDepth 4096 in
private def data16_18_cert : {o : Record // Valid o} :=
  ⟨data16_18, verified (by decide +kernel)⟩

private def data16_19 : Record := (3698160658676859375, 963413721949135518, 103896353, 5723833368773106, 0)

set_option maxRecDepth 4096 in
private def data16_19_cert : {o : Record // Valid o} :=
  ⟨data16_19, verified (by decide +kernel)⟩

private def data16_20 : Record := (3698160658676859375, 1069329230897243850, 103896353, 1403476505077764825, 0)

set_option maxRecDepth 4096 in
private def data16_20_cert : {o : Record // Valid o} :=
  ⟨data16_20, verified (by decide +kernel)⟩

private def data16_21 : Record := (3698160658676859375, 1113651818066473875, 103896353, 2094422253376115250, 1)

set_option maxRecDepth 4096 in
private def data16_21_cert : {o : Record // Valid o} :=
  ⟨data16_21, verified (by decide +kernel)⟩

private def data16_22 : Record := (3698160658676859375, 1945969237759325625, 103896353, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data16_22_cert : {o : Record // Valid o} :=
  ⟨data16_22, verified (by decide +kernel)⟩

private def data16_23 : Record := (3698160658676859375, 443779279041223125, 103896353, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data16_23_cert : {o : Record // Valid o} :=
  ⟨data16_23, verified (by decide +kernel)⟩

private def runs16 : List Record := [data16_0, data16_1, data16_2, data16_3, data16_4, data16_5, data16_6, data16_7, data16_8, data16_9, data16_10, data16_11, data16_12, data16_13, data16_14, data16_15, data16_16, data16_17, data16_18, data16_19, data16_20, data16_21, data16_22, data16_23]

private lemma cert16 : ∀ o ∈ runs16, Valid o :=
  valid_cons (o := data16_0) data16_0_cert.property (
    valid_cons (o := data16_1) data16_1_cert.property (
    valid_cons (o := data16_2) data16_2_cert.property (
    valid_cons (o := data16_3) data16_3_cert.property (
    valid_cons (o := data16_4) data16_4_cert.property (
    valid_cons (o := data16_5) data16_5_cert.property (
    valid_cons (o := data16_6) data16_6_cert.property (
    valid_cons (o := data16_7) data16_7_cert.property (
    valid_cons (o := data16_8) data16_8_cert.property (
    valid_cons (o := data16_9) data16_9_cert.property (
    valid_cons (o := data16_10) data16_10_cert.property (
    valid_cons (o := data16_11) data16_11_cert.property (
    valid_cons (o := data16_12) data16_12_cert.property (
    valid_cons (o := data16_13) data16_13_cert.property (
    valid_cons (o := data16_14) data16_14_cert.property (
    valid_cons (o := data16_15) data16_15_cert.property (
    valid_cons (o := data16_16) data16_16_cert.property (
    valid_cons (o := data16_17) data16_17_cert.property (
    valid_cons (o := data16_18) data16_18_cert.property (
    valid_cons (o := data16_19) data16_19_cert.property (
    valid_cons (o := data16_20) data16_20_cert.property (
    valid_cons (o := data16_21) data16_21_cert.property (
    valid_cons (o := data16_22) data16_22_cert.property (
    valid_cons (o := data16_23) data16_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row16 : Covered 16 86625 :=
  col25 16 (by decide) runs16 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert16 (by decide +kernel)


private def data34_0 : Record := (3698160658676859375, 1, 214121153, 1890126469877958617, 0)

set_option maxRecDepth 4096 in
private def data34_0_cert : {o : Record // Valid o} :=
  ⟨data34_0, verified (by decide +kernel)⟩

private def data34_1 : Record := (3698160658676859375, 3576353051546074532, 214121153, 1310066222517454744, 0)

set_option maxRecDepth 4096 in
private def data34_1_cert : {o : Record // Valid o} :=
  ⟨data34_1, verified (by decide +kernel)⟩

private def data34_2 : Record := (3698160658676859375, 3387767327225264924, 214121153, 3033840894438493858, 1)

set_option maxRecDepth 4096 in
private def data34_2_cert : {o : Record // Valid o} :=
  ⟨data34_2, verified (by decide +kernel)⟩

private def data34_3 : Record := (3698160658676859375, 3363214196382435268, 214121153, 755311686068491856, 0)

set_option maxRecDepth 4096 in
private def data34_3_cert : {o : Record // Valid o} :=
  ⟨data34_3, verified (by decide +kernel)⟩

private def data34_4 : Record := (3698160658676859375, 1239996912003332346, 214121153, 1670384646809228607, 0)

set_option maxRecDepth 4096 in
private def data34_4_cert : {o : Record // Valid o} :=
  ⟨data34_4, verified (by decide +kernel)⟩

private def data34_5 : Record := (3698160658676859375, 2150641879265804622, 214121153, 676226017088343399, 1)

set_option maxRecDepth 4096 in
private def data34_5_cert : {o : Record // Valid o} :=
  ⟨data34_5, verified (by decide +kernel)⟩

private def data34_6 : Record := (3698160658676859375, 3331193617591549804, 214121153, 1691284496389039193, 1)

set_option maxRecDepth 4096 in
private def data34_6_cert : {o : Record // Valid o} :=
  ⟨data34_6, verified (by decide +kernel)⟩

private def data34_7 : Record := (3698160658676859375, 789520434432343553, 214121153, 2737724317802886826, 0)

set_option maxRecDepth 4096 in
private def data34_7_cert : {o : Record // Valid o} :=
  ⟨data34_7, verified (by decide +kernel)⟩

private def data34_8 : Record := (3698160658676859375, 2217188341742328356, 214121153, 960094976663737402, 1)

set_option maxRecDepth 4096 in
private def data34_8_cert : {o : Record // Valid o} :=
  ⟨data34_8, verified (by decide +kernel)⟩

private def data34_9 : Record := (3698160658676859375, 3633637468804374817, 214121153, 400164599731369964, 0)

set_option maxRecDepth 4096 in
private def data34_9_cert : {o : Record // Valid o} :=
  ⟨data34_9, verified (by decide +kernel)⟩

private def data34_10 : Record := (3698160658676859375, 589120342083869919, 214121153, 2235427253172845148, 0)

set_option maxRecDepth 4096 in
private def data34_10_cert : {o : Record // Valid o} :=
  ⟨data34_10, verified (by decide +kernel)⟩

private def data34_11 : Record := (3698160658676859375, 247708833646672983, 214121153, 133323073329335136, 1)

set_option maxRecDepth 4096 in
private def data34_11_cert : {o : Record // Valid o} :=
  ⟨data34_11, verified (by decide +kernel)⟩

private def data34_12 : Record := (3698160658676859375, 704568872508130096, 214121153, 2939834460423299732, 0)

set_option maxRecDepth 4096 in
private def data34_12_cert : {o : Record // Valid o} :=
  ⟨data34_12, verified (by decide +kernel)⟩

private def data34_13 : Record := (3698160658676859375, 3600808940572220372, 214121153, 3143651204695173649, 0)

set_option maxRecDepth 4096 in
private def data34_13_cert : {o : Record // Valid o} :=
  ⟨data34_13, verified (by decide +kernel)⟩

private def data34_14 : Record := (3698160658676859375, 130231549021889804, 214121153, 2460405070495569193, 0)

set_option maxRecDepth 4096 in
private def data34_14_cert : {o : Record // Valid o} :=
  ⟨data34_14, verified (by decide +kernel)⟩

private def data34_15 : Record := (3698160658676859375, 1475722276605556678, 214121153, 2104196540924947451, 0)

set_option maxRecDepth 4096 in
private def data34_15_cert : {o : Record // Valid o} :=
  ⟨data34_15, verified (by decide +kernel)⟩

private def data34_16 : Record := (3698160658676859375, 998734406922180351, 214121153, 1838782534943034567, 0)

set_option maxRecDepth 4096 in
private def data34_16_cert : {o : Record // Valid o} :=
  ⟨data34_16, verified (by decide +kernel)⟩

private def data34_17 : Record := (3698160658676859375, 2340285966638956782, 214121153, 672349155728224869, 1)

set_option maxRecDepth 4096 in
private def data34_17_cert : {o : Record // Valid o} :=
  ⟨data34_17, verified (by decide +kernel)⟩

private def data34_18 : Record := (3698160658676859375, 1592753304867778674, 214121153, 2337005077492477608, 0)

set_option maxRecDepth 4096 in
private def data34_18_cert : {o : Record // Valid o} :=
  ⟨data34_18, verified (by decide +kernel)⟩

private def data34_19 : Record := (3698160658676859375, 676615202747941518, 214121153, 1937704771487254356, 0)

set_option maxRecDepth 4096 in
private def data34_19_cert : {o : Record // Valid o} :=
  ⟨data34_19, verified (by decide +kernel)⟩

private def data34_20 : Record := (3698160658676859375, 1685758946561506350, 214121153, 3596061875834796075, 1)

set_option maxRecDepth 4096 in
private def data34_20_cert : {o : Record // Valid o} :=
  ⟨data34_20, verified (by decide +kernel)⟩

private def data34_21 : Record := (3698160658676859375, 1683724014463302000, 214121153, 325736720965443375, 1)

set_option maxRecDepth 4096 in
private def data34_21_cert : {o : Record // Valid o} :=
  ⟨data34_21, verified (by decide +kernel)⟩

private def data34_22 : Record := (3698160658676859375, 820442080770716250, 214121153, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data34_22_cert : {o : Record // Valid o} :=
  ⟨data34_22, verified (by decide +kernel)⟩

private def data34_23 : Record := (3698160658676859375, 443779279041223125, 214121153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data34_23_cert : {o : Record // Valid o} :=
  ⟨data34_23, verified (by decide +kernel)⟩

private def runs34 : List Record := [data34_0, data34_1, data34_2, data34_3, data34_4, data34_5, data34_6, data34_7, data34_8, data34_9, data34_10, data34_11, data34_12, data34_13, data34_14, data34_15, data34_16, data34_17, data34_18, data34_19, data34_20, data34_21, data34_22, data34_23]

private lemma cert34 : ∀ o ∈ runs34, Valid o :=
  valid_cons (o := data34_0) data34_0_cert.property (
    valid_cons (o := data34_1) data34_1_cert.property (
    valid_cons (o := data34_2) data34_2_cert.property (
    valid_cons (o := data34_3) data34_3_cert.property (
    valid_cons (o := data34_4) data34_4_cert.property (
    valid_cons (o := data34_5) data34_5_cert.property (
    valid_cons (o := data34_6) data34_6_cert.property (
    valid_cons (o := data34_7) data34_7_cert.property (
    valid_cons (o := data34_8) data34_8_cert.property (
    valid_cons (o := data34_9) data34_9_cert.property (
    valid_cons (o := data34_10) data34_10_cert.property (
    valid_cons (o := data34_11) data34_11_cert.property (
    valid_cons (o := data34_12) data34_12_cert.property (
    valid_cons (o := data34_13) data34_13_cert.property (
    valid_cons (o := data34_14) data34_14_cert.property (
    valid_cons (o := data34_15) data34_15_cert.property (
    valid_cons (o := data34_16) data34_16_cert.property (
    valid_cons (o := data34_17) data34_17_cert.property (
    valid_cons (o := data34_18) data34_18_cert.property (
    valid_cons (o := data34_19) data34_19_cert.property (
    valid_cons (o := data34_20) data34_20_cert.property (
    valid_cons (o := data34_21) data34_21_cert.property (
    valid_cons (o := data34_22) data34_22_cert.property (
    valid_cons (o := data34_23) data34_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row34 : Covered 34 86625 :=
  col25 34 (by decide) runs34 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert34 (by decide +kernel)


private def data52_0 : Record := (3698160658676859375, 1, 324345953, 2903176085523275867, 0)

set_option maxRecDepth 4096 in
private def data52_0_cert : {o : Record // Valid o} :=
  ⟨data52_0, verified (by decide +kernel)⟩

private def data52_1 : Record := (3698160658676859375, 1022212441327752407, 324345953, 166797917614605619, 0)

set_option maxRecDepth 4096 in
private def data52_1_cert : {o : Record // Valid o} :=
  ⟨data52_1, verified (by decide +kernel)⟩

private def data52_2 : Record := (3698160658676859375, 599182960106339549, 324345953, 3154938428553676483, 1)

set_option maxRecDepth 4096 in
private def data52_2_cert : {o : Record // Valid o} :=
  ⟨data52_2, verified (by decide +kernel)⟩

private def data52_3 : Record := (3698160658676859375, 738025467445411018, 324345953, 1414741133118115106, 0)

set_option maxRecDepth 4096 in
private def data52_3_cert : {o : Record // Valid o} :=
  ⟨data52_3, verified (by decide +kernel)⟩

private def data52_4 : Record := (3698160658676859375, 2412783680526201846, 324345953, 1480360581343619232, 0)

set_option maxRecDepth 4096 in
private def data52_4_cert : {o : Record // Valid o} :=
  ⟨data52_4, verified (by decide +kernel)⟩

private def data52_5 : Record := (3698160658676859375, 104228866559242122, 324345953, 441498268177813524, 1)

set_option maxRecDepth 4096 in
private def data52_5_cert : {o : Record // Valid o} :=
  ⟨data52_5, verified (by decide +kernel)⟩

private def data52_6 : Record := (3698160658676859375, 1124893103296297429, 324345953, 985246948886752193, 0)

set_option maxRecDepth 4096 in
private def data52_6_cert : {o : Record // Valid o} :=
  ⟨data52_6, verified (by decide +kernel)⟩

private def data52_7 : Record := (3698160658676859375, 1979046026128535303, 324345953, 1436840447390760826, 0)

set_option maxRecDepth 4096 in
private def data52_7_cert : {o : Record // Valid o} :=
  ⟨data52_7, verified (by decide +kernel)⟩

private def data52_8 : Record := (3698160658676859375, 1174152510931229231, 324345953, 1950692518112502652, 0)

set_option maxRecDepth 4096 in
private def data52_8_cert : {o : Record // Valid o} :=
  ⟨data52_8, verified (by decide +kernel)⟩

private def data52_9 : Record := (3698160658676859375, 3370660867612320067, 324345953, 1963373560253954339, 0)

set_option maxRecDepth 4096 in
private def data52_9_cert : {o : Record // Valid o} :=
  ⟨data52_9, verified (by decide +kernel)⟩

private def data52_10 : Record := (3698160658676859375, 3102449629934501169, 324345953, 2056228294909144773, 1)

set_option maxRecDepth 4096 in
private def data52_10_cert : {o : Record // Valid o} :=
  ⟨data52_10, verified (by decide +kernel)⟩

private def data52_11 : Record := (3698160658676859375, 992903867694136983, 324345953, 2283677161669042386, 0)

set_option maxRecDepth 4096 in
private def data52_11_cert : {o : Record // Valid o} :=
  ⟨data52_11, verified (by decide +kernel)⟩

private def data52_12 : Record := (3698160658676859375, 565279144345294846, 324345953, 3381876376580265857, 0)

set_option maxRecDepth 4096 in
private def data52_12_cert : {o : Record // Valid o} :=
  ⟨data52_12, verified (by decide +kernel)⟩

private def data52_13 : Record := (3698160658676859375, 1012405529626868372, 324345953, 1890761983960647274, 0)

set_option maxRecDepth 4096 in
private def data52_13_cert : {o : Record // Valid o} :=
  ⟨data52_13, verified (by decide +kernel)⟩

private def data52_14 : Record := (3698160658676859375, 1214345988798257804, 324345953, 482901883727084818, 0)

set_option maxRecDepth 4096 in
private def data52_14_cert : {o : Record // Valid o} :=
  ⟨data52_14, verified (by decide +kernel)⟩

private def data52_15 : Record := (3698160658676859375, 1880828526059712928, 324345953, 2158923471779042951, 0)

set_option maxRecDepth 4096 in
private def data52_15_cert : {o : Record // Valid o} :=
  ⟨data52_15, verified (by decide +kernel)⟩

private def data52_16 : Record := (3698160658676859375, 730128081768638976, 324345953, 374536437173704692, 0)

set_option maxRecDepth 4096 in
private def data52_16_cert : {o : Record // Valid o} :=
  ⟨data52_16, verified (by decide +kernel)⟩

private def data52_17 : Record := (3698160658676859375, 921645644581373157, 324345953, 422386070755748994, 1)

set_option maxRecDepth 4096 in
private def data52_17_cert : {o : Record // Valid o} :=
  ⟨data52_17, verified (by decide +kernel)⟩

private def data52_18 : Record := (3698160658676859375, 1073248391650238424, 324345953, 3454045885007985483, 1)

set_option maxRecDepth 4096 in
private def data52_18_cert : {o : Record // Valid o} :=
  ⟨data52_18, verified (by decide +kernel)⟩

private def data52_19 : Record := (3698160658676859375, 1997712622101903768, 324345953, 814683426350938731, 0)

set_option maxRecDepth 4096 in
private def data52_19_cert : {o : Record // Valid o} :=
  ⟨data52_19, verified (by decide +kernel)⟩

private def data52_20 : Record := (3698160658676859375, 694292723670612600, 324345953, 2412065775625999200, 0)

set_option maxRecDepth 4096 in
private def data52_20_cert : {o : Record // Valid o} :=
  ⟨data52_20, verified (by decide +kernel)⟩

private def data52_21 : Record := (3698160658676859375, 1449848241582552000, 324345953, 3219949410364724625, 0)

set_option maxRecDepth 4096 in
private def data52_21_cert : {o : Record // Valid o} :=
  ⟨data52_21, verified (by decide +kernel)⟩

private def data52_22 : Record := (3698160658676859375, 981231674626231875, 324345953, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data52_22_cert : {o : Record // Valid o} :=
  ⟨data52_22, verified (by decide +kernel)⟩

private def data52_23 : Record := (3698160658676859375, 443779279041223125, 324345953, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data52_23_cert : {o : Record // Valid o} :=
  ⟨data52_23, verified (by decide +kernel)⟩

private def runs52 : List Record := [data52_0, data52_1, data52_2, data52_3, data52_4, data52_5, data52_6, data52_7, data52_8, data52_9, data52_10, data52_11, data52_12, data52_13, data52_14, data52_15, data52_16, data52_17, data52_18, data52_19, data52_20, data52_21, data52_22, data52_23]

private lemma cert52 : ∀ o ∈ runs52, Valid o :=
  valid_cons (o := data52_0) data52_0_cert.property (
    valid_cons (o := data52_1) data52_1_cert.property (
    valid_cons (o := data52_2) data52_2_cert.property (
    valid_cons (o := data52_3) data52_3_cert.property (
    valid_cons (o := data52_4) data52_4_cert.property (
    valid_cons (o := data52_5) data52_5_cert.property (
    valid_cons (o := data52_6) data52_6_cert.property (
    valid_cons (o := data52_7) data52_7_cert.property (
    valid_cons (o := data52_8) data52_8_cert.property (
    valid_cons (o := data52_9) data52_9_cert.property (
    valid_cons (o := data52_10) data52_10_cert.property (
    valid_cons (o := data52_11) data52_11_cert.property (
    valid_cons (o := data52_12) data52_12_cert.property (
    valid_cons (o := data52_13) data52_13_cert.property (
    valid_cons (o := data52_14) data52_14_cert.property (
    valid_cons (o := data52_15) data52_15_cert.property (
    valid_cons (o := data52_16) data52_16_cert.property (
    valid_cons (o := data52_17) data52_17_cert.property (
    valid_cons (o := data52_18) data52_18_cert.property (
    valid_cons (o := data52_19) data52_19_cert.property (
    valid_cons (o := data52_20) data52_20_cert.property (
    valid_cons (o := data52_21) data52_21_cert.property (
    valid_cons (o := data52_22) data52_22_cert.property (
    valid_cons (o := data52_23) data52_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row52 : Covered 52 86625 :=
  col25 52 (by decide) runs52 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert52 (by decide +kernel)


private def data57_0 : Record := (48076088562799171875, 1, 354963953, 8347711270340754617, 1)

set_option maxRecDepth 4096 in
private def data57_0_cert : {o : Record // Valid o} :=
  ⟨data57_0, verified (by decide +kernel)⟩

private def data57_1 : Record := (48076088562799171875, 37946426655894181132, 354963953, 6891412807987052069, 1)

set_option maxRecDepth 4096 in
private def data57_1_cert : {o : Record // Valid o} :=
  ⟨data57_1, verified (by decide +kernel)⟩

private def data57_2 : Record := (48076088562799171875, 35365946538933000624, 354963953, 30987103446786818508, 0)

set_option maxRecDepth 4096 in
private def data57_2_cert : {o : Record // Valid o} :=
  ⟨data57_2, verified (by decide +kernel)⟩

private def data57_3 : Record := (48076088562799171875, 34310198801859276668, 354963953, 27388272002517610531, 0)

set_option maxRecDepth 4096 in
private def data57_3_cert : {o : Record // Valid o} :=
  ⟨data57_3, verified (by decide +kernel)⟩

private def data57_4 : Record := (48076088562799171875, 20330312278148733896, 354963953, 42526564689088647832, 0)

set_option maxRecDepth 4096 in
private def data57_4_cert : {o : Record // Valid o} :=
  ⟨data57_4, verified (by decide +kernel)⟩

private def data57_5 : Record := (48076088562799171875, 6946659024507430347, 354963953, 34523173412424537099, 0)

set_option maxRecDepth 4096 in
private def data57_5_cert : {o : Record // Valid o} :=
  ⟨data57_5, verified (by decide +kernel)⟩

private def data57_6 : Record := (48076088562799171875, 2300413682072598754, 354963953, 1573996214744087843, 1)

set_option maxRecDepth 4096 in
private def data57_6_cert : {o : Record // Valid o} :=
  ⟨data57_6, verified (by decide +kernel)⟩

private def data57_7 : Record := (48076088562799171875, 32752141560384357703, 354963953, 18132434590929655376, 1)

set_option maxRecDepth 4096 in
private def data57_7_cert : {o : Record // Valid o} :=
  ⟨data57_7, verified (by decide +kernel)⟩

private def data57_8 : Record := (48076088562799171875, 36092993299415658531, 354963953, 40762262272596593877, 1)

set_option maxRecDepth 4096 in
private def data57_8_cert : {o : Record // Valid o} :=
  ⟨data57_8, verified (by decide +kernel)⟩

private def data57_9 : Record := (48076088562799171875, 28218059621815860542, 354963953, 37999230238308575539, 1)

set_option maxRecDepth 4096 in
private def data57_9_cert : {o : Record // Valid o} :=
  ⟨data57_9, verified (by decide +kernel)⟩

private def data57_10 : Record := (48076088562799171875, 19191836467063561994, 354963953, 11170288355761804423, 1)

set_option maxRecDepth 4096 in
private def data57_10_cert : {o : Record // Valid o} :=
  ⟨data57_10, verified (by decide +kernel)⟩

private def data57_11 : Record := (48076088562799171875, 31743793420555832133, 354963953, 2805686065192489311, 0)

set_option maxRecDepth 4096 in
private def data57_11_cert : {o : Record // Valid o} :=
  ⟨data57_11, verified (by decide +kernel)⟩

private def data57_12 : Record := (48076088562799171875, 34023049409117308396, 354963953, 20601821025676473707, 1)

set_option maxRecDepth 4096 in
private def data57_12_cert : {o : Record // Valid o} :=
  ⟨data57_12, verified (by decide +kernel)⟩

private def data57_13 : Record := (48076088562799171875, 9532065829620099097, 354963953, 8631163037947515224, 0)

set_option maxRecDepth 4096 in
private def data57_13_cert : {o : Record // Valid o} :=
  ⟨data57_13, verified (by decide +kernel)⟩

private def data57_14 : Record := (48076088562799171875, 35396106893482100379, 354963953, 23519276212747074843, 0)

set_option maxRecDepth 4096 in
private def data57_14_cert : {o : Record // Valid o} :=
  ⟨data57_14, verified (by decide +kernel)⟩

private def data57_15 : Record := (48076088562799171875, 9859708028501924078, 354963953, 42146826436748452501, 0)

set_option maxRecDepth 4096 in
private def data57_15_cert : {o : Record // Valid o} :=
  ⟨data57_15, verified (by decide +kernel)⟩

private def data57_16 : Record := (48076088562799171875, 8821943824516133276, 354963953, 3740104663377163417, 1)

set_option maxRecDepth 4096 in
private def data57_16_cert : {o : Record // Valid o} :=
  ⟨data57_16, verified (by decide +kernel)⟩

private def data57_17 : Record := (48076088562799171875, 25480489677989346882, 354963953, 30457353732657304194, 0)

set_option maxRecDepth 4096 in
private def data57_17_cert : {o : Record // Valid o} :=
  ⟨data57_17, verified (by decide +kernel)⟩

private def data57_18 : Record := (48076088562799171875, 40022885528640531999, 354963953, 31725623958122614383, 1)

set_option maxRecDepth 4096 in
private def data57_18_cert : {o : Record // Valid o} :=
  ⟨data57_18, verified (by decide +kernel)⟩

private def data57_19 : Record := (48076088562799171875, 44761167148155950043, 354963953, 16606691930275286031, 0)

set_option maxRecDepth 4096 in
private def data57_19_cert : {o : Record // Valid o} :=
  ⟨data57_19, verified (by decide +kernel)⟩

private def data57_20 : Record := (48076088562799171875, 13603502956281002775, 354963953, 27550523354507030925, 1)

set_option maxRecDepth 4096 in
private def data57_20_cert : {o : Record // Valid o} :=
  ⟨data57_20, verified (by decide +kernel)⟩

private def data57_21 : Record := (48076088562799171875, 6152027156176549500, 354963953, 28239110413773354000, 0)

set_option maxRecDepth 4096 in
private def data57_21_cert : {o : Record // Valid o} :=
  ⟨data57_21, verified (by decide +kernel)⟩

private def data57_22 : Record := (48076088562799171875, 18204874209923900625, 354963953, 33736119191961795000, 1)

set_option maxRecDepth 4096 in
private def data57_22_cert : {o : Record // Valid o} :=
  ⟨data57_22, verified (by decide +kernel)⟩

private def data57_23 : Record := (48076088562799171875, 23667496788473566875, 354963953, 9868706842348777500, 0)

set_option maxRecDepth 4096 in
private def data57_23_cert : {o : Record // Valid o} :=
  ⟨data57_23, verified (by decide +kernel)⟩

private def data57_24 : Record := (48076088562799171875, 22188963952061156250, 354963953, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data57_24_cert : {o : Record // Valid o} :=
  ⟨data57_24, verified (by decide +kernel)⟩

private def runs57 : List Record := [data57_0, data57_1, data57_2, data57_3, data57_4, data57_5, data57_6, data57_7, data57_8, data57_9, data57_10, data57_11, data57_12, data57_13, data57_14, data57_15, data57_16, data57_17, data57_18, data57_19, data57_20, data57_21, data57_22, data57_23, data57_24]

private lemma cert57 : ∀ o ∈ runs57, Valid o :=
  valid_cons (o := data57_0) data57_0_cert.property (
    valid_cons (o := data57_1) data57_1_cert.property (
    valid_cons (o := data57_2) data57_2_cert.property (
    valid_cons (o := data57_3) data57_3_cert.property (
    valid_cons (o := data57_4) data57_4_cert.property (
    valid_cons (o := data57_5) data57_5_cert.property (
    valid_cons (o := data57_6) data57_6_cert.property (
    valid_cons (o := data57_7) data57_7_cert.property (
    valid_cons (o := data57_8) data57_8_cert.property (
    valid_cons (o := data57_9) data57_9_cert.property (
    valid_cons (o := data57_10) data57_10_cert.property (
    valid_cons (o := data57_11) data57_11_cert.property (
    valid_cons (o := data57_12) data57_12_cert.property (
    valid_cons (o := data57_13) data57_13_cert.property (
    valid_cons (o := data57_14) data57_14_cert.property (
    valid_cons (o := data57_15) data57_15_cert.property (
    valid_cons (o := data57_16) data57_16_cert.property (
    valid_cons (o := data57_17) data57_17_cert.property (
    valid_cons (o := data57_18) data57_18_cert.property (
    valid_cons (o := data57_19) data57_19_cert.property (
    valid_cons (o := data57_20) data57_20_cert.property (
    valid_cons (o := data57_21) data57_21_cert.property (
    valid_cons (o := data57_22) data57_22_cert.property (
    valid_cons (o := data57_23) data57_23_cert.property (
    valid_cons (o := data57_24) data57_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row57 : Covered 57 1126125 :=
  col26 57 (by decide) runs57 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert57 (by decide +kernel)


private def data58_0 : Record := (3698160658676859375, 1, 361087553, 2812087040457006617, 1)

set_option maxRecDepth 4096 in
private def data58_0_cert : {o : Record // Valid o} :=
  ⟨data58_0, verified (by decide +kernel)⟩

private def data58_1 : Record := (3698160658676859375, 1242762863625082532, 361087553, 2143955859194551744, 1)

set_option maxRecDepth 4096 in
private def data58_1_cert : {o : Record // Valid o} :=
  ⟨data58_1, verified (by decide +kernel)⟩

private def data58_2 : Record := (3698160658676859375, 3635798152836083174, 361087553, 3195304273258737358, 0)

set_option maxRecDepth 4096 in
private def data58_2_cert : {o : Record // Valid o} :=
  ⟨data58_2, verified (by decide +kernel)⟩

private def data58_3 : Record := (3698160658676859375, 2328402996917642518, 361087553, 1473761354945807231, 1)

set_option maxRecDepth 4096 in
private def data58_3_cert : {o : Record // Valid o} :=
  ⟨data58_3, verified (by decide +kernel)⟩

private def data58_4 : Record := (3698160658676859375, 2589326478226470846, 361087553, 2488949851891853607, 1)

set_option maxRecDepth 4096 in
private def data58_4_cert : {o : Record // Valid o} :=
  ⟨data58_4, verified (by decide +kernel)⟩

private def data58_5 : Record := (3698160658676859375, 440425290075320247, 361087553, 470448747777980649, 1)

set_option maxRecDepth 4096 in
private def data58_5_cert : {o : Record // Valid o} :=
  ⟨data58_5, verified (by decide +kernel)⟩

private def data58_6 : Record := (3698160658676859375, 2586917381223260179, 361087553, 3697710320403776318, 1)

set_option maxRecDepth 4096 in
private def data58_6_cert : {o : Record // Valid o} :=
  ⟨data58_6, verified (by decide +kernel)⟩

private def data58_7 : Record := (3698160658676859375, 3018712932115995053, 361087553, 3361459867134281326, 1)

set_option maxRecDepth 4096 in
private def data58_7_cert : {o : Record // Valid o} :=
  ⟨data58_7, verified (by decide +kernel)⟩

private def data58_8 : Record := (3698160658676859375, 1094456557086722231, 361087553, 887381885180955652, 1)

set_option maxRecDepth 4096 in
private def data58_8_cert : {o : Record // Valid o} :=
  ⟨data58_8, verified (by decide +kernel)⟩

private def data58_9 : Record := (3698160658676859375, 3068615875407614317, 361087553, 608564618780466839, 0)

set_option maxRecDepth 4096 in
private def data58_9_cert : {o : Record // Valid o} :=
  ⟨data58_9, verified (by decide +kernel)⟩

private def data58_10 : Record := (3698160658676859375, 1849961339096341794, 361087553, 1942898777536072773, 0)

set_option maxRecDepth 4096 in
private def data58_10_cert : {o : Record // Valid o} :=
  ⟨data58_10, verified (by decide +kernel)⟩

private def data58_11 : Record := (3698160658676859375, 1991653650369031233, 361087553, 1338969387941950011, 1)

set_option maxRecDepth 4096 in
private def data58_11_cert : {o : Record // Valid o} :=
  ⟨data58_11, verified (by decide +kernel)⟩

private def data58_12 : Record := (3698160658676859375, 2823500080220073721, 361087553, 956590180277671232, 0)

set_option maxRecDepth 4096 in
private def data58_12_cert : {o : Record // Valid o} :=
  ⟨data58_12, verified (by decide +kernel)⟩

private def data58_13 : Record := (3698160658676859375, 1650307268629896872, 361087553, 1473132243715805149, 1)

set_option maxRecDepth 4096 in
private def data58_13_cert : {o : Record // Valid o} :=
  ⟨data58_13, verified (by decide +kernel)⟩

private def data58_14 : Record := (3698160658676859375, 342997249164760679, 361087553, 895664780507694193, 0)

set_option maxRecDepth 4096 in
private def data58_14_cert : {o : Record // Valid o} :=
  ⟨data58_14, verified (by decide +kernel)⟩

private def data58_15 : Record := (3698160658676859375, 568757597844791053, 361087553, 2016376188208225826, 0)

set_option maxRecDepth 4096 in
private def data58_15_cert : {o : Record // Valid o} :=
  ⟨data58_15, verified (by decide +kernel)⟩

private def data58_16 : Record := (3698160658676859375, 426206514910104351, 361087553, 2459087906272178067, 0)

set_option maxRecDepth 4096 in
private def data58_16_cert : {o : Record // Valid o} :=
  ⟨data58_16, verified (by decide +kernel)⟩

private def data58_17 : Record := (3698160658676859375, 1413503100361939032, 361087553, 2054154043557090369, 1)

set_option maxRecDepth 4096 in
private def data58_17_cert : {o : Record // Valid o} :=
  ⟨data58_17, verified (by decide +kernel)⟩

private def data58_18 : Record := (3698160658676859375, 1543238462666454174, 361087553, 1253759319158238108, 1)

set_option maxRecDepth 4096 in
private def data58_18_cert : {o : Record // Valid o} :=
  ⟨data58_18, verified (by decide +kernel)⟩

private def data58_19 : Record := (3698160658676859375, 240620645861177643, 361087553, 2744993823234557481, 1)

set_option maxRecDepth 4096 in
private def data58_19_cert : {o : Record // Valid o} :=
  ⟨data58_19, verified (by decide +kernel)⟩

private def data58_20 : Record := (3698160658676859375, 1382138077125246975, 361087553, 1374242033467671075, 1)

set_option maxRecDepth 4096 in
private def data58_20_cert : {o : Record // Valid o} :=
  ⟨data58_20, verified (by decide +kernel)⟩

private def data58_21 : Record := (3698160658676859375, 514345150059552000, 361087553, 2898370222653693375, 1)

set_option maxRecDepth 4096 in
private def data58_21_cert : {o : Record // Valid o} :=
  ⟨data58_21, verified (by decide +kernel)⟩

private def data58_22 : Record := (3698160658676859375, 1785179643903810000, 361087553, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data58_22_cert : {o : Record // Valid o} :=
  ⟨data58_22, verified (by decide +kernel)⟩

private def data58_23 : Record := (3698160658676859375, 443779279041223125, 361087553, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data58_23_cert : {o : Record // Valid o} :=
  ⟨data58_23, verified (by decide +kernel)⟩

private def runs58 : List Record := [data58_0, data58_1, data58_2, data58_3, data58_4, data58_5, data58_6, data58_7, data58_8, data58_9, data58_10, data58_11, data58_12, data58_13, data58_14, data58_15, data58_16, data58_17, data58_18, data58_19, data58_20, data58_21, data58_22, data58_23]

private lemma cert58 : ∀ o ∈ runs58, Valid o :=
  valid_cons (o := data58_0) data58_0_cert.property (
    valid_cons (o := data58_1) data58_1_cert.property (
    valid_cons (o := data58_2) data58_2_cert.property (
    valid_cons (o := data58_3) data58_3_cert.property (
    valid_cons (o := data58_4) data58_4_cert.property (
    valid_cons (o := data58_5) data58_5_cert.property (
    valid_cons (o := data58_6) data58_6_cert.property (
    valid_cons (o := data58_7) data58_7_cert.property (
    valid_cons (o := data58_8) data58_8_cert.property (
    valid_cons (o := data58_9) data58_9_cert.property (
    valid_cons (o := data58_10) data58_10_cert.property (
    valid_cons (o := data58_11) data58_11_cert.property (
    valid_cons (o := data58_12) data58_12_cert.property (
    valid_cons (o := data58_13) data58_13_cert.property (
    valid_cons (o := data58_14) data58_14_cert.property (
    valid_cons (o := data58_15) data58_15_cert.property (
    valid_cons (o := data58_16) data58_16_cert.property (
    valid_cons (o := data58_17) data58_17_cert.property (
    valid_cons (o := data58_18) data58_18_cert.property (
    valid_cons (o := data58_19) data58_19_cert.property (
    valid_cons (o := data58_20) data58_20_cert.property (
    valid_cons (o := data58_21) data58_21_cert.property (
    valid_cons (o := data58_22) data58_22_cert.property (
    valid_cons (o := data58_23) data58_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row58 : Covered 58 86625 :=
  col25 58 (by decide) runs58 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert58 (by decide +kernel)


private def data63_0 : Record := (48076088562799171875, 1, 391705553, 34626115617579047867, 1)

set_option maxRecDepth 4096 in
private def data63_0_cert : {o : Record // Valid o} :=
  ⟨data63_0, verified (by decide +kernel)⟩

private def data63_1 : Record := (48076088562799171875, 1828528866844980007, 391705553, 36068183923828651319, 1)

set_option maxRecDepth 4096 in
private def data63_1_cert : {o : Record // Valid o} :=
  ⟨data63_1, verified (by decide +kernel)⟩

private def data63_2 : Record := (48076088562799171875, 2017199153970491124, 391705553, 18740916932617335633, 1)

set_option maxRecDepth 4096 in
private def data63_2_cert : {o : Record // Valid o} :=
  ⟨data63_2, verified (by decide +kernel)⟩

private def data63_3 : Record := (48076088562799171875, 42791837348678464418, 391705553, 41713157522992765156, 1)

set_option maxRecDepth 4096 in
private def data63_3_cert : {o : Record // Valid o} :=
  ⟨data63_3, verified (by decide +kernel)⟩

private def data63_4 : Record := (48076088562799171875, 40561145753295027896, 391705553, 43667544352499735332, 1)

set_option maxRecDepth 4096 in
private def data63_4_cert : {o : Record // Valid o} :=
  ⟨data63_4, verified (by decide +kernel)⟩

private def data63_5 : Record := (48076088562799171875, 35831152245897486597, 391705553, 39083466991589235474, 1)

set_option maxRecDepth 4096 in
private def data63_5_cert : {o : Record // Valid o} :=
  ⟨data63_5, verified (by decide +kernel)⟩

private def data63_6 : Record := (48076088562799171875, 44880722279596420879, 391705553, 5170593534812090093, 0)

set_option maxRecDepth 4096 in
private def data63_6_cert : {o : Record // Valid o} :=
  ⟨data63_6, verified (by decide +kernel)⟩

private def data63_7 : Record := (48076088562799171875, 33901228917255311203, 391705553, 18973151172786557126, 0)

set_option maxRecDepth 4096 in
private def data63_7_cert : {o : Record // Valid o} :=
  ⟨data63_7, verified (by decide +kernel)⟩

private def data63_8 : Record := (48076088562799171875, 33657694992645454656, 391705553, 13290061316571643752, 1)

set_option maxRecDepth 4096 in
private def data63_8_cert : {o : Record // Valid o} :=
  ⟨data63_8, verified (by decide +kernel)⟩

private def data63_9 : Record := (48076088562799171875, 21868933782948048542, 391705553, 21582682311545216164, 1)

set_option maxRecDepth 4096 in
private def data63_9_cert : {o : Record // Valid o} :=
  ⟨data63_9, verified (by decide +kernel)⟩

private def data63_10 : Record := (48076088562799171875, 2015192278437765119, 391705553, 549254471103607423, 0)

set_option maxRecDepth 4096 in
private def data63_10_cert : {o : Record // Valid o} :=
  ⟨data63_10, verified (by decide +kernel)⟩

private def data63_11 : Record := (48076088562799171875, 41865786522123554508, 391705553, 32510815962796400061, 1)

set_option maxRecDepth 4096 in
private def data63_11_cert : {o : Record // Valid o} :=
  ⟨data63_11, verified (by decide +kernel)⟩

private def data63_12 : Record := (48076088562799171875, 10186998621131121646, 391705553, 22338688316033797832, 1)

set_option maxRecDepth 4096 in
private def data63_12_cert : {o : Record // Valid o} :=
  ⟨data63_12, verified (by decide +kernel)⟩

private def data63_13 : Record := (48076088562799171875, 22693179935769858847, 391705553, 9835907260293304349, 1)

set_option maxRecDepth 4096 in
private def data63_13_cert : {o : Record // Valid o} :=
  ⟨data63_13, verified (by decide +kernel)⟩

private def data63_14 : Record := (48076088562799171875, 5231678388765093879, 391705553, 20062508762507846718, 1)

set_option maxRecDepth 4096 in
private def data63_14_cert : {o : Record // Valid o} :=
  ⟨data63_14, verified (by decide +kernel)⟩

private def data63_15 : Record := (48076088562799171875, 12483710673162195953, 391705553, 11104138720156401001, 0)

set_option maxRecDepth 4096 in
private def data63_15_cert : {o : Record // Valid o} :=
  ⟨data63_15, verified (by decide +kernel)⟩

private def data63_16 : Record := (48076088562799171875, 18809252323258458026, 391705553, 16945449132955299292, 1)

set_option maxRecDepth 4096 in
private def data63_16_cert : {o : Record // Valid o} :=
  ⟨data63_16, verified (by decide +kernel)⟩

private def data63_17 : Record := (48076088562799171875, 46111974625963497132, 391705553, 44451962114058576819, 0)

set_option maxRecDepth 4096 in
private def data63_17_cert : {o : Record // Valid o} :=
  ⟨data63_17, verified (by decide +kernel)⟩

private def data63_18 : Record := (48076088562799171875, 16780378041400991499, 391705553, 14779052276832863883, 0)

set_option maxRecDepth 4096 in
private def data63_18_cert : {o : Record // Valid o} :=
  ⟨data63_18, verified (by decide +kernel)⟩

private def data63_19 : Record := (48076088562799171875, 40097751058563189543, 391705553, 2796745176975714156, 1)

set_option maxRecDepth 4096 in
private def data63_19_cert : {o : Record // Valid o} :=
  ⟨data63_19, verified (by decide +kernel)⟩

private def data63_20 : Record := (48076088562799171875, 16895722094886274650, 391705553, 14271808713893734050, 1)

set_option maxRecDepth 4096 in
private def data63_20_cert : {o : Record // Valid o} :=
  ⟨data63_20, verified (by decide +kernel)⟩

private def data63_21 : Record := (48076088562799171875, 5224876770827862000, 391705553, 13183357534575072750, 1)

set_option maxRecDepth 4096 in
private def data63_21_cert : {o : Record // Valid o} :=
  ⟨data63_21, verified (by decide +kernel)⟩

private def data63_22 : Record := (48076088562799171875, 46094560125953338125, 391705553, 6241098642668623125, 0)

set_option maxRecDepth 4096 in
private def data63_22_cert : {o : Record // Valid o} :=
  ⟨data63_22, verified (by decide +kernel)⟩

private def data63_23 : Record := (48076088562799171875, 12894594000154020000, 391705553, 9868706842348777500, 0)

set_option maxRecDepth 4096 in
private def data63_23_cert : {o : Record // Valid o} :=
  ⟨data63_23, verified (by decide +kernel)⟩

private def data63_24 : Record := (48076088562799171875, 22188963952061156250, 391705553, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data63_24_cert : {o : Record // Valid o} :=
  ⟨data63_24, verified (by decide +kernel)⟩

private def runs63 : List Record := [data63_0, data63_1, data63_2, data63_3, data63_4, data63_5, data63_6, data63_7, data63_8, data63_9, data63_10, data63_11, data63_12, data63_13, data63_14, data63_15, data63_16, data63_17, data63_18, data63_19, data63_20, data63_21, data63_22, data63_23, data63_24]

private lemma cert63 : ∀ o ∈ runs63, Valid o :=
  valid_cons (o := data63_0) data63_0_cert.property (
    valid_cons (o := data63_1) data63_1_cert.property (
    valid_cons (o := data63_2) data63_2_cert.property (
    valid_cons (o := data63_3) data63_3_cert.property (
    valid_cons (o := data63_4) data63_4_cert.property (
    valid_cons (o := data63_5) data63_5_cert.property (
    valid_cons (o := data63_6) data63_6_cert.property (
    valid_cons (o := data63_7) data63_7_cert.property (
    valid_cons (o := data63_8) data63_8_cert.property (
    valid_cons (o := data63_9) data63_9_cert.property (
    valid_cons (o := data63_10) data63_10_cert.property (
    valid_cons (o := data63_11) data63_11_cert.property (
    valid_cons (o := data63_12) data63_12_cert.property (
    valid_cons (o := data63_13) data63_13_cert.property (
    valid_cons (o := data63_14) data63_14_cert.property (
    valid_cons (o := data63_15) data63_15_cert.property (
    valid_cons (o := data63_16) data63_16_cert.property (
    valid_cons (o := data63_17) data63_17_cert.property (
    valid_cons (o := data63_18) data63_18_cert.property (
    valid_cons (o := data63_19) data63_19_cert.property (
    valid_cons (o := data63_20) data63_20_cert.property (
    valid_cons (o := data63_21) data63_21_cert.property (
    valid_cons (o := data63_22) data63_22_cert.property (
    valid_cons (o := data63_23) data63_23_cert.property (
    valid_cons (o := data63_24) data63_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row63 : Covered 63 1126125 :=
  col26 63 (by decide) runs63 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert63 (by decide +kernel)


private def data79_0 : Record := (3698160658676859375, 1, 489683153, 1528537819591970492, 0)

set_option maxRecDepth 4096 in
private def data79_0_cert : {o : Record // Valid o} :=
  ⟨data79_0, verified (by decide +kernel)⟩

private def data79_1 : Record := (3698160658676859375, 2577452920160042657, 489683153, 3195188478998042869, 0)

set_option maxRecDepth 4096 in
private def data79_1_cert : {o : Record // Valid o} :=
  ⟨data79_1, verified (by decide +kernel)⟩

private def data79_2 : Record := (3698160658676859375, 2124336991298756174, 489683153, 2452241963521114483, 0)

set_option maxRecDepth 4096 in
private def data79_2_cert : {o : Record // Valid o} :=
  ⟨data79_2, verified (by decide +kernel)⟩

private def data79_3 : Record := (3698160658676859375, 1784719783560859018, 489683153, 1599937334414971856, 0)

set_option maxRecDepth 4096 in
private def data79_3_cert : {o : Record // Valid o} :=
  ⟨data79_3, verified (by decide +kernel)⟩

private def data79_4 : Record := (3698160658676859375, 634592768489162346, 489683153, 954140092361931732, 0)

set_option maxRecDepth 4096 in
private def data79_4_cert : {o : Record // Valid o} :=
  ⟨data79_4, verified (by decide +kernel)⟩

private def data79_5 : Record := (3698160658676859375, 411190818465226497, 489683153, 2581645349572510899, 0)

set_option maxRecDepth 4096 in
private def data79_5_cert : {o : Record // Valid o} :=
  ⟨data79_5, verified (by decide +kernel)⟩

private def data79_6 : Record := (3698160658676859375, 1754787381313551679, 489683153, 408559409199868568, 0)

set_option maxRecDepth 4096 in
private def data79_6_cert : {o : Record // Valid o} :=
  ⟨data79_6, verified (by decide +kernel)⟩

private def data79_7 : Record := (3698160658676859375, 708332130418026053, 489683153, 1736568955749790576, 1)

set_option maxRecDepth 4096 in
private def data79_7_cert : {o : Record // Valid o} :=
  ⟨data79_7, verified (by decide +kernel)⟩

private def data79_8 : Record := (3698160658676859375, 3227364626463682106, 489683153, 1185534516308431777, 0)

set_option maxRecDepth 4096 in
private def data79_8_cert : {o : Record // Valid o} :=
  ⟨data79_8, verified (by decide +kernel)⟩

private def data79_9 : Record := (3698160658676859375, 1207510433413566067, 489683153, 1012000326999760589, 1)

set_option maxRecDepth 4096 in
private def data79_9_cert : {o : Record // Valid o} :=
  ⟨data79_9, verified (by decide +kernel)⟩

private def data79_10 : Record := (3698160658676859375, 1244807776767401169, 489683153, 2189403842152383273, 0)

set_option maxRecDepth 4096 in
private def data79_10_cert : {o : Record // Valid o} :=
  ⟨data79_10, verified (by decide +kernel)⟩

private def data79_11 : Record := (3698160658676859375, 181221292499145483, 489683153, 2614995604779322011, 1)

set_option maxRecDepth 4096 in
private def data79_11_cert : {o : Record // Valid o} :=
  ⟨data79_11, verified (by decide +kernel)⟩

private def data79_12 : Record := (3698160658676859375, 195554958245526346, 489683153, 1391910952199707232, 1)

set_option maxRecDepth 4096 in
private def data79_12_cert : {o : Record // Valid o} :=
  ⟨data79_12, verified (by decide +kernel)⟩

private def data79_13 : Record := (3698160658676859375, 988750665741215372, 489683153, 2825246045330381149, 1)

set_option maxRecDepth 4096 in
private def data79_13_cert : {o : Record // Valid o} :=
  ⟨data79_13, verified (by decide +kernel)⟩

private def data79_14 : Record := (3698160658676859375, 428673740630075429, 489683153, 2259940122312069193, 0)

set_option maxRecDepth 4096 in
private def data79_14_cert : {o : Record // Valid o} :=
  ⟨data79_14, verified (by decide +kernel)⟩

private def data79_15 : Record := (3698160658676859375, 2649277494096462928, 489683153, 150749147938483076, 1)

set_option maxRecDepth 4096 in
private def data79_15_cert : {o : Record // Valid o} :=
  ⟨data79_15, verified (by decide +kernel)⟩

private def data79_16 : Record := (3698160658676859375, 1854719735665725351, 489683153, 670405995280202067, 0)

set_option maxRecDepth 4096 in
private def data79_16_cert : {o : Record // Valid o} :=
  ⟨data79_16, verified (by decide +kernel)⟩

private def data79_17 : Record := (3698160658676859375, 2733030210955130532, 489683153, 2378890554202011744, 1)

set_option maxRecDepth 4096 in
private def data79_17_cert : {o : Record // Valid o} :=
  ⟨data79_17, verified (by decide +kernel)⟩

private def data79_18 : Record := (3698160658676859375, 937149397245990549, 489683153, 1833420422243176983, 1)

set_option maxRecDepth 4096 in
private def data79_18_cert : {o : Record // Valid o} :=
  ⟨data79_18, verified (by decide +kernel)⟩

private def data79_19 : Record := (3698160658676859375, 2049883624866659643, 489683153, 2426338082684535606, 0)

set_option maxRecDepth 4096 in
private def data79_19_cert : {o : Record // Valid o} :=
  ⟨data79_19, verified (by decide +kernel)⟩

private def data79_20 : Record := (3698160658676859375, 1136568515600459475, 489683153, 1038045609951592950, 0)

set_option maxRecDepth 4096 in
private def data79_20_cert : {o : Record // Valid o} :=
  ⟨data79_20, verified (by decide +kernel)⟩

private def data79_21 : Record := (3698160658676859375, 2867720114672098875, 489683153, 2416001441087146500, 0)

set_option maxRecDepth 4096 in
private def data79_21_cert : {o : Record // Valid o} :=
  ⟨data79_21, verified (by decide +kernel)⟩

private def data79_22 : Record := (3698160658676859375, 1142021268481747500, 489683153, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data79_22_cert : {o : Record // Valid o} :=
  ⟨data79_22, verified (by decide +kernel)⟩

private def data79_23 : Record := (3698160658676859375, 443779279041223125, 489683153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data79_23_cert : {o : Record // Valid o} :=
  ⟨data79_23, verified (by decide +kernel)⟩

private def runs79 : List Record := [data79_0, data79_1, data79_2, data79_3, data79_4, data79_5, data79_6, data79_7, data79_8, data79_9, data79_10, data79_11, data79_12, data79_13, data79_14, data79_15, data79_16, data79_17, data79_18, data79_19, data79_20, data79_21, data79_22, data79_23]

private lemma cert79 : ∀ o ∈ runs79, Valid o :=
  valid_cons (o := data79_0) data79_0_cert.property (
    valid_cons (o := data79_1) data79_1_cert.property (
    valid_cons (o := data79_2) data79_2_cert.property (
    valid_cons (o := data79_3) data79_3_cert.property (
    valid_cons (o := data79_4) data79_4_cert.property (
    valid_cons (o := data79_5) data79_5_cert.property (
    valid_cons (o := data79_6) data79_6_cert.property (
    valid_cons (o := data79_7) data79_7_cert.property (
    valid_cons (o := data79_8) data79_8_cert.property (
    valid_cons (o := data79_9) data79_9_cert.property (
    valid_cons (o := data79_10) data79_10_cert.property (
    valid_cons (o := data79_11) data79_11_cert.property (
    valid_cons (o := data79_12) data79_12_cert.property (
    valid_cons (o := data79_13) data79_13_cert.property (
    valid_cons (o := data79_14) data79_14_cert.property (
    valid_cons (o := data79_15) data79_15_cert.property (
    valid_cons (o := data79_16) data79_16_cert.property (
    valid_cons (o := data79_17) data79_17_cert.property (
    valid_cons (o := data79_18) data79_18_cert.property (
    valid_cons (o := data79_19) data79_19_cert.property (
    valid_cons (o := data79_20) data79_20_cert.property (
    valid_cons (o := data79_21) data79_21_cert.property (
    valid_cons (o := data79_22) data79_22_cert.property (
    valid_cons (o := data79_23) data79_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row79 : Covered 79 86625 :=
  col25 79 (by decide) runs79 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert79 (by decide +kernel)


private def data80_0 : Record := (3698160658676859375, 1, 495806753, 3389234907061941242, 0)

set_option maxRecDepth 4096 in
private def data80_0_cert : {o : Record // Valid o} :=
  ⟨data80_0, verified (by decide +kernel)⟩

private def data80_1 : Record := (3698160658676859375, 2855395714659537782, 495806753, 550107316267661494, 0)

set_option maxRecDepth 4096 in
private def data80_1_cert : {o : Record // Valid o} :=
  ⟨data80_1, verified (by decide +kernel)⟩

private def data80_2 : Record := (3698160658676859375, 1746096757215044174, 495806753, 2860943588944080358, 0)

set_option maxRecDepth 4096 in
private def data80_2_cert : {o : Record // Valid o} :=
  ⟨data80_2, verified (by decide +kernel)⟩

private def data80_3 : Record := (3698160658676859375, 2585748017991283018, 495806753, 2172537616547225231, 0)

set_option maxRecDepth 4096 in
private def data80_3_cert : {o : Record // Valid o} :=
  ⟨data80_3, verified (by decide +kernel)⟩

private def data80_4 : Record := (3698160658676859375, 181647786539326971, 495806753, 1256229632332900482, 1)

set_option maxRecDepth 4096 in
private def data80_4_cert : {o : Record // Valid o} :=
  ⟨data80_4, verified (by decide +kernel)⟩

private def data80_5 : Record := (3698160658676859375, 2905865729193226497, 495806753, 2613268695148458024, 0)

set_option maxRecDepth 4096 in
private def data80_5_cert : {o : Record // Valid o} :=
  ⟨data80_5, verified (by decide +kernel)⟩

private def data80_6 : Record := (3698160658676859375, 1623282375305175679, 495806753, 2656120435839297068, 0)

set_option maxRecDepth 4096 in
private def data80_6_cert : {o : Record // Valid o} :=
  ⟨data80_6, verified (by decide +kernel)⟩

private def data80_7 : Record := (3698160658676859375, 2864681605633962053, 495806753, 2486111109321752326, 0)

set_option maxRecDepth 4096 in
private def data80_7_cert : {o : Record // Valid o} :=
  ⟨data80_7, verified (by decide +kernel)⟩

private def data80_8 : Record := (3698160658676859375, 2142151341786160106, 495806753, 3259370391463726027, 1)

set_option maxRecDepth 4096 in
private def data80_8_cert : {o : Record // Valid o} :=
  ⟨data80_8, verified (by decide +kernel)⟩

private def data80_9 : Record := (3698160658676859375, 2925855133790120317, 495806753, 679005774183835589, 1)

set_option maxRecDepth 4096 in
private def data80_9_cert : {o : Record // Valid o} :=
  ⟨data80_9, verified (by decide +kernel)⟩

private def data80_10 : Record := (3698160658676859375, 1920402494499710544, 495806753, 2706480902108590023, 0)

set_option maxRecDepth 4096 in
private def data80_10_cert : {o : Record // Valid o} :=
  ⟨data80_10, verified (by decide +kernel)⟩

private def data80_11 : Record := (3698160658676859375, 240486527041284108, 495806753, 2484342574800725886, 0)

set_option maxRecDepth 4096 in
private def data80_11_cert : {o : Record // Valid o} :=
  ⟨data80_11, verified (by decide +kernel)⟩

private def data80_12 : Record := (3698160658676859375, 2045829724566882721, 495806753, 478529538940141982, 0)

set_option maxRecDepth 4096 in
private def data80_12_cert : {o : Record // Valid o} :=
  ⟨data80_12, verified (by decide +kernel)⟩

private def data80_13 : Record := (3698160658676859375, 2059805185374813872, 495806753, 692174634143790274, 0)

set_option maxRecDepth 4096 in
private def data80_13_cert : {o : Record // Valid o} :=
  ⟨data80_13, verified (by decide +kernel)⟩

private def data80_14 : Record := (3698160658676859375, 2668494592881307679, 495806753, 426057077818569193, 0)

set_option maxRecDepth 4096 in
private def data80_14_cert : {o : Record // Valid o} :=
  ⟨data80_14, verified (by decide +kernel)⟩

private def data80_15 : Record := (3698160658676859375, 99149895155666053, 495806753, 2726423034674182826, 0)

set_option maxRecDepth 4096 in
private def data80_15_cert : {o : Record // Valid o} :=
  ⟨data80_15, verified (by decide +kernel)⟩

private def data80_16 : Record := (3698160658676859375, 544547655987763851, 495806753, 2277349725331486692, 0)

set_option maxRecDepth 4096 in
private def data80_16_cert : {o : Record // Valid o} :=
  ⟨data80_16, verified (by decide +kernel)⟩

private def data80_17 : Record := (3698160658676859375, 1823470624809545157, 495806753, 748175022378633744, 1)

set_option maxRecDepth 4096 in
private def data80_17_cert : {o : Record // Valid o} :=
  ⟨data80_17, verified (by decide +kernel)⟩

private def data80_18 : Record := (3698160658676859375, 533112294182146299, 495806753, 1279118135103450858, 1)

set_option maxRecDepth 4096 in
private def data80_18_cert : {o : Record // Valid o} :=
  ⟨data80_18, verified (by decide +kernel)⟩

private def data80_19 : Record := (3698160658676859375, 1301464446235911018, 495806753, 2533670357024451231, 0)

set_option maxRecDepth 4096 in
private def data80_19_cert : {o : Record // Valid o} :=
  ⟨data80_19, verified (by decide +kernel)⟩

private def data80_20 : Record := (3698160658676859375, 1170814610915140725, 495806753, 1374242033467671075, 1)

set_option maxRecDepth 4096 in
private def data80_20_cert : {o : Record // Valid o} :=
  ⟨data80_20, verified (by decide +kernel)⟩

private def data80_21 : Record := (3698160658676859375, 514345150059552000, 495806753, 2898370222653693375, 1)

set_option maxRecDepth 4096 in
private def data80_21_cert : {o : Record // Valid o} :=
  ⟨data80_21, verified (by decide +kernel)⟩

private def data80_22 : Record := (3698160658676859375, 1785179643903810000, 495806753, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data80_22_cert : {o : Record // Valid o} :=
  ⟨data80_22, verified (by decide +kernel)⟩

private def data80_23 : Record := (3698160658676859375, 443779279041223125, 495806753, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data80_23_cert : {o : Record // Valid o} :=
  ⟨data80_23, verified (by decide +kernel)⟩

private def runs80 : List Record := [data80_0, data80_1, data80_2, data80_3, data80_4, data80_5, data80_6, data80_7, data80_8, data80_9, data80_10, data80_11, data80_12, data80_13, data80_14, data80_15, data80_16, data80_17, data80_18, data80_19, data80_20, data80_21, data80_22, data80_23]

private lemma cert80 : ∀ o ∈ runs80, Valid o :=
  valid_cons (o := data80_0) data80_0_cert.property (
    valid_cons (o := data80_1) data80_1_cert.property (
    valid_cons (o := data80_2) data80_2_cert.property (
    valid_cons (o := data80_3) data80_3_cert.property (
    valid_cons (o := data80_4) data80_4_cert.property (
    valid_cons (o := data80_5) data80_5_cert.property (
    valid_cons (o := data80_6) data80_6_cert.property (
    valid_cons (o := data80_7) data80_7_cert.property (
    valid_cons (o := data80_8) data80_8_cert.property (
    valid_cons (o := data80_9) data80_9_cert.property (
    valid_cons (o := data80_10) data80_10_cert.property (
    valid_cons (o := data80_11) data80_11_cert.property (
    valid_cons (o := data80_12) data80_12_cert.property (
    valid_cons (o := data80_13) data80_13_cert.property (
    valid_cons (o := data80_14) data80_14_cert.property (
    valid_cons (o := data80_15) data80_15_cert.property (
    valid_cons (o := data80_16) data80_16_cert.property (
    valid_cons (o := data80_17) data80_17_cert.property (
    valid_cons (o := data80_18) data80_18_cert.property (
    valid_cons (o := data80_19) data80_19_cert.property (
    valid_cons (o := data80_20) data80_20_cert.property (
    valid_cons (o := data80_21) data80_21_cert.property (
    valid_cons (o := data80_22) data80_22_cert.property (
    valid_cons (o := data80_23) data80_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row80 : Covered 80 86625 :=
  col25 80 (by decide) runs80 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert80 (by decide +kernel)


private def data86_0 : Record := (3698160658676859375, 1, 532548353, 2654987486573609492, 0)

set_option maxRecDepth 4096 in
private def data86_0_cert : {o : Record // Valid o} :=
  ⟨data86_0, verified (by decide +kernel)⟩

private def data86_1 : Record := (3698160658676859375, 985681416835164782, 532548353, 1080158913147966994, 1)

set_option maxRecDepth 4096 in
private def data86_1_cert : {o : Record // Valid o} :=
  ⟨data86_1, verified (by decide +kernel)⟩

private def data86_2 : Record := (3698160658676859375, 2853236823678600299, 532548353, 2097361464371563108, 0)

set_option maxRecDepth 4096 in
private def data86_2_cert : {o : Record // Valid o} :=
  ⟨data86_2, verified (by decide +kernel)⟩

private def data86_3 : Record := (3698160658676859375, 638754482642170768, 532548353, 141293118253214231, 1)

set_option maxRecDepth 4096 in
private def data86_3_cert : {o : Record // Valid o} :=
  ⟨data86_3, verified (by decide +kernel)⟩

private def data86_4 : Record := (3698160658676859375, 36611396528564721, 532548353, 3229556466014228607, 1)

set_option maxRecDepth 4096 in
private def data86_4_cert : {o : Record // Valid o} :=
  ⟨data86_4, verified (by decide +kernel)⟩

private def data86_5 : Record := (3698160658676859375, 830218244876570247, 532548353, 2481429580893109524, 0)

set_option maxRecDepth 4096 in
private def data86_5_cert : {o : Record // Valid o} :=
  ⟨data86_5, verified (by decide +kernel)⟩

private def data86_6 : Record := (3698160658676859375, 1638200308532497804, 532548353, 1509633554823946193, 0)

set_option maxRecDepth 4096 in
private def data86_6_cert : {o : Record // Valid o} :=
  ⟨data86_6, verified (by decide +kernel)⟩

private def data86_7 : Record := (3698160658676859375, 2457242166921781178, 532548353, 873359464243929076, 1)

set_option maxRecDepth 4096 in
private def data86_7_cert : {o : Record // Valid o} :=
  ⟨data86_7, verified (by decide +kernel)⟩

private def data86_8 : Record := (3698160658676859375, 3509561732641293731, 532548353, 2356849352387694652, 1)

set_option maxRecDepth 4096 in
private def data86_8_cert : {o : Record // Valid o} :=
  ⟨data86_8, verified (by decide +kernel)⟩

private def data86_9 : Record := (3698160658676859375, 372755827608195817, 532548353, 1414461552832051214, 1)

set_option maxRecDepth 4096 in
private def data86_9_cert : {o : Record // Valid o} :=
  ⟨data86_9, verified (by decide +kernel)⟩

private def data86_10 : Record := (3698160658676859375, 989493391372582419, 532548353, 824465852324846148, 1)

set_option maxRecDepth 4096 in
private def data86_10_cert : {o : Record // Valid o} :=
  ⟨data86_10, verified (by decide +kernel)⟩

private def data86_11 : Record := (3698160658676859375, 113709152727568983, 532548353, 896476425651571011, 0)

set_option maxRecDepth 4096 in
private def data86_11_cert : {o : Record // Valid o} :=
  ⟨data86_11, verified (by decide +kernel)⟩

private def data86_12 : Record := (3698160658676859375, 2213785940319958471, 532548353, 304297656614766107, 0)

set_option maxRecDepth 4096 in
private def data86_12_cert : {o : Record // Valid o} :=
  ⟨data86_12, verified (by decide +kernel)⟩

private def data86_13 : Record := (3698160658676859375, 768231798111654872, 532548353, 3168757583298229399, 1)

set_option maxRecDepth 4096 in
private def data86_13_cert : {o : Record // Valid o} :=
  ⟨data86_13, verified (by decide +kernel)⟩

private def data86_14 : Record := (3698160658676859375, 1957935447103326179, 532548353, 2446715913154334818, 1)

set_option maxRecDepth 4096 in
private def data86_14_cert : {o : Record // Valid o} :=
  ⟨data86_14, verified (by decide +kernel)⟩

private def data86_15 : Record := (3698160658676859375, 2163660437906572303, 532548353, 3548613314236459451, 1)

set_option maxRecDepth 4096 in
private def data86_15_cert : {o : Record // Valid o} :=
  ⟨data86_15, verified (by decide +kernel)⟩

private def data86_16 : Record := (3698160658676859375, 1526942839973354226, 532548353, 502950941897585067, 1)

set_option maxRecDepth 4096 in
private def data86_16_cert : {o : Record // Valid o} :=
  ⟨data86_16, verified (by decide +kernel)⟩

private def data86_17 : Record := (3698160658676859375, 868221735890470407, 532548353, 2219153401324459494, 0)

set_option maxRecDepth 4096 in
private def data86_17_cert : {o : Record // Valid o} :=
  ⟨data86_17, verified (by decide +kernel)⟩

private def data86_18 : Record := (3698160658676859375, 3254156679175580799, 532548353, 2937781821786078483, 0)

set_option maxRecDepth 4096 in
private def data86_18_cert : {o : Record // Valid o} :=
  ⟨data86_18, verified (by decide +kernel)⟩

private def data86_19 : Record := (3698160658676859375, 991478814694825518, 532548353, 926609689086726231, 0)

set_option maxRecDepth 4096 in
private def data86_19_cert : {o : Record // Valid o} :=
  ⟨data86_19, verified (by decide +kernel)⟩

private def data86_20 : Record := (3698160658676859375, 3305766309069415725, 532548353, 2426683011431046075, 0)

set_option maxRecDepth 4096 in
private def data86_20_cert : {o : Record // Valid o} :=
  ⟨data86_20, verified (by decide +kernel)⟩

private def data86_21 : Record := (3698160658676859375, 3598581904924442625, 532548353, 808105502531990250, 0)

set_option maxRecDepth 4096 in
private def data86_21_cert : {o : Record // Valid o} :=
  ⟨data86_21, verified (by decide +kernel)⟩

private def data86_22 : Record := (3698160658676859375, 1463600456192778750, 532548353, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data86_22_cert : {o : Record // Valid o} :=
  ⟨data86_22, verified (by decide +kernel)⟩

private def data86_23 : Record := (3698160658676859375, 443779279041223125, 532548353, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data86_23_cert : {o : Record // Valid o} :=
  ⟨data86_23, verified (by decide +kernel)⟩

private def runs86 : List Record := [data86_0, data86_1, data86_2, data86_3, data86_4, data86_5, data86_6, data86_7, data86_8, data86_9, data86_10, data86_11, data86_12, data86_13, data86_14, data86_15, data86_16, data86_17, data86_18, data86_19, data86_20, data86_21, data86_22, data86_23]

private lemma cert86 : ∀ o ∈ runs86, Valid o :=
  valid_cons (o := data86_0) data86_0_cert.property (
    valid_cons (o := data86_1) data86_1_cert.property (
    valid_cons (o := data86_2) data86_2_cert.property (
    valid_cons (o := data86_3) data86_3_cert.property (
    valid_cons (o := data86_4) data86_4_cert.property (
    valid_cons (o := data86_5) data86_5_cert.property (
    valid_cons (o := data86_6) data86_6_cert.property (
    valid_cons (o := data86_7) data86_7_cert.property (
    valid_cons (o := data86_8) data86_8_cert.property (
    valid_cons (o := data86_9) data86_9_cert.property (
    valid_cons (o := data86_10) data86_10_cert.property (
    valid_cons (o := data86_11) data86_11_cert.property (
    valid_cons (o := data86_12) data86_12_cert.property (
    valid_cons (o := data86_13) data86_13_cert.property (
    valid_cons (o := data86_14) data86_14_cert.property (
    valid_cons (o := data86_15) data86_15_cert.property (
    valid_cons (o := data86_16) data86_16_cert.property (
    valid_cons (o := data86_17) data86_17_cert.property (
    valid_cons (o := data86_18) data86_18_cert.property (
    valid_cons (o := data86_19) data86_19_cert.property (
    valid_cons (o := data86_20) data86_20_cert.property (
    valid_cons (o := data86_21) data86_21_cert.property (
    valid_cons (o := data86_22) data86_22_cert.property (
    valid_cons (o := data86_23) data86_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row86 : Covered 86 86625 :=
  col25 86 (by decide) runs86 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert86 (by decide +kernel)


private def data119_0 : Record := (48076088562799171875, 1, 734627153, 5369789615819441117, 0)

set_option maxRecDepth 4096 in
private def data119_0_cert : {o : Record // Valid o} :=
  ⟨data119_0, verified (by decide +kernel)⟩

private def data119_1 : Record := (48076088562799171875, 14499112669417425757, 734627153, 34560036002407134944, 0)

set_option maxRecDepth 4096 in
private def data119_1_cert : {o : Record // Valid o} :=
  ⟨data119_1, verified (by decide +kernel)⟩

private def data119_2 : Record := (48076088562799171875, 14753255179851053499, 734627153, 4775882699543912133, 1)

set_option maxRecDepth 4096 in
private def data119_2_cert : {o : Record // Valid o} :=
  ⟨data119_2, verified (by decide +kernel)⟩

private def data119_3 : Record := (48076088562799171875, 15350296392784024043, 734627153, 13068195784641932281, 0)

set_option maxRecDepth 4096 in
private def data119_3_cert : {o : Record // Valid o} :=
  ⟨data119_3, verified (by decide +kernel)⟩

private def data119_4 : Record := (48076088562799171875, 2240158601435365646, 734627153, 21569207262429869707, 1)

set_option maxRecDepth 4096 in
private def data119_4_cert : {o : Record // Valid o} :=
  ⟨data119_4, verified (by decide +kernel)⟩

private def data119_5 : Record := (48076088562799171875, 10692430108377870972, 734627153, 37750647941237321349, 1)

set_option maxRecDepth 4096 in
private def data119_5_cert : {o : Record // Valid o} :=
  ⟨data119_5, verified (by decide +kernel)⟩

private def data119_6 : Record := (48076088562799171875, 31211540899217146129, 734627153, 44312874442437986093, 1)

set_option maxRecDepth 4096 in
private def data119_6_cert : {o : Record // Valid o} :=
  ⟨data119_6, verified (by decide +kernel)⟩

private def data119_7 : Record := (48076088562799171875, 30690946113906189703, 734627153, 15671760762801890126, 1)

set_option maxRecDepth 4096 in
private def data119_7_cert : {o : Record // Valid o} :=
  ⟨data119_7, verified (by decide +kernel)⟩

private def data119_8 : Record := (48076088562799171875, 6747714689213478906, 734627153, 44642628863759906127, 1)

set_option maxRecDepth 4096 in
private def data119_8_cert : {o : Record // Valid o} :=
  ⟨data119_8, verified (by decide +kernel)⟩

private def data119_9 : Record := (48076088562799171875, 4415720355949199042, 734627153, 29311951777791669289, 0)

set_option maxRecDepth 4096 in
private def data119_9_cert : {o : Record // Valid o} :=
  ⟨data119_9, verified (by decide +kernel)⟩

private def data119_10 : Record := (48076088562799171875, 8224269220959343244, 734627153, 26835488088262622923, 1)

set_option maxRecDepth 4096 in
private def data119_10_cert : {o : Record // Valid o} :=
  ⟨data119_10, verified (by decide +kernel)⟩

private def data119_11 : Record := (48076088562799171875, 31127731223963239383, 734627153, 25482693070547942061, 0)

set_option maxRecDepth 4096 in
private def data119_11_cert : {o : Record // Valid o} :=
  ⟨data119_11, verified (by decide +kernel)⟩

private def data119_12 : Record := (48076088562799171875, 17646310479980722396, 734627153, 21130577025021296957, 0)

set_option maxRecDepth 4096 in
private def data119_12_cert : {o : Record // Valid o} :=
  ⟨data119_12, verified (by decide +kernel)⟩

private def data119_13 : Record := (48076088562799171875, 4785753771639606097, 734627153, 25260716109097409099, 0)

set_option maxRecDepth 4096 in
private def data119_13_cert : {o : Record // Valid o} :=
  ⟨data119_13, verified (by decide +kernel)⟩

private def data119_14 : Record := (48076088562799171875, 33752945829458996754, 734627153, 1734444027753071718, 1)

set_option maxRecDepth 4096 in
private def data119_14_cert : {o : Record // Valid o} :=
  ⟨data119_14, verified (by decide +kernel)⟩

private def data119_15 : Record := (48076088562799171875, 2136656687963014703, 734627153, 9132163168718383876, 1)

set_option maxRecDepth 4096 in
private def data119_15_cert : {o : Record // Valid o} :=
  ⟨data119_15, verified (by decide +kernel)⟩

private def data119_16 : Record := (48076088562799171875, 9601160358890035901, 734627153, 16172957455130182042, 1)

set_option maxRecDepth 4096 in
private def data119_16_cert : {o : Record // Valid o} :=
  ⟨data119_16, verified (by decide +kernel)⟩

private def data119_17 : Record := (48076088562799171875, 19891460100983972382, 734627153, 20388717718131090069, 1)

set_option maxRecDepth 4096 in
private def data119_17_cert : {o : Record // Valid o} :=
  ⟨data119_17, verified (by decide +kernel)⟩

private def data119_18 : Record := (48076088562799171875, 42321015694616175999, 734627153, 5716599953476682133, 0)

set_option maxRecDepth 4096 in
private def data119_18_cert : {o : Record // Valid o} :=
  ⟨data119_18, verified (by decide +kernel)⟩

private def data119_19 : Record := (48076088562799171875, 40468093344919857168, 734627153, 33460782448803048531, 1)

set_option maxRecDepth 4096 in
private def data119_19_cert : {o : Record // Valid o} :=
  ⟨data119_19, verified (by decide +kernel)⟩

private def data119_20 : Record := (48076088562799171875, 25326943707237312150, 734627153, 35262159329941046550, 1)

set_option maxRecDepth 4096 in
private def data119_20_cert : {o : Record // Valid o} :=
  ⟨data119_20, verified (by decide +kernel)⟩

private def data119_21 : Record := (48076088562799171875, 2842267334605221375, 734627153, 14104243390293025875, 0)

set_option maxRecDepth 4096 in
private def data119_21_cert : {o : Record // Valid o} :=
  ⟨data119_21, verified (by decide +kernel)⟩

private def data119_22 : Record := (48076088562799171875, 40934675886771791250, 734627153, 44348232386425826250, 0)

set_option maxRecDepth 4096 in
private def data119_22_cert : {o : Record // Valid o} :=
  ⟨data119_22, verified (by decide +kernel)⟩

private def data119_23 : Record := (48076088562799171875, 835374460990348125, 734627153, 9868706842348777500, 0)

set_option maxRecDepth 4096 in
private def data119_23_cert : {o : Record // Valid o} :=
  ⟨data119_23, verified (by decide +kernel)⟩

private def data119_24 : Record := (48076088562799171875, 22188963952061156250, 734627153, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data119_24_cert : {o : Record // Valid o} :=
  ⟨data119_24, verified (by decide +kernel)⟩

private def runs119 : List Record := [data119_0, data119_1, data119_2, data119_3, data119_4, data119_5, data119_6, data119_7, data119_8, data119_9, data119_10, data119_11, data119_12, data119_13, data119_14, data119_15, data119_16, data119_17, data119_18, data119_19, data119_20, data119_21, data119_22, data119_23, data119_24]

private lemma cert119 : ∀ o ∈ runs119, Valid o :=
  valid_cons (o := data119_0) data119_0_cert.property (
    valid_cons (o := data119_1) data119_1_cert.property (
    valid_cons (o := data119_2) data119_2_cert.property (
    valid_cons (o := data119_3) data119_3_cert.property (
    valid_cons (o := data119_4) data119_4_cert.property (
    valid_cons (o := data119_5) data119_5_cert.property (
    valid_cons (o := data119_6) data119_6_cert.property (
    valid_cons (o := data119_7) data119_7_cert.property (
    valid_cons (o := data119_8) data119_8_cert.property (
    valid_cons (o := data119_9) data119_9_cert.property (
    valid_cons (o := data119_10) data119_10_cert.property (
    valid_cons (o := data119_11) data119_11_cert.property (
    valid_cons (o := data119_12) data119_12_cert.property (
    valid_cons (o := data119_13) data119_13_cert.property (
    valid_cons (o := data119_14) data119_14_cert.property (
    valid_cons (o := data119_15) data119_15_cert.property (
    valid_cons (o := data119_16) data119_16_cert.property (
    valid_cons (o := data119_17) data119_17_cert.property (
    valid_cons (o := data119_18) data119_18_cert.property (
    valid_cons (o := data119_19) data119_19_cert.property (
    valid_cons (o := data119_20) data119_20_cert.property (
    valid_cons (o := data119_21) data119_21_cert.property (
    valid_cons (o := data119_22) data119_22_cert.property (
    valid_cons (o := data119_23) data119_23_cert.property (
    valid_cons (o := data119_24) data119_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row119 : Covered 119 1126125 :=
  col26 119 (by decide) runs119 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert119 (by decide +kernel)


private def data129_0 : Record := (3698160658676859375, 1, 795863153, 3074113289302117367, 0)

set_option maxRecDepth 4096 in
private def data129_0_cert : {o : Record // Valid o} :=
  ⟨data129_0, verified (by decide +kernel)⟩

private def data129_1 : Record := (3698160658676859375, 2968266761271486407, 795863153, 1984649334724208494, 1)

set_option maxRecDepth 4096 in
private def data129_1_cert : {o : Record // Valid o} :=
  ⟨data129_1, verified (by decide +kernel)⟩

private def data129_2 : Record := (3698160658676859375, 1381549392786421799, 795863153, 1984676033452376983, 1)

set_option maxRecDepth 4096 in
private def data129_2_cert : {o : Record // Valid o} :=
  ⟨data129_2, verified (by decide +kernel)⟩

private def data129_3 : Record := (3698160658676859375, 1638733041203152768, 795863153, 162297390046218731, 0)

set_option maxRecDepth 4096 in
private def data129_3_cert : {o : Record // Valid o} :=
  ⟨data129_3, verified (by decide +kernel)⟩

private def data129_4 : Record := (3698160658676859375, 3231309906313346721, 795863153, 2713080800902572357, 1)

set_option maxRecDepth 4096 in
private def data129_4_cert : {o : Record // Valid o} :=
  ⟨data129_4, verified (by decide +kernel)⟩

private def data129_5 : Record := (3698160658676859375, 1336949086118195247, 795863153, 2394127095959195274, 1)

set_option maxRecDepth 4096 in
private def data129_5_cert : {o : Record // Valid o} :=
  ⟨data129_5, verified (by decide +kernel)⟩

private def data129_6 : Record := (3698160658676859375, 1450331241259861054, 795863153, 1037843011587934193, 1)

set_option maxRecDepth 4096 in
private def data129_6_cert : {o : Record // Valid o} :=
  ⟨data129_6, verified (by decide +kernel)⟩

private def data129_7 : Record := (3698160658676859375, 1439936383441419803, 795863153, 2071280453723768701, 0)

set_option maxRecDepth 4096 in
private def data129_7_cert : {o : Record // Valid o} :=
  ⟨data129_7, verified (by decide +kernel)⟩

private def data129_8 : Record := (3698160658676859375, 2992003928040832106, 795863153, 1007250643410050527, 0)

set_option maxRecDepth 4096 in
private def data129_8_cert : {o : Record // Valid o} :=
  ⟨data129_8, verified (by decide +kernel)⟩

private def data129_9 : Record := (3698160658676859375, 2870998271951091067, 795863153, 2209917604165744964, 0)

set_option maxRecDepth 4096 in
private def data129_9_cert : {o : Record // Valid o} :=
  ⟨data129_9, verified (by decide +kernel)⟩

private def data129_10 : Record := (3698160658676859375, 3348993673846291794, 795863153, 1030605072236095773, 1)

set_option maxRecDepth 4096 in
private def data129_10_cert : {o : Record // Valid o} :=
  ⟨data129_10, verified (by decide +kernel)⟩

private def data129_11 : Record := (3698160658676859375, 411059924062311108, 795863153, 745242327659468886, 1)

set_option maxRecDepth 4096 in
private def data129_11_cert : {o : Record // Valid o} :=
  ⟨data129_11, verified (by decide +kernel)⟩

private def data129_12 : Record := (3698160658676859375, 1541593558235985721, 795863153, 1708664131898913482, 1)

set_option maxRecDepth 4096 in
private def data129_12_cert : {o : Record // Valid o} :=
  ⟨data129_12, verified (by decide +kernel)⟩

private def data129_13 : Record := (3698160658676859375, 2445648238234077872, 795863153, 1006490679797024899, 1)

set_option maxRecDepth 4096 in
private def data129_13_cert : {o : Record // Valid o} :=
  ⟨data129_13, verified (by decide +kernel)⟩

private def data129_14 : Record := (3698160658676859375, 1957265374452453554, 795863153, 2537435582992006693, 0)

set_option maxRecDepth 4096 in
private def data129_14_cert : {o : Record // Valid o} :=
  ⟨data129_14, verified (by decide +kernel)⟩

private def data129_15 : Record := (3698160658676859375, 237201566647775428, 795863153, 945926775733033076, 1)

set_option maxRecDepth 4096 in
private def data129_15_cert : {o : Record // Valid o} :=
  ⟨data129_15, verified (by decide +kernel)⟩

private def data129_16 : Record := (3698160658676859375, 1144322075540447226, 795863153, 1587533133219714567, 1)

set_option maxRecDepth 4096 in
private def data129_16_cert : {o : Record // Valid o} :=
  ⟨data129_16, verified (by decide +kernel)⟩

private def data129_17 : Record := (3698160658676859375, 507451650809564907, 795863153, 1398700484646439869, 0)

set_option maxRecDepth 4096 in
private def data129_17_cert : {o : Record // Valid o} :=
  ⟨data129_17, verified (by decide +kernel)⟩

private def data129_18 : Record := (3698160658676859375, 3085047789970449924, 795863153, 3542801740816230108, 0)

set_option maxRecDepth 4096 in
private def data129_18_cert : {o : Record // Valid o} :=
  ⟨data129_18, verified (by decide +kernel)⟩

private def data129_19 : Record := (3698160658676859375, 163424935398181518, 795863153, 75051294615566856, 1)

set_option maxRecDepth 4096 in
private def data129_19_cert : {o : Record // Valid o} :=
  ⟨data129_19, verified (by decide +kernel)⟩

private def data129_20 : Record := (3698160658676859375, 3652821250612100100, 795863153, 2412065775625999200, 0)

set_option maxRecDepth 4096 in
private def data129_20_cert : {o : Record // Valid o} :=
  ⟨data129_20, verified (by decide +kernel)⟩

private def data129_21 : Record := (3698160658676859375, 1449848241582552000, 795863153, 3219949410364724625, 0)

set_option maxRecDepth 4096 in
private def data129_21_cert : {o : Record // Valid o} :=
  ⟨data129_21, verified (by decide +kernel)⟩

private def data129_22 : Record := (3698160658676859375, 981231674626231875, 795863153, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data129_22_cert : {o : Record // Valid o} :=
  ⟨data129_22, verified (by decide +kernel)⟩

private def data129_23 : Record := (3698160658676859375, 443779279041223125, 795863153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data129_23_cert : {o : Record // Valid o} :=
  ⟨data129_23, verified (by decide +kernel)⟩

private def runs129 : List Record := [data129_0, data129_1, data129_2, data129_3, data129_4, data129_5, data129_6, data129_7, data129_8, data129_9, data129_10, data129_11, data129_12, data129_13, data129_14, data129_15, data129_16, data129_17, data129_18, data129_19, data129_20, data129_21, data129_22, data129_23]

private lemma cert129 : ∀ o ∈ runs129, Valid o :=
  valid_cons (o := data129_0) data129_0_cert.property (
    valid_cons (o := data129_1) data129_1_cert.property (
    valid_cons (o := data129_2) data129_2_cert.property (
    valid_cons (o := data129_3) data129_3_cert.property (
    valid_cons (o := data129_4) data129_4_cert.property (
    valid_cons (o := data129_5) data129_5_cert.property (
    valid_cons (o := data129_6) data129_6_cert.property (
    valid_cons (o := data129_7) data129_7_cert.property (
    valid_cons (o := data129_8) data129_8_cert.property (
    valid_cons (o := data129_9) data129_9_cert.property (
    valid_cons (o := data129_10) data129_10_cert.property (
    valid_cons (o := data129_11) data129_11_cert.property (
    valid_cons (o := data129_12) data129_12_cert.property (
    valid_cons (o := data129_13) data129_13_cert.property (
    valid_cons (o := data129_14) data129_14_cert.property (
    valid_cons (o := data129_15) data129_15_cert.property (
    valid_cons (o := data129_16) data129_16_cert.property (
    valid_cons (o := data129_17) data129_17_cert.property (
    valid_cons (o := data129_18) data129_18_cert.property (
    valid_cons (o := data129_19) data129_19_cert.property (
    valid_cons (o := data129_20) data129_20_cert.property (
    valid_cons (o := data129_21) data129_21_cert.property (
    valid_cons (o := data129_22) data129_22_cert.property (
    valid_cons (o := data129_23) data129_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row129 : Covered 129 86625 :=
  col25 129 (by decide) runs129 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert129 (by decide +kernel)


private def data149_0 : Record := (3698160658676859375, 1, 918335153, 1698552513377782367, 0)

set_option maxRecDepth 4096 in
private def data149_0_cert : {o : Record // Valid o} :=
  ⟨data149_0, verified (by decide +kernel)⟩

private def data149_1 : Record := (3698160658676859375, 1452380521618701407, 918335153, 3429908803280862244, 0)

set_option maxRecDepth 4096 in
private def data149_1_cert : {o : Record // Valid o} :=
  ⟨data149_1, verified (by decide +kernel)⟩

private def data149_2 : Record := (3698160658676859375, 2177803591598994299, 918335153, 1315280879858335108, 1)

set_option maxRecDepth 4096 in
private def data149_2_cert : {o : Record // Valid o} :=
  ⟨data149_2, verified (by decide +kernel)⟩

private def data149_3 : Record := (3698160658676859375, 937179968838007768, 918335153, 3253244152204473731, 0)

set_option maxRecDepth 4096 in
private def data149_3_cert : {o : Record // Valid o} :=
  ⟨data149_3, verified (by decide +kernel)⟩

private def data149_4 : Record := (3698160658676859375, 282414833826232971, 918335153, 2484077439956837982, 0)

set_option maxRecDepth 4096 in
private def data149_4_cert : {o : Record // Valid o} :=
  ⟨data149_4, verified (by decide +kernel)⟩

private def data149_5 : Record := (3698160658676859375, 2189621174745929622, 918335153, 3187383601333653399, 1)

set_option maxRecDepth 4096 in
private def data149_5_cert : {o : Record // Valid o} :=
  ⟨data149_5, verified (by decide +kernel)⟩

private def data149_6 : Record := (3698160658676859375, 267337465791981679, 918335153, 1289556452543160443, 0)

set_option maxRecDepth 4096 in
private def data149_6_cert : {o : Record // Valid o} :=
  ⟨data149_6, verified (by decide +kernel)⟩

private def data149_7 : Record := (3698160658676859375, 992945952915405428, 918335153, 983164139611441201, 1)

set_option maxRecDepth 4096 in
private def data149_7_cert : {o : Record // Valid o} :=
  ⟨data149_7, verified (by decide +kernel)⟩

private def data149_8 : Record := (3698160658676859375, 2994333404985001481, 918335153, 1964990494925998027, 1)

set_option maxRecDepth 4096 in
private def data149_8_cert : {o : Record // Valid o} :=
  ⟨data149_8, verified (by decide +kernel)⟩

private def data149_9 : Record := (3698160658676859375, 1703392037413222942, 918335153, 373714363512713714, 1)

set_option maxRecDepth 4096 in
private def data149_9_cert : {o : Record // Valid o} :=
  ⟨data149_9, verified (by decide +kernel)⟩

private def data149_10 : Record := (3698160658676859375, 1103507830651948044, 918335153, 760033076896199523, 1)

set_option maxRecDepth 4096 in
private def data149_10_cert : {o : Record // Valid o} :=
  ⟨data149_10, verified (by decide +kernel)⟩

private def data149_11 : Record := (3698160658676859375, 2239522990327146108, 918335153, 222446448209249511, 1)

set_option maxRecDepth 4096 in
private def data149_11_cert : {o : Record // Valid o} :=
  ⟨data149_11, verified (by decide +kernel)⟩

private def data149_12 : Record := (3698160658676859375, 1887061485605550721, 918335153, 806312003103295982, 0)

set_option maxRecDepth 4096 in
private def data149_12_cert : {o : Record // Valid o} :=
  ⟨data149_12, verified (by decide +kernel)⟩

private def data149_13 : Record := (3698160658676859375, 2642512241977985372, 918335153, 1275884015487879274, 0)

set_option maxRecDepth 4096 in
private def data149_13_cert : {o : Record // Valid o} :=
  ⟨data149_13, verified (by decide +kernel)⟩

private def data149_14 : Record := (3698160658676859375, 446279389088598554, 918335153, 1876643716757506693, 1)

set_option maxRecDepth 4096 in
private def data149_14_cert : {o : Record // Valid o} :=
  ⟨data149_14, verified (by decide +kernel)⟩

private def data149_15 : Record := (3698160658676859375, 3420742717140603553, 918335153, 1810682445959606201, 1)

set_option maxRecDepth 4096 in
private def data149_15_cert : {o : Record // Valid o} :=
  ⟨data149_15, verified (by decide +kernel)⟩

private def data149_16 : Record := (3698160658676859375, 3561428188262998476, 918335153, 603751400009188317, 0)

set_option maxRecDepth 4096 in
private def data149_16_cert : {o : Record // Valid o} :=
  ⟨data149_16, verified (by decide +kernel)⟩

private def data149_17 : Record := (3698160658676859375, 2254169565981794907, 918335153, 1746256588559582994, 1)

set_option maxRecDepth 4096 in
private def data149_17_cert : {o : Record // Valid o} :=
  ⟨data149_17, verified (by decide +kernel)⟩

private def data149_18 : Record := (3698160658676859375, 3204575015324861799, 918335153, 2264921223208160733, 0)

set_option maxRecDepth 4096 in
private def data149_18_cert : {o : Record // Valid o} :=
  ⟨data149_18, verified (by decide +kernel)⟩

private def data149_19 : Record := (3698160658676859375, 3203475874600959018, 918335153, 2382486375269394981, 1)

set_option maxRecDepth 4096 in
private def data149_19_cert : {o : Record // Valid o} :=
  ⟨data149_19, verified (by decide +kernel)⟩

private def data149_20 : Record := (3698160658676859375, 2086688842928506350, 918335153, 2865200085582452325, 0)

set_option maxRecDepth 4096 in
private def data149_20_cert : {o : Record // Valid o} :=
  ⟨data149_20, verified (by decide +kernel)⟩

private def data149_21 : Record := (3698160658676859375, 1493699948997692625, 918335153, 2255211847231630875, 1)

set_option maxRecDepth 4096 in
private def data149_21_cert : {o : Record // Valid o} :=
  ⟨data149_21, verified (by decide +kernel)⟩

private def data149_22 : Record := (3698160658676859375, 3393075582458966250, 918335153, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data149_22_cert : {o : Record // Valid o} :=
  ⟨data149_22, verified (by decide +kernel)⟩

private def data149_23 : Record := (3698160658676859375, 443779279041223125, 918335153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data149_23_cert : {o : Record // Valid o} :=
  ⟨data149_23, verified (by decide +kernel)⟩

private def runs149 : List Record := [data149_0, data149_1, data149_2, data149_3, data149_4, data149_5, data149_6, data149_7, data149_8, data149_9, data149_10, data149_11, data149_12, data149_13, data149_14, data149_15, data149_16, data149_17, data149_18, data149_19, data149_20, data149_21, data149_22, data149_23]

private lemma cert149 : ∀ o ∈ runs149, Valid o :=
  valid_cons (o := data149_0) data149_0_cert.property (
    valid_cons (o := data149_1) data149_1_cert.property (
    valid_cons (o := data149_2) data149_2_cert.property (
    valid_cons (o := data149_3) data149_3_cert.property (
    valid_cons (o := data149_4) data149_4_cert.property (
    valid_cons (o := data149_5) data149_5_cert.property (
    valid_cons (o := data149_6) data149_6_cert.property (
    valid_cons (o := data149_7) data149_7_cert.property (
    valid_cons (o := data149_8) data149_8_cert.property (
    valid_cons (o := data149_9) data149_9_cert.property (
    valid_cons (o := data149_10) data149_10_cert.property (
    valid_cons (o := data149_11) data149_11_cert.property (
    valid_cons (o := data149_12) data149_12_cert.property (
    valid_cons (o := data149_13) data149_13_cert.property (
    valid_cons (o := data149_14) data149_14_cert.property (
    valid_cons (o := data149_15) data149_15_cert.property (
    valid_cons (o := data149_16) data149_16_cert.property (
    valid_cons (o := data149_17) data149_17_cert.property (
    valid_cons (o := data149_18) data149_18_cert.property (
    valid_cons (o := data149_19) data149_19_cert.property (
    valid_cons (o := data149_20) data149_20_cert.property (
    valid_cons (o := data149_21) data149_21_cert.property (
    valid_cons (o := data149_22) data149_22_cert.property (
    valid_cons (o := data149_23) data149_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row149 : Covered 149 86625 :=
  col25 149 (by decide) runs149 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert149 (by decide +kernel)


private def data162_0 : Record := (3698160658676859375, 1, 997941953, 2090754759871089617, 1)

set_option maxRecDepth 4096 in
private def data162_0_cert : {o : Record // Valid o} :=
  ⟨data162_0, verified (by decide +kernel)⟩

private def data162_1 : Record := (3698160658676859375, 1689055379146309907, 997941953, 3292037179010732494, 1)

set_option maxRecDepth 4096 in
private def data162_1_cert : {o : Record // Valid o} :=
  ⟨data162_1, verified (by decide +kernel)⟩

private def data162_2 : Record := (3698160658676859375, 2245157958031722674, 997941953, 1483135006980391483, 0)

set_option maxRecDepth 4096 in
private def data162_2_cert : {o : Record // Valid o} :=
  ⟨data162_2, verified (by decide +kernel)⟩

private def data162_3 : Record := (3698160658676859375, 2024750572813613518, 997941953, 1210461782448345731, 1)

set_option maxRecDepth 4096 in
private def data162_3_cert : {o : Record // Valid o} :=
  ⟨data162_3, verified (by decide +kernel)⟩

private def data162_4 : Record := (3698160658676859375, 1468872198121060596, 997941953, 2713080800902572357, 0)

set_option maxRecDepth 4096 in
private def data162_4_cert : {o : Record // Valid o} :=
  ⟨data162_4, verified (by decide +kernel)⟩

private def data162_5 : Record := (3698160658676859375, 1336949086118195247, 997941953, 61116028999622274, 0)

set_option maxRecDepth 4096 in
private def data162_5_cert : {o : Record // Valid o} :=
  ⟨data162_5, verified (by decide +kernel)⟩

private def data162_6 : Record := (3698160658676859375, 4878732382734304, 997941953, 3173618843418074693, 0)

set_option maxRecDepth 4096 in
private def data162_6_cert : {o : Record // Valid o} :=
  ⟨data162_6, verified (by decide +kernel)⟩

private def data162_7 : Record := (3698160658676859375, 1208889393718370303, 997941953, 758257317004975201, 1)

set_option maxRecDepth 4096 in
private def data162_7_cert : {o : Record // Valid o} :=
  ⟨data162_7, verified (by decide +kernel)⟩

private def data162_8 : Record := (3698160658676859375, 2714465775751559231, 997941953, 2716153073495776402, 1)

set_option maxRecDepth 4096 in
private def data162_8_cert : {o : Record // Valid o} :=
  ⟨data162_8, verified (by decide +kernel)⟩

private def data162_9 : Record := (3698160658676859375, 2656857159524850067, 997941953, 2315579337270798089, 1)

set_option maxRecDepth 4096 in
private def data162_9_cert : {o : Record // Valid o} :=
  ⟨data162_9, verified (by decide +kernel)⟩

private def data162_10 : Record := (3698160658676859375, 3454655406951344919, 997941953, 2175978259094871648, 0)

set_option maxRecDepth 4096 in
private def data162_10_cert : {o : Record // Valid o} :=
  ⟨data162_10, verified (by decide +kernel)⟩

private def data162_11 : Record := (3698160658676859375, 3331550227085979483, 997941953, 614221778609203011, 1)

set_option maxRecDepth 4096 in
private def data162_11_cert : {o : Record // Valid o} :=
  ⟨data162_11, verified (by decide +kernel)⟩

private def data162_12 : Record := (3698160658676859375, 375088024756199221, 997941953, 991573169892619607, 0)

set_option maxRecDepth 4096 in
private def data162_12_cert : {o : Record // Valid o} :=
  ⟨data162_12, verified (by decide +kernel)⟩

private def data162_13 : Record := (3698160658676859375, 3059895113351453372, 997941953, 1684134594777432274, 0)

set_option maxRecDepth 4096 in
private def data162_13_cert : {o : Record // Valid o} :=
  ⟨data162_13, verified (by decide +kernel)⟩

private def data162_14 : Record := (3698160658676859375, 1747350731350414679, 997941953, 1833024028958319193, 1)

set_option maxRecDepth 4096 in
private def data162_14_cert : {o : Record // Valid o} :=
  ⟨data162_14, verified (by decide +kernel)⟩

private def data162_15 : Record := (3698160658676859375, 3230950671290947303, 997941953, 2010997045431968576, 0)

set_option maxRecDepth 4096 in
private def data162_15_cert : {o : Record // Valid o} :=
  ⟨data162_15, verified (by decide +kernel)⟩

private def data162_16 : Record := (3698160658676859375, 1321833787156936476, 997941953, 3164006191147107192, 0)

set_option maxRecDepth 4096 in
private def data162_16_cert : {o : Record // Valid o} :=
  ⟨data162_16, verified (by decide +kernel)⟩

private def data162_17 : Record := (3698160658676859375, 2971483266819403782, 997941953, 1288812282217184619, 1)

set_option maxRecDepth 4096 in
private def data162_17_cert : {o : Record // Valid o} :=
  ⟨data162_17, verified (by decide +kernel)⟩

private def data162_18 : Record := (3698160658676859375, 3418938866582417799, 997941953, 3580839964734049233, 0)

set_option maxRecDepth 4096 in
private def data162_18_cert : {o : Record // Valid o} :=
  ⟨data162_18, verified (by decide +kernel)⟩

private def data162_19 : Record := (3698160658676859375, 3603770965298711268, 997941953, 3456226753977266856, 0)

set_option maxRecDepth 4096 in
private def data162_19_cert : {o : Record // Valid o} :=
  ⟨data162_19, verified (by decide +kernel)⟩

private def data162_20 : Record := (3698160658676859375, 3335836051296940725, 997941953, 2412065775625999200, 1)

set_option maxRecDepth 4096 in
private def data162_20_cert : {o : Record // Valid o} :=
  ⟨data162_20, verified (by decide +kernel)⟩

private def data162_21 : Record := (3698160658676859375, 1449848241582552000, 997941953, 3219949410364724625, 0)

set_option maxRecDepth 4096 in
private def data162_21_cert : {o : Record // Valid o} :=
  ⟨data162_21, verified (by decide +kernel)⟩

private def data162_22 : Record := (3698160658676859375, 981231674626231875, 997941953, 1682138752218973125, 0)

set_option maxRecDepth 4096 in
private def data162_22_cert : {o : Record // Valid o} :=
  ⟨data162_22, verified (by decide +kernel)⟩

private def data162_23 : Record := (3698160658676859375, 443779279041223125, 997941953, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data162_23_cert : {o : Record // Valid o} :=
  ⟨data162_23, verified (by decide +kernel)⟩

private def runs162 : List Record := [data162_0, data162_1, data162_2, data162_3, data162_4, data162_5, data162_6, data162_7, data162_8, data162_9, data162_10, data162_11, data162_12, data162_13, data162_14, data162_15, data162_16, data162_17, data162_18, data162_19, data162_20, data162_21, data162_22, data162_23]

private lemma cert162 : ∀ o ∈ runs162, Valid o :=
  valid_cons (o := data162_0) data162_0_cert.property (
    valid_cons (o := data162_1) data162_1_cert.property (
    valid_cons (o := data162_2) data162_2_cert.property (
    valid_cons (o := data162_3) data162_3_cert.property (
    valid_cons (o := data162_4) data162_4_cert.property (
    valid_cons (o := data162_5) data162_5_cert.property (
    valid_cons (o := data162_6) data162_6_cert.property (
    valid_cons (o := data162_7) data162_7_cert.property (
    valid_cons (o := data162_8) data162_8_cert.property (
    valid_cons (o := data162_9) data162_9_cert.property (
    valid_cons (o := data162_10) data162_10_cert.property (
    valid_cons (o := data162_11) data162_11_cert.property (
    valid_cons (o := data162_12) data162_12_cert.property (
    valid_cons (o := data162_13) data162_13_cert.property (
    valid_cons (o := data162_14) data162_14_cert.property (
    valid_cons (o := data162_15) data162_15_cert.property (
    valid_cons (o := data162_16) data162_16_cert.property (
    valid_cons (o := data162_17) data162_17_cert.property (
    valid_cons (o := data162_18) data162_18_cert.property (
    valid_cons (o := data162_19) data162_19_cert.property (
    valid_cons (o := data162_20) data162_20_cert.property (
    valid_cons (o := data162_21) data162_21_cert.property (
    valid_cons (o := data162_22) data162_22_cert.property (
    valid_cons (o := data162_23) data162_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row162 : Covered 162 86625 :=
  col25 162 (by decide) runs162 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert162 (by decide +kernel)


private def data168_0 : Record := (3698160658676859375, 1, 1034683553, 1999665714804820367, 0)

set_option maxRecDepth 4096 in
private def data168_0_cert : {o : Record // Valid o} :=
  ⟨data168_0, verified (by decide +kernel)⟩

private def data168_1 : Record := (3698160658676859375, 1909605801443640032, 1034683553, 1571034461913819244, 0)

set_option maxRecDepth 4096 in
private def data168_1_cert : {o : Record // Valid o} :=
  ⟨data168_1, verified (by decide +kernel)⟩

private def data168_2 : Record := (3698160658676859375, 1583612492084606924, 1034683553, 1523500851685452358, 1)

set_option maxRecDepth 4096 in
private def data168_2_cert : {o : Record // Valid o} :=
  ⟨data168_2, verified (by decide +kernel)⟩

private def data168_3 : Record := (3698160658676859375, 3615128102285845018, 1034683553, 1269482004276037856, 0)

set_option maxRecDepth 4096 in
private def data168_3_cert : {o : Record // Valid o} :=
  ⟨data168_3, verified (by decide +kernel)⟩

private def data168_4 : Record := (3698160658676859375, 1645414995821329596, 1034683553, 23509412773947357, 1)

set_option maxRecDepth 4096 in
private def data168_4_cert : {o : Record // Valid o} :=
  ⟨data168_4, verified (by decide +kernel)⟩

private def data168_5 : Record := (3698160658676859375, 1673145509634273372, 1034683553, 90066508599789399, 1)

set_option maxRecDepth 4096 in
private def data168_5_cert : {o : Record // Valid o} :=
  ⟨data168_5, verified (by decide +kernel)⟩

private def data168_6 : Record := (3698160658676859375, 1466903010309697054, 1034683553, 2187921556258239443, 1)

set_option maxRecDepth 4096 in
private def data168_6_cert : {o : Record // Valid o} :=
  ⟨data168_6, verified (by decide +kernel)⟩

private def data168_7 : Record := (3698160658676859375, 2248556299705830053, 1034683553, 2682876736748495701, 0)

set_option maxRecDepth 4096 in
private def data168_7_cert : {o : Record // Valid o} :=
  ⟨data168_7, verified (by decide +kernel)⟩

private def data168_8 : Record := (3698160658676859375, 2634769821907052231, 1034683553, 1652842440564229402, 0)

set_option maxRecDepth 4096 in
private def data168_8_cert : {o : Record // Valid o} :=
  ⟨data168_8, verified (by decide +kernel)⟩

private def data168_9 : Record := (3698160658676859375, 2354812167320144317, 1034683553, 960770395797310589, 0)

set_option maxRecDepth 4096 in
private def data168_9_cert : {o : Record // Valid o} :=
  ⟨data168_9, verified (by decide +kernel)⟩

private def data168_10 : Record := (3698160658676859375, 2202167116113185544, 1034683553, 2062648741721799648, 1)

set_option maxRecDepth 4096 in
private def data168_10_cert : {o : Record // Valid o} :=
  ⟨data168_10, verified (by decide +kernel)⟩

private def data168_11 : Record := (3698160658676859375, 632139351084014358, 1034683553, 3367674663558970011, 0)

set_option maxRecDepth 4096 in
private def data168_11_cert : {o : Record // Valid o} :=
  ⟨data168_11, verified (by decide +kernel)⟩

private def data168_12 : Record := (3698160658676859375, 2633308960630978096, 1034683553, 2264447632266884357, 0)

set_option maxRecDepth 4096 in
private def data168_12_cert : {o : Record // Valid o} :=
  ⟨data168_12, verified (by decide +kernel)⟩

private def data168_13 : Record := (3698160658676859375, 3697796852354481872, 1034683553, 1266504854532590149, 0)

set_option maxRecDepth 4096 in
private def data168_13_cert : {o : Record // Valid o} :=
  ⟨data168_13, verified (by decide +kernel)⟩

private def data168_14 : Record := (3698160658676859375, 876001991716917554, 1034683553, 2245786925738928568, 1)

set_option maxRecDepth 4096 in
private def data168_14_cert : {o : Record // Valid o} :=
  ⟨data168_14, verified (by decide +kernel)⟩

private def data168_15 : Record := (3698160658676859375, 1918879743076025428, 1034683553, 1868449761861151451, 0)

set_option maxRecDepth 4096 in
private def data168_15_cert : {o : Record // Valid o} :=
  ⟨data168_15, verified (by decide +kernel)⟩

private def data168_16 : Record := (3698160658676859375, 1017912220298401851, 1034683553, 1550397001568721192, 0)

set_option maxRecDepth 4096 in
private def data168_16_cert : {o : Record // Valid o} :=
  ⟨data168_16, verified (by decide +kernel)⟩

private def data168_17 : Record := (3698160658676859375, 3463340722599969657, 1034683553, 2920580255018525994, 1)

set_option maxRecDepth 4096 in
private def data168_17_cert : {o : Record // Valid o} :=
  ⟨data168_17, verified (by decide +kernel)⟩

private def data168_18 : Record := (3698160658676859375, 190768278921774174, 1034683553, 1380553398884301858, 1)

set_option maxRecDepth 4096 in
private def data168_18_cert : {o : Record // Valid o} :=
  ⟨data168_18, verified (by decide +kernel)⟩

private def data168_19 : Record := (3698160658676859375, 1846678989057985143, 1034683553, 1688376492184026231, 0)

set_option maxRecDepth 4096 in
private def data168_19_cert : {o : Record // Valid o} :=
  ⟨data168_19, verified (by decide +kernel)⟩

private def data168_20 : Record := (3698160658676859375, 325520746074715725, 1034683553, 1374242033467671075, 1)

set_option maxRecDepth 4096 in
private def data168_20_cert : {o : Record // Valid o} :=
  ⟨data168_20, verified (by decide +kernel)⟩

private def data168_21 : Record := (3698160658676859375, 514345150059552000, 1034683553, 2898370222653693375, 1)

set_option maxRecDepth 4096 in
private def data168_21_cert : {o : Record // Valid o} :=
  ⟨data168_21, verified (by decide +kernel)⟩

private def data168_22 : Record := (3698160658676859375, 1785179643903810000, 1034683553, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data168_22_cert : {o : Record // Valid o} :=
  ⟨data168_22, verified (by decide +kernel)⟩

private def data168_23 : Record := (3698160658676859375, 443779279041223125, 1034683553, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data168_23_cert : {o : Record // Valid o} :=
  ⟨data168_23, verified (by decide +kernel)⟩

private def runs168 : List Record := [data168_0, data168_1, data168_2, data168_3, data168_4, data168_5, data168_6, data168_7, data168_8, data168_9, data168_10, data168_11, data168_12, data168_13, data168_14, data168_15, data168_16, data168_17, data168_18, data168_19, data168_20, data168_21, data168_22, data168_23]

private lemma cert168 : ∀ o ∈ runs168, Valid o :=
  valid_cons (o := data168_0) data168_0_cert.property (
    valid_cons (o := data168_1) data168_1_cert.property (
    valid_cons (o := data168_2) data168_2_cert.property (
    valid_cons (o := data168_3) data168_3_cert.property (
    valid_cons (o := data168_4) data168_4_cert.property (
    valid_cons (o := data168_5) data168_5_cert.property (
    valid_cons (o := data168_6) data168_6_cert.property (
    valid_cons (o := data168_7) data168_7_cert.property (
    valid_cons (o := data168_8) data168_8_cert.property (
    valid_cons (o := data168_9) data168_9_cert.property (
    valid_cons (o := data168_10) data168_10_cert.property (
    valid_cons (o := data168_11) data168_11_cert.property (
    valid_cons (o := data168_12) data168_12_cert.property (
    valid_cons (o := data168_13) data168_13_cert.property (
    valid_cons (o := data168_14) data168_14_cert.property (
    valid_cons (o := data168_15) data168_15_cert.property (
    valid_cons (o := data168_16) data168_16_cert.property (
    valid_cons (o := data168_17) data168_17_cert.property (
    valid_cons (o := data168_18) data168_18_cert.property (
    valid_cons (o := data168_19) data168_19_cert.property (
    valid_cons (o := data168_20) data168_20_cert.property (
    valid_cons (o := data168_21) data168_21_cert.property (
    valid_cons (o := data168_22) data168_22_cert.property (
    valid_cons (o := data168_23) data168_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row168 : Covered 168 86625 :=
  col25 168 (by decide) runs168 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert168 (by decide +kernel)


private def data177_0 : Record := (1298054391195577640625, 1, 1089795953, 891351065355917853992, 0)

set_option maxRecDepth 4096 in
private def data177_0_cert : {o : Record // Valid o} :=
  ⟨data177_0, verified (by decide +kernel)⟩

private def data177_1 : Record := (1298054391195577640625, 128701447002252674231, 1089795953, 932867501960236692652, 0)

set_option maxRecDepth 4096 in
private def data177_1_cert : {o : Record // Valid o} :=
  ⟨data177_1, verified (by decide +kernel)⟩

private def data177_2 : Record := (1298054391195577640625, 1289620471487805154942, 1089795953, 956418007760043697214, 1)

set_option maxRecDepth 4096 in
private def data177_2_cert : {o : Record // Valid o} :=
  ⟨data177_2, verified (by decide +kernel)⟩

private def data177_3 : Record := (1298054391195577640625, 1187081777087590674194, 1089795953, 410196037045440844948, 1)

set_option maxRecDepth 4096 in
private def data177_3_cert : {o : Record // Valid o} :=
  ⟨data177_3, verified (by decide +kernel)⟩

private def data177_4 : Record := (1298054391195577640625, 542486187862331993653, 1089795953, 913351558969312587776, 1)

set_option maxRecDepth 4096 in
private def data177_4_cert : {o : Record // Valid o} :=
  ⟨data177_4, verified (by decide +kernel)⟩

private def data177_5 : Record := (1298054391195577640625, 810902897480835250301, 1089795953, 90579655322523848467, 0)

set_option maxRecDepth 4096 in
private def data177_5_cert : {o : Record // Valid o} :=
  ⟨data177_5, verified (by decide +kernel)⟩

private def data177_6 : Record := (1298054391195577640625, 531861253698809445982, 1089795953, 155245119082513122644, 1)

set_option maxRecDepth 4096 in
private def data177_6_cert : {o : Record // Valid o} :=
  ⟨data177_6, verified (by decide +kernel)⟩

private def data177_7 : Record := (1298054391195577640625, 847074583590262730099, 1089795953, 928927512612685830208, 0)

set_option maxRecDepth 4096 in
private def data177_7_cert : {o : Record // Valid o} :=
  ⟨data177_7, verified (by decide +kernel)⟩

private def data177_8 : Record := (1298054391195577640625, 131087637753860242003, 1089795953, 879903248636089375976, 1)

set_option maxRecDepth 4096 in
private def data177_8_cert : {o : Record // Valid o} :=
  ⟨data177_8, verified (by decide +kernel)⟩

private def data177_9 : Record := (1298054391195577640625, 183187012737481044986, 1089795953, 170147303965263027862, 0)

set_option maxRecDepth 4096 in
private def data177_9_cert : {o : Record // Valid o} :=
  ⟨data177_9, verified (by decide +kernel)⟩

private def data177_10 : Record := (1298054391195577640625, 383199237830281709152, 1089795953, 953254767531231916034, 1)

set_option maxRecDepth 4096 in
private def data177_10_cert : {o : Record // Valid o} :=
  ⟨data177_10, verified (by decide +kernel)⟩

private def data177_11 : Record := (1298054391195577640625, 926800626783005370914, 1089795953, 710360107211675276188, 0)

set_option maxRecDepth 4096 in
private def data177_11_cert : {o : Record // Valid o} :=
  ⟨data177_11, verified (by decide +kernel)⟩

private def data177_12 : Record := (1298054391195577640625, 1001841043218344365438, 1089795953, 170903888894124019121, 0)

set_option maxRecDepth 4096 in
private def data177_12_cert : {o : Record // Valid o} :=
  ⟨data177_12, verified (by decide +kernel)⟩

private def data177_13 : Record := (1298054391195577640625, 1059843458844045354551, 1089795953, 452153046019660514467, 0)

set_option maxRecDepth 4096 in
private def data177_13_cert : {o : Record // Valid o} :=
  ⟨data177_13, verified (by decide +kernel)⟩

private def data177_14 : Record := (1298054391195577640625, 747539194360634292607, 1089795953, 79660316898352130894, 1)

set_option maxRecDepth 4096 in
private def data177_14_cert : {o : Record // Valid o} :=
  ⟨data177_14, verified (by decide +kernel)⟩

private def data177_15 : Record := (1298054391195577640625, 296023469857936006724, 1089795953, 337666815802182398458, 1)

set_option maxRecDepth 4096 in
private def data177_15_cert : {o : Record // Valid o} :=
  ⟨data177_15, verified (by decide +kernel)⟩

private def data177_16 : Record := (1298054391195577640625, 7024074797607649123, 1089795953, 728359902318102489641, 1)

set_option maxRecDepth 4096 in
private def data177_16_cert : {o : Record // Valid o} :=
  ⟨data177_16, verified (by decide +kernel)⟩

private def data177_17 : Record := (1298054391195577640625, 422854060808890001081, 1089795953, 1264250435753257290352, 0)

set_option maxRecDepth 4096 in
private def data177_17_cert : {o : Record // Valid o} :=
  ⟨data177_17, verified (by decide +kernel)⟩

private def data177_18 : Record := (1298054391195577640625, 1225469420048874369942, 1089795953, 53744251205404633464, 1)

set_option maxRecDepth 4096 in
private def data177_18_cert : {o : Record // Valid o} :=
  ⟨data177_18, verified (by decide +kernel)⟩

private def data177_19 : Record := (1298054391195577640625, 907293910948746983694, 1089795953, 409742023077683493948, 0)

set_option maxRecDepth 4096 in
private def data177_19_cert : {o : Record // Valid o} :=
  ⟨data177_19, verified (by decide +kernel)⟩

private def data177_20 : Record := (1298054391195577640625, 813887196993898011657, 1089795953, 476780305079504109744, 1)

set_option maxRecDepth 4096 in
private def data177_20_cert : {o : Record // Valid o} :=
  ⟨data177_20, verified (by decide +kernel)⟩

private def data177_21 : Record := (1298054391195577640625, 676932891631560071100, 1089795953, 723524493949228737450, 0)

set_option maxRecDepth 4096 in
private def data177_21_cert : {o : Record // Valid o} :=
  ⟨data177_21, verified (by decide +kernel)⟩

private def data177_22 : Record := (1298054391195577640625, 273174935534850629250, 1089795953, 332899350907448466000, 1)

set_option maxRecDepth 4096 in
private def data177_22_cert : {o : Record // Valid o} :=
  ⟨data177_22, verified (by decide +kernel)⟩

private def data177_23 : Record := (1298054391195577640625, 783056114477470260000, 1089795953, 418242410726189529375, 0)

set_option maxRecDepth 4096 in
private def data177_23_cert : {o : Record // Valid o} :=
  ⟨data177_23, verified (by decide +kernel)⟩

private def data177_24 : Record := (1298054391195577640625, 447785878072356573750, 1089795953, 645764822816085472500, 1)

set_option maxRecDepth 4096 in
private def data177_24_cert : {o : Record // Valid o} :=
  ⟨data177_24, verified (by decide +kernel)⟩

private def data177_25 : Record := (1298054391195577640625, 1249978302632778468750, 1089795953, 192304354251196687500, 0)

set_option maxRecDepth 4096 in
private def data177_25_cert : {o : Record // Valid o} :=
  ⟨data177_25, verified (by decide +kernel)⟩

private def runs177 : List Record := [data177_0, data177_1, data177_2, data177_3, data177_4, data177_5, data177_6, data177_7, data177_8, data177_9, data177_10, data177_11, data177_12, data177_13, data177_14, data177_15, data177_16, data177_17, data177_18, data177_19, data177_20, data177_21, data177_22, data177_23, data177_24, data177_25]

private lemma cert177 : ∀ o ∈ runs177, Valid o :=
  valid_cons (o := data177_0) data177_0_cert.property (
    valid_cons (o := data177_1) data177_1_cert.property (
    valid_cons (o := data177_2) data177_2_cert.property (
    valid_cons (o := data177_3) data177_3_cert.property (
    valid_cons (o := data177_4) data177_4_cert.property (
    valid_cons (o := data177_5) data177_5_cert.property (
    valid_cons (o := data177_6) data177_6_cert.property (
    valid_cons (o := data177_7) data177_7_cert.property (
    valid_cons (o := data177_8) data177_8_cert.property (
    valid_cons (o := data177_9) data177_9_cert.property (
    valid_cons (o := data177_10) data177_10_cert.property (
    valid_cons (o := data177_11) data177_11_cert.property (
    valid_cons (o := data177_12) data177_12_cert.property (
    valid_cons (o := data177_13) data177_13_cert.property (
    valid_cons (o := data177_14) data177_14_cert.property (
    valid_cons (o := data177_15) data177_15_cert.property (
    valid_cons (o := data177_16) data177_16_cert.property (
    valid_cons (o := data177_17) data177_17_cert.property (
    valid_cons (o := data177_18) data177_18_cert.property (
    valid_cons (o := data177_19) data177_19_cert.property (
    valid_cons (o := data177_20) data177_20_cert.property (
    valid_cons (o := data177_21) data177_21_cert.property (
    valid_cons (o := data177_22) data177_22_cert.property (
    valid_cons (o := data177_23) data177_23_cert.property (
    valid_cons (o := data177_24) data177_24_cert.property (
    valid_cons (o := data177_25) data177_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row177 : Covered 177 30405375 :=
  col27 177 (by decide) runs177 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert177 (by decide +kernel)


private def data201_0 : Record := (9086380738369043484375, 1, 1236762353, 5622220508374200042617, 0)

set_option maxRecDepth 4096 in
private def data201_0_cert : {o : Record // Valid o} :=
  ⟨data201_0, verified (by decide +kernel)⟩

private def data201_1 : Record := (9086380738369043484375, 895585273819118432204, 1236762353, 3403575641661969190993, 1)

set_option maxRecDepth 4096 in
private def data201_1_cert : {o : Record // Valid o} :=
  ⟨data201_1, verified (by decide +kernel)⟩

private def data201_2 : Record := (9086380738369043484375, 9084035122623655551205, 1236762353, 8245472106181261625360, 0)

set_option maxRecDepth 4096 in
private def data201_2_cert : {o : Record // Valid o} :=
  ⟨data201_2, verified (by decide +kernel)⟩

private def data201_3 : Record := (9086380738369043484375, 4027266954110115403010, 1236762353, 2351198581545168358420, 0)

set_option maxRecDepth 4096 in
private def data201_3_cert : {o : Record // Valid o} :=
  ⟨data201_3, verified (by decide +kernel)⟩

private def data201_4 : Record := (9086380738369043484375, 9021011231329616346790, 1236762353, 7423771125270031165055, 1)

set_option maxRecDepth 4096 in
private def data201_4_cert : {o : Record // Valid o} :=
  ⟨data201_4, verified (by decide +kernel)⟩

private def data201_5 : Record := (9086380738369043484375, 7690146653650351036295, 1236762353, 7493984448016719643390, 0)

set_option maxRecDepth 4096 in
private def data201_5_cert : {o : Record // Valid o} :=
  ⟨data201_5, verified (by decide +kernel)⟩

private def data201_6 : Record := (9086380738369043484375, 3445683413945911962730, 1236762353, 5690485068583647133160, 0)

set_option maxRecDepth 4096 in
private def data201_6_cert : {o : Record // Valid o} :=
  ⟨data201_6, verified (by decide +kernel)⟩

private def data201_7 : Record := (9086380738369043484375, 3888633283034243708960, 1236762353, 1191656438670289935820, 1)

set_option maxRecDepth 4096 in
private def data201_7_cert : {o : Record // Valid o} :=
  ⟨data201_7, verified (by decide +kernel)⟩

private def data201_8 : Record := (9086380738369043484375, 7861397987814855473830, 1236762353, 4123459589784683884985, 0)

set_option maxRecDepth 4096 in
private def data201_8_cert : {o : Record // Valid o} :=
  ⟨data201_8, verified (by decide +kernel)⟩

private def data201_9 : Record := (9086380738369043484375, 8187295941292360412405, 1236762353, 3756096794574569620135, 1)

set_option maxRecDepth 4096 in
private def data201_9_cert : {o : Record // Valid o} :=
  ⟨data201_9, verified (by decide +kernel)⟩

private def data201_10 : Record := (9086380738369043484375, 5732888516436273876280, 1236762353, 5429644217705713362260, 0)

set_option maxRecDepth 4096 in
private def data201_10_cert : {o : Record // Valid o} :=
  ⟨data201_10, verified (by decide +kernel)⟩

private def data201_11 : Record := (9086380738369043484375, 8291736989594400282935, 1236762353, 4764085244775396137770, 1)

set_option maxRecDepth 4096 in
private def data201_11_cert : {o : Record // Valid o} :=
  ⟨data201_11, verified (by decide +kernel)⟩

private def data201_12 : Record := (9086380738369043484375, 5693825955760556819635, 1236762353, 8504435857432717728545, 0)

set_option maxRecDepth 4096 in
private def data201_12_cert : {o : Record // Valid o} :=
  ⟨data201_12, verified (by decide +kernel)⟩

private def data201_13 : Record := (9086380738369043484375, 2312917344324324734225, 1236762353, 4951602494258962591825, 1)

set_option maxRecDepth 4096 in
private def data201_13_cert : {o : Record // Valid o} :=
  ⟨data201_13, verified (by decide +kernel)⟩

private def data201_14 : Record := (9086380738369043484375, 3594000949081922185855, 1236762353, 6718301854221661863785, 1)

set_option maxRecDepth 4096 in
private def data201_14_cert : {o : Record // Valid o} :=
  ⟨data201_14, verified (by decide +kernel)⟩

private def data201_15 : Record := (9086380738369043484375, 8597814472661820809210, 1236762353, 8482662380365055508820, 0)

set_option maxRecDepth 4096 in
private def data201_15_cert : {o : Record // Valid o} :=
  ⟨data201_15, verified (by decide +kernel)⟩

private def data201_16 : Record := (9086380738369043484375, 841526108430639877075, 1236762353, 2813041822894363258400, 1)

set_option maxRecDepth 4096 in
private def data201_16_cert : {o : Record // Valid o} :=
  ⟨data201_16, verified (by decide +kernel)⟩

private def data201_17 : Record := (9086380738369043484375, 8942397528534601200635, 1236762353, 1982019592890836836795, 1)

set_option maxRecDepth 4096 in
private def data201_17_cert : {o : Record // Valid o} :=
  ⟨data201_17, verified (by decide +kernel)⟩

private def data201_18 : Record := (9086380738369043484375, 3605578578308365301880, 1236762353, 5642105472711180219960, 0)

set_option maxRecDepth 4096 in
private def data201_18_cert : {o : Record // Valid o} :=
  ⟨data201_18, verified (by decide +kernel)⟩

private def data201_19 : Record := (9086380738369043484375, 3440069776332024644385, 1236762353, 3288174575564867474295, 1)

set_option maxRecDepth 4096 in
private def data201_19_cert : {o : Record // Valid o} :=
  ⟨data201_19, verified (by decide +kernel)⟩

private def data201_20 : Record := (9086380738369043484375, 6224409835680155228919, 1236762353, 6473869263094057169148, 0)

set_option maxRecDepth 4096 in
private def data201_20_cert : {o : Record // Valid o} :=
  ⟨data201_20, verified (by decide +kernel)⟩

private def data201_21 : Record := (9086380738369043484375, 9079011464626082025486, 1236762353, 8496157093050139183737, 1)

set_option maxRecDepth 4096 in
private def data201_21_cert : {o : Record // Valid o} :=
  ⟨data201_21, verified (by decide +kernel)⟩

private def data201_22 : Record := (9086380738369043484375, 666387537215240665800, 1236762353, 5481224898877820475, 1)

set_option maxRecDepth 4096 in
private def data201_22_cert : {o : Record // Valid o} :=
  ⟨data201_22, verified (by decide +kernel)⟩

private def data201_23 : Record := (9086380738369043484375, 2107505341670772535875, 1236762353, 320191987326200416125, 0)

set_option maxRecDepth 4096 in
private def data201_23_cert : {o : Record // Valid o} :=
  ⟨data201_23, verified (by decide +kernel)⟩

private def data201_24 : Record := (9086380738369043484375, 7086555282479869428750, 1236762353, 5212058164772329788750, 1)

set_option maxRecDepth 4096 in
private def data201_24_cert : {o : Record // Valid o} :=
  ⟨data201_24, verified (by decide +kernel)⟩

private def data201_25 : Record := (9086380738369043484375, 4679975141582796680625, 1236762353, 8717741962128441742500, 1)

set_option maxRecDepth 4096 in
private def data201_25_cert : {o : Record // Valid o} :=
  ⟨data201_25, verified (by decide +kernel)⟩

private def data201_26 : Record := (9086380738369043484375, 1298054391195577640625, 1236762353, 5192217564782310562500, 1)

set_option maxRecDepth 4096 in
private def data201_26_cert : {o : Record // Valid o} :=
  ⟨data201_26, verified (by decide +kernel)⟩

private def runs201 : List Record := [data201_0, data201_1, data201_2, data201_3, data201_4, data201_5, data201_6, data201_7, data201_8, data201_9, data201_10, data201_11, data201_12, data201_13, data201_14, data201_15, data201_16, data201_17, data201_18, data201_19, data201_20, data201_21, data201_22, data201_23, data201_24, data201_25, data201_26]

private lemma cert201 : ∀ o ∈ runs201, Valid o :=
  valid_cons (o := data201_0) data201_0_cert.property (
    valid_cons (o := data201_1) data201_1_cert.property (
    valid_cons (o := data201_2) data201_2_cert.property (
    valid_cons (o := data201_3) data201_3_cert.property (
    valid_cons (o := data201_4) data201_4_cert.property (
    valid_cons (o := data201_5) data201_5_cert.property (
    valid_cons (o := data201_6) data201_6_cert.property (
    valid_cons (o := data201_7) data201_7_cert.property (
    valid_cons (o := data201_8) data201_8_cert.property (
    valid_cons (o := data201_9) data201_9_cert.property (
    valid_cons (o := data201_10) data201_10_cert.property (
    valid_cons (o := data201_11) data201_11_cert.property (
    valid_cons (o := data201_12) data201_12_cert.property (
    valid_cons (o := data201_13) data201_13_cert.property (
    valid_cons (o := data201_14) data201_14_cert.property (
    valid_cons (o := data201_15) data201_15_cert.property (
    valid_cons (o := data201_16) data201_16_cert.property (
    valid_cons (o := data201_17) data201_17_cert.property (
    valid_cons (o := data201_18) data201_18_cert.property (
    valid_cons (o := data201_19) data201_19_cert.property (
    valid_cons (o := data201_20) data201_20_cert.property (
    valid_cons (o := data201_21) data201_21_cert.property (
    valid_cons (o := data201_22) data201_22_cert.property (
    valid_cons (o := data201_23) data201_23_cert.property (
    valid_cons (o := data201_24) data201_24_cert.property (
    valid_cons (o := data201_25) data201_25_cert.property (
    valid_cons (o := data201_26) data201_26_cert.property (
    valid_empty)))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row201 : Covered 201 212837625 :=
  col28 201 (by decide) runs201 [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert201 (by decide +kernel)


private def data207_0 : Record := (48076088562799171875, 1, 1273503953, 29867345034300335867, 1)

set_option maxRecDepth 4096 in
private def data207_0_cert : {o : Record // Valid o} :=
  ⟨data207_0, verified (by decide +kernel)⟩

private def data207_1 : Record := (48076088562799171875, 2458840780170949882, 1273503953, 44433068343743298944, 0)

set_option maxRecDepth 4096 in
private def data207_1_cert : {o : Record // Valid o} :=
  ⟨data207_1, verified (by decide +kernel)⟩

private def data207_2 : Record := (48076088562799171875, 41933679403794919374, 1273503953, 11198707249223074758, 0)

set_option maxRecDepth 4096 in
private def data207_2_cert : {o : Record // Valid o} :=
  ⟨data207_2, verified (by decide +kernel)⟩

private def data207_3 : Record := (48076088562799171875, 35234425740046954793, 1273503953, 19714083993098429281, 0)

set_option maxRecDepth 4096 in
private def data207_3_cert : {o : Record // Valid o} :=
  ⟨data207_3, verified (by decide +kernel)⟩

private def data207_4 : Record := (48076088562799171875, 22347351607475630771, 1273503953, 35516556032296882207, 0)

set_option maxRecDepth 4096 in
private def data207_4_cert : {o : Record // Valid o} :=
  ⟨data207_4, verified (by decide +kernel)⟩

private def data207_5 : Record := (48076088562799171875, 24639778878244883472, 1273503953, 10573041363509590224, 1)

set_option maxRecDepth 4096 in
private def data207_5_cert : {o : Record // Valid o} :=
  ⟨data207_5, verified (by decide +kernel)⟩

private def data207_6 : Record := (48076088562799171875, 17495239119073183129, 1273503953, 32961517053036456593, 1)

set_option maxRecDepth 4096 in
private def data207_6_cert : {o : Record // Valid o} :=
  ⟨data207_6, verified (by decide +kernel)⟩

private def data207_7 : Record := (48076088562799171875, 15493501639480726453, 1273503953, 34969819697108792876, 1)

set_option maxRecDepth 4096 in
private def data207_7_cert : {o : Record // Valid o} :=
  ⟨data207_7, verified (by decide +kernel)⟩

private def data207_8 : Record := (48076088562799171875, 33737947793568249156, 1273503953, 27022478251161247002, 1)

set_option maxRecDepth 4096 in
private def data207_8_cert : {o : Record // Valid o} :=
  ⟨data207_8, verified (by decide +kernel)⟩

private def data207_9 : Record := (48076088562799171875, 13718179338518076167, 1273503953, 14284505291739669289, 1)

set_option maxRecDepth 4096 in
private def data207_9_cert : {o : Record // Valid o} :=
  ⟨data207_9, verified (by decide +kernel)⟩

private def data207_10 : Record := (48076088562799171875, 41272911297706515119, 1273503953, 656737094154660673, 1)

set_option maxRecDepth 4096 in
private def data207_10_cert : {o : Record // Valid o} :=
  ⟨data207_10, verified (by decide +kernel)⟩

private def data207_11 : Record := (48076088562799171875, 31871589825022813383, 1273503953, 5480222582207351811, 0)

set_option maxRecDepth 4096 in
private def data207_11_cert : {o : Record // Valid o} :=
  ⟨data207_11, verified (by decide +kernel)⟩

private def data207_12 : Record := (48076088562799171875, 38027754384391436521, 1273503953, 45211120803514248707, 0)

set_option maxRecDepth 4096 in
private def data207_12_cert : {o : Record // Valid o} :=
  ⟨data207_12, verified (by decide +kernel)⟩

private def data207_13 : Record := (48076088562799171875, 25020210465108624097, 1273503953, 36659503876470540224, 1)

set_option maxRecDepth 4096 in
private def data207_13_cert : {o : Record // Valid o} :=
  ⟨data207_13, verified (by decide +kernel)⟩

private def data207_14 : Record := (48076088562799171875, 31690428799248359754, 1273503953, 3988561000660871718, 0)

set_option maxRecDepth 4096 in
private def data207_14_cert : {o : Record // Valid o} :=
  ⟨data207_14, verified (by decide +kernel)⟩

private def data207_15 : Record := (48076088562799171875, 4390773660870814703, 1273503953, 47838638847464133751, 1)

set_option maxRecDepth 4096 in
private def data207_15_cert : {o : Record // Valid o} :=
  ⟨data207_15, verified (by decide +kernel)⟩

private def data207_16 : Record := (48076088562799171875, 34846331240052017651, 1273503953, 3611890623601466542, 0)

set_option maxRecDepth 4096 in
private def data207_16_cert : {o : Record // Valid o} :=
  ⟨data207_16, verified (by decide +kernel)⟩

private def data207_17 : Record := (48076088562799171875, 20791698067039025007, 1273503953, 33338619727486401069, 0)

set_option maxRecDepth 4096 in
private def data207_17_cert : {o : Record // Valid o} :=
  ⟨data207_17, verified (by decide +kernel)⟩

private def data207_18 : Record := (48076088562799171875, 37963525821363785124, 1273503953, 36565599550827992508, 1)

set_option maxRecDepth 4096 in
private def data207_18_cert : {o : Record // Valid o} :=
  ⟨data207_18, verified (by decide +kernel)⟩

private def data207_19 : Record := (48076088562799171875, 34779265634543796918, 1273503953, 7890643037380192281, 0)

set_option maxRecDepth 4096 in
private def data207_19_cert : {o : Record // Valid o} :=
  ⟨data207_19, verified (by decide +kernel)⟩

private def data207_20 : Record := (48076088562799171875, 47832892858613627775, 1273503953, 34205541998890515300, 1)

set_option maxRecDepth 4096 in
private def data207_20_cert : {o : Record // Valid o} :=
  ⟨data207_20, verified (by decide +kernel)⟩

private def data207_21 : Record := (48076088562799171875, 1785650003554690125, 1273503953, 3009761414262447750, 1)

set_option maxRecDepth 4096 in
private def data207_21_cert : {o : Record // Valid o} :=
  ⟨data207_21, verified (by decide +kernel)⟩

private def data207_22 : Record := (48076088562799171875, 29840193910741213125, 1273503953, 11064786458334091875, 0)

set_option maxRecDepth 4096 in
private def data207_22_cert : {o : Record // Valid o} :=
  ⟨data207_22, verified (by decide +kernel)⟩

private def data207_23 : Record := (48076088562799171875, 15628017095697785625, 1273503953, 9868706842348777500, 0)

set_option maxRecDepth 4096 in
private def data207_23_cert : {o : Record // Valid o} :=
  ⟨data207_23, verified (by decide +kernel)⟩

private def data207_24 : Record := (48076088562799171875, 22188963952061156250, 1273503953, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data207_24_cert : {o : Record // Valid o} :=
  ⟨data207_24, verified (by decide +kernel)⟩

private def runs207 : List Record := [data207_0, data207_1, data207_2, data207_3, data207_4, data207_5, data207_6, data207_7, data207_8, data207_9, data207_10, data207_11, data207_12, data207_13, data207_14, data207_15, data207_16, data207_17, data207_18, data207_19, data207_20, data207_21, data207_22, data207_23, data207_24]

private lemma cert207 : ∀ o ∈ runs207, Valid o :=
  valid_cons (o := data207_0) data207_0_cert.property (
    valid_cons (o := data207_1) data207_1_cert.property (
    valid_cons (o := data207_2) data207_2_cert.property (
    valid_cons (o := data207_3) data207_3_cert.property (
    valid_cons (o := data207_4) data207_4_cert.property (
    valid_cons (o := data207_5) data207_5_cert.property (
    valid_cons (o := data207_6) data207_6_cert.property (
    valid_cons (o := data207_7) data207_7_cert.property (
    valid_cons (o := data207_8) data207_8_cert.property (
    valid_cons (o := data207_9) data207_9_cert.property (
    valid_cons (o := data207_10) data207_10_cert.property (
    valid_cons (o := data207_11) data207_11_cert.property (
    valid_cons (o := data207_12) data207_12_cert.property (
    valid_cons (o := data207_13) data207_13_cert.property (
    valid_cons (o := data207_14) data207_14_cert.property (
    valid_cons (o := data207_15) data207_15_cert.property (
    valid_cons (o := data207_16) data207_16_cert.property (
    valid_cons (o := data207_17) data207_17_cert.property (
    valid_cons (o := data207_18) data207_18_cert.property (
    valid_cons (o := data207_19) data207_19_cert.property (
    valid_cons (o := data207_20) data207_20_cert.property (
    valid_cons (o := data207_21) data207_21_cert.property (
    valid_cons (o := data207_22) data207_22_cert.property (
    valid_cons (o := data207_23) data207_23_cert.property (
    valid_cons (o := data207_24) data207_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row207 : Covered 207 1126125 :=
  col26 207 (by decide) runs207 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert207 (by decide +kernel)


private def data264_0 : Record := (3698160658676859375, 1, 1622549153, 3275664089288277992, 1)

set_option maxRecDepth 4096 in
private def data264_0_cert : {o : Record // Valid o} :=
  ⟨data264_0, verified (by decide +kernel)⟩

private def data264_1 : Record := (3698160658676859375, 453935148679937657, 1622549153, 3459486663922566619, 0)

set_option maxRecDepth 4096 in
private def data264_1_cert : {o : Record // Valid o} :=
  ⟨data264_1, verified (by decide +kernel)⟩

private def data264_2 : Record := (3698160658676859375, 646260668261692424, 1622549153, 3134091930099520108, 1)

set_option maxRecDepth 4096 in
private def data264_2_cert : {o : Record // Valid o} :=
  ⟨data264_2, verified (by decide +kernel)⟩

private def data264_3 : Record := (3698160658676859375, 762200055270799018, 1622549153, 1892226365808080606, 1)

set_option maxRecDepth 4096 in
private def data264_3_cert : {o : Record // Valid o} :=
  ⟨data264_3, verified (by decide +kernel)⟩

private def data264_4 : Record := (3698160658676859375, 1575887069626352346, 1622549153, 3458559826959962982, 1)

set_option maxRecDepth 4096 in
private def data264_4_cert : {o : Record // Valid o} :=
  ⟨data264_4, verified (by decide +kernel)⟩

private def data264_5 : Record := (3698160658676859375, 3675706814925695247, 1622549153, 2161170120757619649, 1)

set_option maxRecDepth 4096 in
private def data264_5_cert : {o : Record // Valid o} :=
  ⟨data264_5, verified (by decide +kernel)⟩

private def data264_6 : Record := (3698160658676859375, 2348748317368913554, 1622549153, 3621251504241047318, 0)

set_option maxRecDepth 4096 in
private def data264_6_cert : {o : Record // Valid o} :=
  ⟨data264_6, verified (by decide +kernel)⟩

private def data264_7 : Record := (3698160658676859375, 3608215379231201678, 1622549153, 1318868681541698701, 0)

set_option maxRecDepth 4096 in
private def data264_7_cert : {o : Record // Valid o} :=
  ⟨data264_7, verified (by decide +kernel)⟩

private def data264_8 : Record := (3698160658676859375, 394896997261846481, 1622549153, 75673323788977402, 1)

set_option maxRecDepth 4096 in
private def data264_8_cert : {o : Record // Valid o} :=
  ⟨data264_8, verified (by decide +kernel)⟩

private def data264_9 : Record := (3698160658676859375, 3310517670843414817, 1622549153, 1794370471993698089, 1)

set_option maxRecDepth 4096 in
private def data264_9_cert : {o : Record // Valid o} :=
  ⟨data264_9, verified (by decide +kernel)⟩

private def data264_10 : Record := (3698160658676859375, 3547370445486213669, 1622549153, 3625957934718475773, 1)

set_option maxRecDepth 4096 in
private def data264_10_cert : {o : Record // Valid o} :=
  ⟨data264_10, verified (by decide +kernel)⟩

private def data264_11 : Record := (3698160658676859375, 2623441208452462983, 1622549153, 2080255355499835761, 0)

set_option maxRecDepth 4096 in
private def data264_11_cert : {o : Record // Valid o} :=
  ⟨data264_11, verified (by decide +kernel)⟩

private def data264_12 : Record := (3698160658676859375, 496920597014721346, 1622549153, 280685484338448482, 0)

set_option maxRecDepth 4096 in
private def data264_12_cert : {o : Record // Valid o} :=
  ⟨data264_12, verified (by decide +kernel)⟩

private def data264_13 : Record := (3698160658676859375, 1362636355672719122, 1622549153, 2945487891101928649, 1)

set_option maxRecDepth 4096 in
private def data264_13_cert : {o : Record // Valid o} :=
  ⟨data264_13, verified (by decide +kernel)⟩

private def data264_14 : Record := (3698160658676859375, 3013381543132526054, 1622549153, 1132092769163928568, 0)

set_option maxRecDepth 4096 in
private def data264_14_cert : {o : Record // Valid o} :=
  ⟨data264_14, verified (by decide +kernel)⟩

private def data264_15 : Record := (3698160658676859375, 220496154299150428, 1622549153, 1677957944849780576, 0)

set_option maxRecDepth 4096 in
private def data264_15_cert : {o : Record // Valid o} :=
  ⟨data264_15, verified (by decide +kernel)⟩

private def data264_16 : Record := (3698160658676859375, 174906996949738476, 1622549153, 3227670517607717067, 0)

set_option maxRecDepth 4096 in
private def data264_16_cert : {o : Record // Valid o} :=
  ⟨data264_16, verified (by decide +kernel)⟩

private def data264_17 : Record := (3698160658676859375, 3615159510024273657, 1622549153, 1855426458257847369, 0)

set_option maxRecDepth 4096 in
private def data264_17_cert : {o : Record // Valid o} :=
  ⟨data264_17, verified (by decide +kernel)⟩

private def data264_18 : Record := (3698160658676859375, 3530079974937819924, 1622549153, 584941430368687608, 0)

set_option maxRecDepth 4096 in
private def data264_18_cert : {o : Record // Valid o} :=
  ⟨data264_18, verified (by decide +kernel)⟩

private def data264_19 : Record := (3698160658676859375, 2353755075488148393, 1622549153, 3631215948329113731, 0)

set_option maxRecDepth 4096 in
private def data264_19_cert : {o : Record // Valid o} :=
  ⟨data264_19, verified (by decide +kernel)⟩

private def data264_20 : Record := (3698160658676859375, 2326829145439990725, 1622549153, 3581444640029749200, 0)

set_option maxRecDepth 4096 in
private def data264_20_cert : {o : Record // Valid o} :=
  ⟨data264_20, verified (by decide +kernel)⟩

private def data264_21 : Record := (3698160658676859375, 3233151009798270750, 1622549153, 1129684690243021500, 0)

set_option maxRecDepth 4096 in
private def data264_21_cert : {o : Record // Valid o} :=
  ⟨data264_21, verified (by decide +kernel)⟩

private def data264_22 : Record := (3698160658676859375, 659652486915200625, 1622549153, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data264_22_cert : {o : Record // Valid o} :=
  ⟨data264_22, verified (by decide +kernel)⟩

private def data264_23 : Record := (3698160658676859375, 443779279041223125, 1622549153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data264_23_cert : {o : Record // Valid o} :=
  ⟨data264_23, verified (by decide +kernel)⟩

private def runs264 : List Record := [data264_0, data264_1, data264_2, data264_3, data264_4, data264_5, data264_6, data264_7, data264_8, data264_9, data264_10, data264_11, data264_12, data264_13, data264_14, data264_15, data264_16, data264_17, data264_18, data264_19, data264_20, data264_21, data264_22, data264_23]

private lemma cert264 : ∀ o ∈ runs264, Valid o :=
  valid_cons (o := data264_0) data264_0_cert.property (
    valid_cons (o := data264_1) data264_1_cert.property (
    valid_cons (o := data264_2) data264_2_cert.property (
    valid_cons (o := data264_3) data264_3_cert.property (
    valid_cons (o := data264_4) data264_4_cert.property (
    valid_cons (o := data264_5) data264_5_cert.property (
    valid_cons (o := data264_6) data264_6_cert.property (
    valid_cons (o := data264_7) data264_7_cert.property (
    valid_cons (o := data264_8) data264_8_cert.property (
    valid_cons (o := data264_9) data264_9_cert.property (
    valid_cons (o := data264_10) data264_10_cert.property (
    valid_cons (o := data264_11) data264_11_cert.property (
    valid_cons (o := data264_12) data264_12_cert.property (
    valid_cons (o := data264_13) data264_13_cert.property (
    valid_cons (o := data264_14) data264_14_cert.property (
    valid_cons (o := data264_15) data264_15_cert.property (
    valid_cons (o := data264_16) data264_16_cert.property (
    valid_cons (o := data264_17) data264_17_cert.property (
    valid_cons (o := data264_18) data264_18_cert.property (
    valid_cons (o := data264_19) data264_19_cert.property (
    valid_cons (o := data264_20) data264_20_cert.property (
    valid_cons (o := data264_21) data264_21_cert.property (
    valid_cons (o := data264_22) data264_22_cert.property (
    valid_cons (o := data264_23) data264_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row264 : Covered 264 86625 :=
  col25 264 (by decide) runs264 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert264 (by decide +kernel)


private def data267_0 : Record := (48076088562799171875, 1, 1640919953, 39729357371957190242, 1)

set_option maxRecDepth 4096 in
private def data267_0_cert : {o : Record // Valid o} :=
  ⟨data267_0, verified (by decide +kernel)⟩

private def data267_1 : Record := (48076088562799171875, 9166453631098688632, 1640919953, 47744248125364260194, 1)

set_option maxRecDepth 4096 in
private def data267_1_cert : {o : Record // Valid o} :=
  ⟨data267_1, verified (by decide +kernel)⟩

private def data267_2 : Record := (48076088562799171875, 44978825493764027499, 1640919953, 47596960836777683508, 0)

set_option maxRecDepth 4096 in
private def data267_2_cert : {o : Record // Valid o} :=
  ⟨data267_2, verified (by decide +kernel)⟩

private def data267_3 : Record := (48076088562799171875, 11357045761910269793, 1640919953, 18734673509452459906, 1)

set_option maxRecDepth 4096 in
private def data267_3_cert : {o : Record // Valid o} :=
  ⟨data267_3, verified (by decide +kernel)⟩

private def data267_4 : Record := (48076088562799171875, 32351332107741883271, 1640919953, 30204234905434132207, 0)

set_option maxRecDepth 4096 in
private def data267_4_cert : {o : Record // Valid o} :=
  ⟨data267_4, verified (by decide +kernel)⟩

private def data267_5 : Record := (48076088562799171875, 18757385554985305347, 1640919953, 33183065233817839599, 1)

set_option maxRecDepth 4096 in
private def data267_5_cert : {o : Record // Valid o} :=
  ⟨data267_5, verified (by decide +kernel)⟩

private def data267_6 : Record := (48076088562799171875, 44057763551066107504, 1640919953, 33392990011647525968, 1)

set_option maxRecDepth 4096 in
private def data267_6_cert : {o : Record // Valid o} :=
  ⟨data267_6, verified (by decide +kernel)⟩

private def data267_7 : Record := (48076088562799171875, 43706492969163886453, 1640919953, 5752220553487154126, 0)

set_option maxRecDepth 4096 in
private def data267_7_cert : {o : Record // Valid o} :=
  ⟨data267_7, verified (by decide +kernel)⟩

private def data267_8 : Record := (48076088562799171875, 7294700005744507281, 1640919953, 34486205907341667627, 0)

set_option maxRecDepth 4096 in
private def data267_8_cert : {o : Record // Valid o} :=
  ⟨data267_8, verified (by decide +kernel)⟩

private def data267_9 : Record := (48076088562799171875, 38018039194951487417, 1640919953, 27791527234450841164, 1)

set_option maxRecDepth 4096 in
private def data267_9_cert : {o : Record // Valid o} :=
  ⟨data267_9, verified (by decide +kernel)⟩

private def data267_10 : Record := (48076088562799171875, 26276323420576280744, 1640919953, 3140163693901253173, 1)

set_option maxRecDepth 4096 in
private def data267_10_cert : {o : Record // Valid o} :=
  ⟨data267_10, verified (by decide +kernel)⟩

private def data267_11 : Record := (48076088562799171875, 5585372913276146508, 1640919953, 24526313782059943686, 1)

set_option maxRecDepth 4096 in
private def data267_11_cert : {o : Record // Valid o} :=
  ⟨data267_11, verified (by decide +kernel)⟩

private def data267_12 : Record := (48076088562799171875, 37957424598403725271, 1640919953, 14503705144288318082, 0)

set_option maxRecDepth 4096 in
private def data267_12_cert : {o : Record // Valid o} :=
  ⟨data267_12, verified (by decide +kernel)⟩

private def data267_13 : Record := (48076088562799171875, 12403085838208705972, 1640919953, 15262710577981181474, 0)

set_option maxRecDepth 4096 in
private def data267_13_cert : {o : Record // Valid o} :=
  ⟨data267_13, verified (by decide +kernel)⟩

private def data267_14 : Record := (48076088562799171875, 5961086808143107254, 1640919953, 17496975061067762343, 0)

set_option maxRecDepth 4096 in
private def data267_14_cert : {o : Record // Valid o} :=
  ⟨data267_14, verified (by decide +kernel)⟩

private def data267_15 : Record := (48076088562799171875, 30630800107473533453, 1640919953, 9146175297365025001, 1)

set_option maxRecDepth 4096 in
private def data267_15_cert : {o : Record // Valid o} :=
  ⟨data267_15, verified (by decide +kernel)⟩

private def data267_16 : Record := (48076088562799171875, 32296444941511812026, 1640919953, 16520246272445747167, 0)

set_option maxRecDepth 4096 in
private def data267_16_cert : {o : Record // Valid o} :=
  ⟨data267_16, verified (by decide +kernel)⟩

private def data267_17 : Record := (48076088562799171875, 20170340254731918132, 1640919953, 41598026173831830444, 0)

set_option maxRecDepth 4096 in
private def data267_17_cert : {o : Record // Valid o} :=
  ⟨data267_17, verified (by decide +kernel)⟩

private def data267_18 : Record := (48076088562799171875, 14564922961138692624, 1640919953, 21779472026936518758, 0)

set_option maxRecDepth 4096 in
private def data267_18_cert : {o : Record // Valid o} :=
  ⟨data267_18, verified (by decide +kernel)⟩

private def data267_19 : Record := (48076088562799171875, 34130928581293660668, 1640919953, 7748647032416879781, 0)

set_option maxRecDepth 4096 in
private def data267_19_cert : {o : Record // Valid o} :=
  ⟨data267_19, verified (by decide +kernel)⟩

private def data267_20 : Record := (48076088562799171875, 24317936801380362150, 1640919953, 31014808240303140300, 0)

set_option maxRecDepth 4096 in
private def data267_20_cert : {o : Record // Valid o} :=
  ⟨data267_20, verified (by decide +kernel)⟩

private def data267_21 : Record := (48076088562799171875, 5055734470798033875, 1640919953, 9222086631407369625, 1)

set_option maxRecDepth 4096 in
private def data267_21_cert : {o : Record // Valid o} :=
  ⟨data267_21, verified (by decide +kernel)⟩

private def data267_22 : Record := (48076088562799171875, 37002639455214181875, 1640919953, 47564024263536138750, 1)

set_option maxRecDepth 4096 in
private def data267_22_cert : {o : Record // Valid o} :=
  ⟨data267_22, verified (by decide +kernel)⟩

private def data267_23 : Record := (48076088562799171875, 18683019378952582500, 1640919953, 9868706842348777500, 1)

set_option maxRecDepth 4096 in
private def data267_23_cert : {o : Record // Valid o} :=
  ⟨data267_23, verified (by decide +kernel)⟩

private def data267_24 : Record := (48076088562799171875, 22188963952061156250, 1640919953, 36981606586768593750, 1)

set_option maxRecDepth 4096 in
private def data267_24_cert : {o : Record // Valid o} :=
  ⟨data267_24, verified (by decide +kernel)⟩

private def runs267 : List Record := [data267_0, data267_1, data267_2, data267_3, data267_4, data267_5, data267_6, data267_7, data267_8, data267_9, data267_10, data267_11, data267_12, data267_13, data267_14, data267_15, data267_16, data267_17, data267_18, data267_19, data267_20, data267_21, data267_22, data267_23, data267_24]

private lemma cert267 : ∀ o ∈ runs267, Valid o :=
  valid_cons (o := data267_0) data267_0_cert.property (
    valid_cons (o := data267_1) data267_1_cert.property (
    valid_cons (o := data267_2) data267_2_cert.property (
    valid_cons (o := data267_3) data267_3_cert.property (
    valid_cons (o := data267_4) data267_4_cert.property (
    valid_cons (o := data267_5) data267_5_cert.property (
    valid_cons (o := data267_6) data267_6_cert.property (
    valid_cons (o := data267_7) data267_7_cert.property (
    valid_cons (o := data267_8) data267_8_cert.property (
    valid_cons (o := data267_9) data267_9_cert.property (
    valid_cons (o := data267_10) data267_10_cert.property (
    valid_cons (o := data267_11) data267_11_cert.property (
    valid_cons (o := data267_12) data267_12_cert.property (
    valid_cons (o := data267_13) data267_13_cert.property (
    valid_cons (o := data267_14) data267_14_cert.property (
    valid_cons (o := data267_15) data267_15_cert.property (
    valid_cons (o := data267_16) data267_16_cert.property (
    valid_cons (o := data267_17) data267_17_cert.property (
    valid_cons (o := data267_18) data267_18_cert.property (
    valid_cons (o := data267_19) data267_19_cert.property (
    valid_cons (o := data267_20) data267_20_cert.property (
    valid_cons (o := data267_21) data267_21_cert.property (
    valid_cons (o := data267_22) data267_22_cert.property (
    valid_cons (o := data267_23) data267_23_cert.property (
    valid_cons (o := data267_24) data267_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row267 : Covered 267 1126125 :=
  col26 267 (by decide) runs267 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert267 (by decide +kernel)


private def data284_0 : Record := (3698160658676859375, 1, 1745021153, 452996968664302367, 1)

set_option maxRecDepth 4096 in
private def data284_0_cert : {o : Record // Valid o} :=
  ⟨data284_0, verified (by decide +kernel)⟩

private def data284_1 : Record := (3698160658676859375, 706734441437824532, 1745021153, 1528164661513392244, 1)

set_option maxRecDepth 4096 in
private def data284_1_cert : {o : Record // Valid o} :=
  ⟨data284_1, verified (by decide +kernel)⟩

private def data284_2 : Record := (3698160658676859375, 638566897796686799, 1745021153, 2786275964216509483, 1)

set_option maxRecDepth 4096 in
private def data284_2_cert : {o : Record // Valid o} :=
  ⟨data284_2, verified (by decide +kernel)⟩

private def data284_3 : Record := (3698160658676859375, 2954859672304935268, 1745021153, 2732118813989116856, 1)

set_option maxRecDepth 4096 in
private def data284_3_cert : {o : Record // Valid o} :=
  ⟨data284_3, verified (by decide +kernel)⟩

private def data284_4 : Record := (3698160658676859375, 556467123405426096, 1745021153, 3229556466014228607, 1)

set_option maxRecDepth 4096 in
private def data284_4_cert : {o : Record // Valid o} :=
  ⟨data284_4, verified (by decide +kernel)⟩

private def data284_5 : Record := (3698160658676859375, 830218244876570247, 1745021153, 3276005813843109024, 1)

set_option maxRecDepth 4096 in
private def data284_5_cert : {o : Record // Valid o} :=
  ⟨data284_5, verified (by decide +kernel)⟩

private def data284_6 : Record := (3698160658676859375, 361806572623456054, 1745021153, 3229806569774211068, 0)

set_option maxRecDepth 4096 in
private def data284_6_cert : {o : Record // Valid o} :=
  ⟨data284_6, verified (by decide +kernel)⟩

private def data284_7 : Record := (3698160658676859375, 1070960228583484178, 1745021153, 391541961284886826, 0)

set_option maxRecDepth 4096 in
private def data284_7_cert : {o : Record // Valid o} :=
  ⟨data284_7, verified (by decide +kernel)⟩

private def data284_8 : Record := (3698160658676859375, 1844332818905656481, 1745021153, 1515781956871471777, 0)

set_option maxRecDepth 4096 in
private def data284_8_cert : {o : Record // Valid o} :=
  ⟨data284_8, verified (by decide +kernel)⟩

private def data284_9 : Record := (3698160658676859375, 2786069811727609192, 1745021153, 2048431951462369964, 0)

set_option maxRecDepth 4096 in
private def data284_9_cert : {o : Record // Valid o} :=
  ⟨data284_9, verified (by decide +kernel)⟩

private def data284_10 : Record := (3698160658676859375, 1623463790002901169, 1745021153, 300383656123782648, 1)

set_option maxRecDepth 4096 in
private def data284_10_cert : {o : Record // Valid o} :=
  ⟨data284_10, verified (by decide +kernel)⟩

private def data284_11 : Record := (3698160658676859375, 2844008336162141733, 1745021153, 110353131349975761, 1)

set_option maxRecDepth 4096 in
private def data284_11_cert : {o : Record // Valid o} :=
  ⟨data284_11, verified (by decide +kernel)⟩

private def data284_12 : Record := (3698160658676859375, 2611074056794958221, 1745021153, 3398073201930721607, 0)

set_option maxRecDepth 4096 in
private def data284_12_cert : {o : Record // Valid o} :=
  ⟨data284_12, verified (by decide +kernel)⟩

private def data284_13 : Record := (3698160658676859375, 755552390139048497, 1745021153, 3536460414503814274, 0)

set_option maxRecDepth 4096 in
private def data284_13_cert : {o : Record // Valid o} :=
  ⟨data284_13, verified (by decide +kernel)⟩

private def data284_14 : Record := (3698160658676859375, 698447588491092929, 1745021153, 1918407247629069193, 1)

set_option maxRecDepth 4096 in
private def data284_14_cert : {o : Record // Valid o} :=
  ⟨data284_14, verified (by decide +kernel)⟩

private def data284_15 : Record := (3698160658676859375, 1635351772381306678, 1745021153, 2542713615076353701, 1)

set_option maxRecDepth 4096 in
private def data284_15_cert : {o : Record // Valid o} :=
  ⟨data284_15, verified (by decide +kernel)⟩

private def data284_16 : Record := (3698160658676859375, 2592013109672289726, 1745021153, 2565467972108222067, 1)

set_option maxRecDepth 4096 in
private def data284_16_cert : {o : Record // Valid o} :=
  ⟨data284_16, verified (by decide +kernel)⟩

private def data284_17 : Record := (3698160658676859375, 859768797242066157, 1745021153, 1559824186748927994, 1)

set_option maxRecDepth 4096 in
private def data284_17_cert : {o : Record // Valid o} :=
  ⟨data284_17, verified (by decide +kernel)⟩

private def data284_18 : Record := (3698160658676859375, 1559342480170528674, 1745021153, 3166011165292993233, 0)

set_option maxRecDepth 4096 in
private def data284_18_cert : {o : Record // Valid o} :=
  ⟨data284_18, verified (by decide +kernel)⟩

private def data284_19 : Record := (3698160658676859375, 3142751700713707143, 1745021153, 2722859151872629356, 1)

set_option maxRecDepth 4096 in
private def data284_19_cert : {o : Record // Valid o} :=
  ⟨data284_19, verified (by decide +kernel)⟩

private def data284_20 : Record := (3698160658676859375, 1403855113178459475, 1745021153, 2426683011431046075, 0)

set_option maxRecDepth 4096 in
private def data284_20_cert : {o : Record // Valid o} :=
  ⟨data284_20, verified (by decide +kernel)⟩

private def data284_21 : Record := (3698160658676859375, 3598581904924442625, 1745021153, 808105502531990250, 0)

set_option maxRecDepth 4096 in
private def data284_21_cert : {o : Record // Valid o} :=
  ⟨data284_21, verified (by decide +kernel)⟩

private def data284_22 : Record := (3698160658676859375, 1463600456192778750, 1745021153, 1682138752218973125, 1)

set_option maxRecDepth 4096 in
private def data284_22_cert : {o : Record // Valid o} :=
  ⟨data284_22, verified (by decide +kernel)⟩

private def data284_23 : Record := (3698160658676859375, 443779279041223125, 1745021153, 147926426347074375, 0)

set_option maxRecDepth 4096 in
private def data284_23_cert : {o : Record // Valid o} :=
  ⟨data284_23, verified (by decide +kernel)⟩

private def runs284 : List Record := [data284_0, data284_1, data284_2, data284_3, data284_4, data284_5, data284_6, data284_7, data284_8, data284_9, data284_10, data284_11, data284_12, data284_13, data284_14, data284_15, data284_16, data284_17, data284_18, data284_19, data284_20, data284_21, data284_22, data284_23]

private lemma cert284 : ∀ o ∈ runs284, Valid o :=
  valid_cons (o := data284_0) data284_0_cert.property (
    valid_cons (o := data284_1) data284_1_cert.property (
    valid_cons (o := data284_2) data284_2_cert.property (
    valid_cons (o := data284_3) data284_3_cert.property (
    valid_cons (o := data284_4) data284_4_cert.property (
    valid_cons (o := data284_5) data284_5_cert.property (
    valid_cons (o := data284_6) data284_6_cert.property (
    valid_cons (o := data284_7) data284_7_cert.property (
    valid_cons (o := data284_8) data284_8_cert.property (
    valid_cons (o := data284_9) data284_9_cert.property (
    valid_cons (o := data284_10) data284_10_cert.property (
    valid_cons (o := data284_11) data284_11_cert.property (
    valid_cons (o := data284_12) data284_12_cert.property (
    valid_cons (o := data284_13) data284_13_cert.property (
    valid_cons (o := data284_14) data284_14_cert.property (
    valid_cons (o := data284_15) data284_15_cert.property (
    valid_cons (o := data284_16) data284_16_cert.property (
    valid_cons (o := data284_17) data284_17_cert.property (
    valid_cons (o := data284_18) data284_18_cert.property (
    valid_cons (o := data284_19) data284_19_cert.property (
    valid_cons (o := data284_20) data284_20_cert.property (
    valid_cons (o := data284_21) data284_21_cert.property (
    valid_cons (o := data284_22) data284_22_cert.property (
    valid_cons (o := data284_23) data284_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row284 : Covered 284 86625 :=
  col25 284 (by decide) runs284 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert284 (by decide +kernel)


def inputs : List ℕ := [2, 16, 34, 52, 57, 58, 63, 79, 80, 86, 119, 129, 149, 162, 168, 177, 201, 207, 264, 267, 284]

/-- Step in the row parameter, specific to the chosen column. -/
def spacing (i : ℕ) : ℕ :=
  if i = 201 then 212837625
  else if i = 177 then 30405375
  else if i ∈ [2, 57, 63, 119, 207, 267] then 1126125
  else 86625

theorem progressions (i : ℕ) (hi : i ∈ inputs) : Covered i (spacing i) := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2
  · exact row16
  · exact row34
  · exact row52
  · exact row57
  · exact row58
  · exact row63
  · exact row79
  · exact row80
  · exact row86
  · exact row119
  · exact row129
  · exact row149
  · exact row162
  · exact row168
  · exact row177
  · exact row201
  · exact row207
  · exact row264
  · exact row267
  · exact row284

theorem translated (i j : ℕ) (hi : i ∈ inputs) :
    ∃ k ∈ List.range' 1 (2 ^ (5918945 + 6123600 * (i + spacing i*j))),
      OeisA249609.isEvil ((2 ^ (5918945 + 6123600 * (i + spacing i*j))).choose k) = true := by
  obtain ⟨k, hk, hk', _, _, _, hp⟩ := progressions i hi
  have hb : k ≤ 2 ^ (5918945 + 6123600 * (i + spacing i*j)) :=
    le_trans (by omega : k ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  exact witness _ k (by omega) hb (hp j)

def residues : List ℕ := [2, 16, 34, 52, 57, 58, 63, 79, 80, 86, 119, 129, 149, 162, 168, 177, 201, 207, 264, 267,
      284, 306, 362, 387, 398, 399, 426, 434, 444, 457, 464, 478, 483, 493, 506, 532, 537,
      556, 593, 598, 605, 609, 618, 632, 637, 683, 763, 769, 798, 803, 820, 867, 887, 890,
      894, 920, 995, 1025, 1061, 1064, 1074, 1087, 1122, 1127, 1136, 1142, 1157, 1162, 1177,
      1189, 1202, 1207, 1212, 1213, 1218, 1235, 1247, 1250, 1279, 1284, 1287, 1304, 1313,
      1317, 1323, 1332, 1333, 1340, 1362, 1363, 1422, 1437, 1438, 1439, 1461, 1517, 1522,
      1527, 1542, 1549, 1555, 1581, 1587, 1594, 1609, 1619, 1622, 1638, 1646, 1650, 1661,
      1702, 1711, 1737, 1748, 1753, 1755, 1770, 1792, 1856, 1901, 1909, 1924, 1927, 1937,
      1953, 1975, 2022, 2043, 2045, 2064, 2067, 2083, 2106, 2216, 2236, 2242, 2253, 2277,
      2280, 2282, 2297, 2317, 2326, 2368, 2374, 2389, 2396, 2405, 2429, 2434, 2449, 2456,
      2468, 2469, 2472, 2484, 2487, 2488, 2498, 2518, 2574, 2593, 2594, 2599, 2682, 2709,
      2718, 2736, 2774, 2777, 2801, 2803, 2810, 2814, 2816, 2842, 2857, 2866, 2879, 2903,
      2919, 3011, 3046, 3056, 3064, 3073, 3082, 3089, 3093, 3108, 3113, 3123, 3130, 3177,
      3197, 3198, 3200, 3204, 3222, 3230, 3238, 3245, 3253, 3261, 3279, 3307, 3371, 3408,
      3432, 3435, 3452]

/-- In the unbounded sibling the covered congruence classes can be removed. -/
theorem suffices_tail
    (tailProof : ∀ i : ℕ, 300 < i → i % 3465 ∈ residues →
      (∀ j ∈ inputs, i % spacing j ≠ j) →
      ∃ k ∈ List.range' 1 (2 ^ (5918945 + 6123600*i)),
        OeisA249609.isEvil ((2 ^ (5918945 + 6123600*i)).choose k) = true) :
    OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro i hi h
  by_cases he : ∃ j ∈ inputs, i % spacing j = j
  · obtain ⟨j, hj, hz⟩ := he
    have eq : j + spacing j * (i / spacing j) = i := by
      calc
        _ = i % spacing j + spacing j * (i / spacing j) :=
          congrArg (· + spacing j * (i / spacing j)) hz.symm
        _ = i := Nat.mod_add_div _ _
    have ht := translated j (i / spacing j) hj
    rw [eq] at ht
    exact ht
  · exact tailProof i hi h fun j hj hz => he ⟨j, hj, hz⟩

set_option maxRecDepth 4096 in
theorem restrict (i : ℕ) (hi : i ≤ 300)
    (h : i % 3465 ∈ residues) : i ∈ inputs := by
  rw [Nat.mod_eq_of_lt (by omega : i < 3465)] at h
  have sub : ∀ j ∈ residues, j ≤ 300 → j ∈ inputs := by decide +kernel
  exact sub i h hi

end PolarRows

open PolarRows

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro i hi h
  simpa only [Nat.mul_zero, Nat.add_zero] using translated i 0 (restrict i hi h)
