import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier
-- Credit: @PanPapag for the periodic column lemma
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5614
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1906c6d4858ae9e981ce45f402ef36a0c9d6b57d/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.R1.lean

/-!
# Even binary weights for residual Pascal rows

The parity restriction leaves 18 representatives through n = 300.
For each we prove a fixed column works along an infinite progression.
For a witness column k, its factorial bounds the sum
of absolute coefficients of each falling factorial. Thus 192 low bits
suffice after a borrow. The high runs are checked by division in blocks
of 2^22 bits and XOR folding. Runs are split into certificates
of at most 2^31 bits. Chaining uses the output remainder of one piece
as the input to the next and adds parities modulo two. Finally periodic_column
lifts the checks to all translates by a common period.
-/

-- The residual classes up through column 24 and a division approach were
-- discussed by @thehalvo in site note 574953.
namespace PascalProgressions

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


private structure Piece (d a w z v : ℕ) : Prop where
  check : run d a w = (z, v)

private theorem certify (d a w z v : ℕ) (h : verify (d, a, w, z, v) = true) :
    Piece d a w z v :=
  ⟨verified h⟩

private theorem join {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : Piece d a w b p) (k : Piece d b u c q) :
    Piece d a (w + u) c ((p + q) % 2) :=
  ⟨chain hd h.check k.check⟩

private theorem finish {d a w z v : ℕ} (o : Record) (h : Piece d a w z v)
    (ho : o = (d, a, w, z, v)) : Valid o := by
  rw [ho]
  exact h.check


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
def Covered (i : ℕ) : Prop :=
  ∃ k p : ℕ, 25 ≤ k ∧ k ≤ 29 ∧ 0 < p ∧ 693 ∣ p ∧ p ∣ 42567525 ∧
    ∀ t : ℕ, OeisA249609.isEvil ((2 ^ (135545 + 61236000 * (i + p*t))).choose k) = true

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

private theorem period25 : 2 ^ 530456850000 ≡ 1 [MOD 3698160658676859375] := by
  change 2 ^ 530456850000 % 3698160658676859375 = 1 % 3698160658676859375
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col25 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 3698160658676859375 (135545 + 61236000*i - 192) spec25 refs = some (0, 0)) :
    Covered i := by
  have hs := checkSteps_sound ok (by decide : 0 < 3698160658676859375) hc
  have hp : wt (word (135545 + 61236000*i - 192) spec25 / 3698160658676859375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand25, Nat.sub_add_cancel (show 192 ≤ 135545 + 61236000*i by omega)] at hp
  refine ⟨25, 17325, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 530456850000) (d := 3698160658676859375) (z := 22)
    (ds := spec25) (by omega) (by decide) period25 (by decide +kernel) expand25 (by decide)).2
  rw [show (135545 + 61236000 * (i + 17325 * t) - 192) % (530456850000 + 530456850000) + 192 =
      135545 + 61236000 * i by omega]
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

private theorem period26 : 2 ^ 6895939050000 ≡ 1 [MOD 48076088562799171875] := by
  change 2 ^ 6895939050000 % 48076088562799171875 = 1 % 48076088562799171875
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col26 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 48076088562799171875 (135545 + 61236000*i - 192) spec26 refs = some (0, 0)) :
    Covered i := by
  have hs := checkSteps_sound ok (by decide : 0 < 48076088562799171875) hc
  have hp : wt (word (135545 + 61236000*i - 192) spec26 / 48076088562799171875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand26, Nat.sub_add_cancel (show 192 ≤ 135545 + 61236000*i by omega)] at hp
  refine ⟨26, 225225, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 6895939050000) (d := 48076088562799171875) (z := 23)
    (ds := spec26) (by omega) (by decide) period26 (by decide +kernel) expand26 (by decide)).2
  rw [show (135545 + 61236000 * (i + 225225 * t) - 192) % (6895939050000 + 6895939050000) + 192 =
      135545 + 61236000 * i by omega]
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

private theorem period27 : 2 ^ 186190354350000 ≡ 1 [MOD 1298054391195577640625] := by
  change 2 ^ 186190354350000 % 1298054391195577640625 = 1 % 1298054391195577640625
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col27 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 1298054391195577640625 (135545 + 61236000*i - 192) spec27 refs = some (0, 0)) :
    Covered i := by
  have hs := checkSteps_sound ok (by decide : 0 < 1298054391195577640625) hc
  have hp : wt (word (135545 + 61236000*i - 192) spec27 / 1298054391195577640625) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand27, Nat.sub_add_cancel (show 192 ≤ 135545 + 61236000*i by omega)] at hp
  refine ⟨27, 6081075, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 186190354350000) (d := 1298054391195577640625) (z := 23)
    (ds := spec27) (by omega) (by decide) period27 (by decide +kernel) expand27 (by decide)).2
  rw [show (135545 + 61236000 * (i + 6081075 * t) - 192) % (186190354350000 + 186190354350000) + 192 =
      135545 + 61236000 * i by omega]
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

private theorem period28 : 2 ^ 1303332480450000 ≡ 1 [MOD 9086380738369043484375] := by
  change 2 ^ 1303332480450000 % 9086380738369043484375 = 1 % 9086380738369043484375
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col28 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 9086380738369043484375 (135545 + 61236000*i - 192) spec28 refs = some (0, 0)) :
    Covered i := by
  have hs := checkSteps_sound ok (by decide : 0 < 9086380738369043484375) hc
  have hp : wt (word (135545 + 61236000*i - 192) spec28 / 9086380738369043484375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand28, Nat.sub_add_cancel (show 192 ≤ 135545 + 61236000*i by omega)] at hp
  refine ⟨28, 42567525, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 1303332480450000) (d := 9086380738369043484375) (z := 25)
    (ds := spec28) (by omega) (by decide) period28 (by decide +kernel) expand28 (by decide)).2
  rw [show (135545 + 61236000 * (i + 42567525 * t) - 192) % (1303332480450000 + 1303332480450000) + 192 =
      135545 + 61236000 * i by omega]
  exact hp

private def spec29 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 304888344611713860501504000000),
   (true, 6277101735386680763835789422010317739024835051153990352896),
   (false, 2105684281550279072336117759999),
   (true, 6277101735386680763835789420971621035945975331820671696896),
   (false, 1625014498326371300452283596799),
   (true, 6277101735386680763835789422341243441706940702321671114752),
   (false, 354237722035840197377888292863),
   (true, 6277101735386680763835789423093184901044613892583992122752),
   (false, 29891934088703915048808047423),
   (true, 6277101735386680763835789423201257156509942354624517342816),
   (false, 1142413073615783087483702479),
   (true, 6277101735386680763835789423207495558869813814842129515816),
   (false, 21590257290787088602515179),
   (true, 6277101735386680763835789423207664099339484414773427089906),
   (false, 211821088794711294496814),
   (true, 6277101735386680763835789423207666399570167518365090840406),
   (false, 1101911578045922391914),
   (true, 6277101735386680763835789423207666416039699309198339158786),
   (false, 3031400077459516034),
   (true, 6277101735386680763835789423207666416102231201008825029286),
   (false, 4285624815406934),
   (true, 6277101735386680763835789423207666416102355321195807661126),
   (false, 2918785153244),
   (true, 6277101735386680763835789423207666416102355444408153872626),
   (false, 843041744),
   (true, 6277101735386680763835789423207666416102355444464024869990),
   (false, 78560),
   (true, 6277101735386680763835789423207666416102355444464034512490),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand29 (w : ℕ) :
    word w spec29 = (2 ^ (w + 192)).descFactorial 29 :=
  expandCol w 29 spec29 (by decide) (by decide +kernel)

private theorem period29 : 2 ^ 1303332480450000 ≡ 1 [MOD 263505041412702261046875] := by
  change 2 ^ 1303332480450000 % 263505041412702261046875 = 1 % 263505041412702261046875
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col29 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 263505041412702261046875 (135545 + 61236000*i - 192) spec29 refs = some (0, 0)) :
    Covered i := by
  have hs := checkSteps_sound ok (by decide : 0 < 263505041412702261046875) hc
  have hp : wt (word (135545 + 61236000*i - 192) spec29 / 263505041412702261046875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand29, Nat.sub_add_cancel (show 192 ≤ 135545 + 61236000*i by omega)] at hp
  refine ⟨29, 42567525, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 1303332480450000) (d := 263505041412702261046875) (z := 25)
    (ds := spec29) (by omega) (by decide) period29 (by decide +kernel) expand29 (by decide)).2
  rw [show (135545 + 61236000 * (i + 42567525 * t) - 192) % (1303332480450000 + 1303332480450000) + 192 =
      135545 + 61236000 * i by omega]
  exact hp

private def data37_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data37_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 118383705 7376882625129830117 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 118383705 7376882625129830117 0 (by decide +kernel)⟩

private def data37_0 : Record := (48076088562799171875, 1, 2265867353, 7376882625129830117, 1)

private def data37_0_cert : {o : Record // Valid o} :=
  ⟨data37_0, finish data37_0 (join (d := 48076088562799171875) (by decide) data37_0_s0.property data37_0_s1.property) (by decide +kernel)⟩

private def data37_1_s0 : {v : ℕ // Piece 48076088562799171875 13565477696722251007 2147483648 17697609755217291967 v} :=
  ⟨1, certify 48076088562799171875 13565477696722251007 2147483648 17697609755217291967 1 (by decide +kernel)⟩

private def data37_1_s1 : {v : ℕ // Piece 48076088562799171875 17697609755217291967 118383705 11118134569531334069 v} :=
  ⟨0, certify 48076088562799171875 17697609755217291967 118383705 11118134569531334069 0 (by decide +kernel)⟩

private def data37_1 : Record := (48076088562799171875, 13565477696722251007, 2265867353, 11118134569531334069, 1)

private def data37_1_cert : {o : Record // Valid o} :=
  ⟨data37_1, finish data37_1 (join (d := 48076088562799171875) (by decide) data37_1_s0.property data37_1_s1.property) (by decide +kernel)⟩

private def data37_2_s0 : {v : ℕ // Piece 48076088562799171875 31429234448074703874 2147483648 28258132975434314094 v} :=
  ⟨1, certify 48076088562799171875 31429234448074703874 2147483648 28258132975434314094 1 (by decide +kernel)⟩

private def data37_2_s1 : {v : ℕ // Piece 48076088562799171875 28258132975434314094 118383705 34680087902511507633 v} :=
  ⟨1, certify 48076088562799171875 28258132975434314094 118383705 34680087902511507633 1 (by decide +kernel)⟩

private def data37_2 : Record := (48076088562799171875, 31429234448074703874, 2265867353, 34680087902511507633, 0)

private def data37_2_cert : {o : Record // Valid o} :=
  ⟨data37_2, finish data37_2 (join (d := 48076088562799171875) (by decide) data37_2_s0.property data37_2_s1.property) (by decide +kernel)⟩

private def data37_3_s0 : {v : ℕ // Piece 48076088562799171875 16388579224422451418 2147483648 19062277664345111333 v} :=
  ⟨1, certify 48076088562799171875 16388579224422451418 2147483648 19062277664345111333 1 (by decide +kernel)⟩

private def data37_3_s1 : {v : ℕ // Piece 48076088562799171875 19062277664345111333 118383705 13087588705982099656 v} :=
  ⟨0, certify 48076088562799171875 19062277664345111333 118383705 13087588705982099656 0 (by decide +kernel)⟩

private def data37_3 : Record := (48076088562799171875, 16388579224422451418, 2265867353, 13087588705982099656, 1)

private def data37_3_cert : {o : Record // Valid o} :=
  ⟨data37_3, finish data37_3 (join (d := 48076088562799171875) (by decide) data37_3_s0.property data37_3_s1.property) (by decide +kernel)⟩

private def data37_4_s0 : {v : ℕ // Piece 48076088562799171875 23285503228694693021 2147483648 11839809206588187776 v} :=
  ⟨0, certify 48076088562799171875 23285503228694693021 2147483648 11839809206588187776 0 (by decide +kernel)⟩

private def data37_4_s1 : {v : ℕ // Piece 48076088562799171875 11839809206588187776 118383705 2309537365700107207 v} :=
  ⟨1, certify 48076088562799171875 11839809206588187776 118383705 2309537365700107207 1 (by decide +kernel)⟩

private def data37_4 : Record := (48076088562799171875, 23285503228694693021, 2265867353, 2309537365700107207, 1)

private def data37_4_cert : {o : Record // Valid o} :=
  ⟨data37_4, finish data37_4 (join (d := 48076088562799171875) (by decide) data37_4_s0.property data37_4_s1.property) (by decide +kernel)⟩

private def data37_5_s0 : {v : ℕ // Piece 48076088562799171875 38938776578050452222 2147483648 42001946364984179007 v} :=
  ⟨1, certify 48076088562799171875 38938776578050452222 2147483648 42001946364984179007 1 (by decide +kernel)⟩

private def data37_5_s1 : {v : ℕ // Piece 48076088562799171875 42001946364984179007 118383705 7340240283033498099 v} :=
  ⟨1, certify 48076088562799171875 42001946364984179007 118383705 7340240283033498099 1 (by decide +kernel)⟩

private def data37_5 : Record := (48076088562799171875, 38938776578050452222, 2265867353, 7340240283033498099, 0)

private def data37_5_cert : {o : Record // Valid o} :=
  ⟨data37_5, finish data37_5 (join (d := 48076088562799171875) (by decide) data37_5_s0.property data37_5_s1.property) (by decide +kernel)⟩

private def data37_6_s0 : {v : ℕ // Piece 48076088562799171875 36163344997060123504 2147483648 15621421741409930749 v} :=
  ⟨0, certify 48076088562799171875 36163344997060123504 2147483648 15621421741409930749 0 (by decide +kernel)⟩

private def data37_6_s1 : {v : ℕ // Piece 48076088562799171875 15621421741409930749 118383705 2867758835983551218 v} :=
  ⟨0, certify 48076088562799171875 15621421741409930749 118383705 2867758835983551218 0 (by decide +kernel)⟩

private def data37_6 : Record := (48076088562799171875, 36163344997060123504, 2265867353, 2867758835983551218, 0)

private def data37_6_cert : {o : Record // Valid o} :=
  ⟨data37_6, finish data37_6 (join (d := 48076088562799171875) (by decide) data37_6_s0.property data37_6_s1.property) (by decide +kernel)⟩

private def data37_7_s0 : {v : ℕ // Piece 48076088562799171875 13394933298223463578 2147483648 23065809491499417043 v} :=
  ⟨1, certify 48076088562799171875 13394933298223463578 2147483648 23065809491499417043 1 (by decide +kernel)⟩

private def data37_7_s1 : {v : ℕ // Piece 48076088562799171875 23065809491499417043 118383705 31471225606662463001 v} :=
  ⟨0, certify 48076088562799171875 23065809491499417043 118383705 31471225606662463001 0 (by decide +kernel)⟩

private def data37_7 : Record := (48076088562799171875, 13394933298223463578, 2265867353, 31471225606662463001, 1)

private def data37_7_cert : {o : Record // Valid o} :=
  ⟨data37_7, finish data37_7 (join (d := 48076088562799171875) (by decide) data37_7_s0.property data37_7_s1.property) (by decide +kernel)⟩

private def data37_8_s0 : {v : ℕ // Piece 48076088562799171875 27244574431383915531 2147483648 28916456432899051836 v} :=
  ⟨0, certify 48076088562799171875 27244574431383915531 2147483648 28916456432899051836 0 (by decide +kernel)⟩

private def data37_8_s1 : {v : ℕ // Piece 48076088562799171875 28916456432899051836 118383705 30410950263405440877 v} :=
  ⟨0, certify 48076088562799171875 28916456432899051836 118383705 30410950263405440877 0 (by decide +kernel)⟩

private def data37_8 : Record := (48076088562799171875, 27244574431383915531, 2265867353, 30410950263405440877, 0)

private def data37_8_cert : {o : Record // Valid o} :=
  ⟨data37_8, finish data37_8 (join (d := 48076088562799171875) (by decide) data37_8_s0.property data37_8_s1.property) (by decide +kernel)⟩

private def data37_9_s0 : {v : ℕ // Piece 48076088562799171875 37788870636039194417 2147483648 30756775757532466427 v} :=
  ⟨0, certify 48076088562799171875 37788870636039194417 2147483648 30756775757532466427 0 (by decide +kernel)⟩

private def data37_9_s1 : {v : ℕ // Piece 48076088562799171875 30756775757532466427 118383705 10363863601321091164 v} :=
  ⟨0, certify 48076088562799171875 30756775757532466427 118383705 10363863601321091164 0 (by decide +kernel)⟩

private def data37_9 : Record := (48076088562799171875, 37788870636039194417, 2265867353, 10363863601321091164, 0)

private def data37_9_cert : {o : Record // Valid o} :=
  ⟨data37_9, finish data37_9 (join (d := 48076088562799171875) (by decide) data37_9_s0.property data37_9_s1.property) (by decide +kernel)⟩

private def data37_10_s0 : {v : ℕ // Piece 48076088562799171875 3506872169357733869 2147483648 34977969877747229564 v} :=
  ⟨1, certify 48076088562799171875 3506872169357733869 2147483648 34977969877747229564 1 (by decide +kernel)⟩

private def data37_10_s1 : {v : ℕ // Piece 48076088562799171875 34977969877747229564 118383705 16182108812983632673 v} :=
  ⟨0, certify 48076088562799171875 34977969877747229564 118383705 16182108812983632673 0 (by decide +kernel)⟩

private def data37_10 : Record := (48076088562799171875, 3506872169357733869, 2265867353, 16182108812983632673, 1)

private def data37_10_cert : {o : Record // Valid o} :=
  ⟨data37_10, finish data37_10 (join (d := 48076088562799171875) (by decide) data37_10_s0.property data37_10_s1.property) (by decide +kernel)⟩

private def data37_11_s0 : {v : ℕ // Piece 48076088562799171875 22473405117382459758 2147483648 12242506268536191123 v} :=
  ⟨0, certify 48076088562799171875 22473405117382459758 2147483648 12242506268536191123 0 (by decide +kernel)⟩

private def data37_11_s1 : {v : ℕ // Piece 48076088562799171875 12242506268536191123 118383705 1996727709648275436 v} :=
  ⟨1, certify 48076088562799171875 12242506268536191123 118383705 1996727709648275436 1 (by decide +kernel)⟩

private def data37_11 : Record := (48076088562799171875, 22473405117382459758, 2265867353, 1996727709648275436, 1)

private def data37_11_cert : {o : Record // Valid o} :=
  ⟨data37_11, finish data37_11 (join (d := 48076088562799171875) (by decide) data37_11_s0.property data37_11_s1.property) (by decide +kernel)⟩

private def data37_12_s0 : {v : ℕ // Piece 48076088562799171875 5171606299261567021 2147483648 29230834747073813026 v} :=
  ⟨0, certify 48076088562799171875 5171606299261567021 2147483648 29230834747073813026 0 (by decide +kernel)⟩

private def data37_12_s1 : {v : ℕ // Piece 48076088562799171875 29230834747073813026 118383705 11047444631129990207 v} :=
  ⟨0, certify 48076088562799171875 29230834747073813026 118383705 11047444631129990207 0 (by decide +kernel)⟩

private def data37_12 : Record := (48076088562799171875, 5171606299261567021, 2265867353, 11047444631129990207, 0)

private def data37_12_cert : {o : Record // Valid o} :=
  ⟨data37_12, finish data37_12 (join (d := 48076088562799171875) (by decide) data37_12_s0.property data37_12_s1.property) (by decide +kernel)⟩

private def data37_13_s0 : {v : ℕ // Piece 48076088562799171875 41211222538306711222 2147483648 32284171753738879882 v} :=
  ⟨0, certify 48076088562799171875 41211222538306711222 2147483648 32284171753738879882 0 (by decide +kernel)⟩

private def data37_13_s1 : {v : ℕ // Piece 48076088562799171875 32284171753738879882 118383705 38831851568245676099 v} :=
  ⟨1, certify 48076088562799171875 32284171753738879882 118383705 38831851568245676099 1 (by decide +kernel)⟩

private def data37_13 : Record := (48076088562799171875, 41211222538306711222, 2265867353, 38831851568245676099, 1)

private def data37_13_cert : {o : Record // Valid o} :=
  ⟨data37_13, finish data37_13 (join (d := 48076088562799171875) (by decide) data37_13_s0.property data37_13_s1.property) (by decide +kernel)⟩

private def data37_14_s0 : {v : ℕ // Piece 48076088562799171875 27607184255895635004 2147483648 1067826161889584124 v} :=
  ⟨1, certify 48076088562799171875 27607184255895635004 2147483648 1067826161889584124 1 (by decide +kernel)⟩

private def data37_14_s1 : {v : ℕ // Piece 48076088562799171875 1067826161889584124 118383705 36136487460303615468 v} :=
  ⟨0, certify 48076088562799171875 1067826161889584124 118383705 36136487460303615468 0 (by decide +kernel)⟩

private def data37_14 : Record := (48076088562799171875, 27607184255895635004, 2265867353, 36136487460303615468, 1)

private def data37_14_cert : {o : Record // Valid o} :=
  ⟨data37_14, finish data37_14 (join (d := 48076088562799171875) (by decide) data37_14_s0.property data37_14_s1.property) (by decide +kernel)⟩

private def data37_15_s0 : {v : ℕ // Piece 48076088562799171875 33244949652442995953 2147483648 22462908542963014418 v} :=
  ⟨0, certify 48076088562799171875 33244949652442995953 2147483648 22462908542963014418 0 (by decide +kernel)⟩

private def data37_15_s1 : {v : ℕ // Piece 48076088562799171875 22462908542963014418 118383705 24988965112552610251 v} :=
  ⟨0, certify 48076088562799171875 22462908542963014418 118383705 24988965112552610251 0 (by decide +kernel)⟩

private def data37_15 : Record := (48076088562799171875, 33244949652442995953, 2265867353, 24988965112552610251, 0)

private def data37_15_cert : {o : Record // Valid o} :=
  ⟨data37_15, finish data37_15 (join (d := 48076088562799171875) (by decide) data37_15_s0.property data37_15_s1.property) (by decide +kernel)⟩

private def data37_16_s0 : {v : ℕ // Piece 48076088562799171875 8823677887565852276 2147483648 45522711087423076556 v} :=
  ⟨1, certify 48076088562799171875 8823677887565852276 2147483648 45522711087423076556 1 (by decide +kernel)⟩

private def data37_16_s1 : {v : ℕ // Piece 48076088562799171875 45522711087423076556 118383705 617451028581218167 v} :=
  ⟨1, certify 48076088562799171875 45522711087423076556 118383705 617451028581218167 1 (by decide +kernel)⟩

private def data37_16 : Record := (48076088562799171875, 8823677887565852276, 2265867353, 617451028581218167, 0)

private def data37_16_cert : {o : Record // Valid o} :=
  ⟨data37_16, finish data37_16 (join (d := 48076088562799171875) (by decide) data37_16_s0.property data37_16_s1.property) (by decide +kernel)⟩

private def data37_17_s0 : {v : ℕ // Piece 48076088562799171875 6190588553379356007 2147483648 47950217089905906342 v} :=
  ⟨1, certify 48076088562799171875 6190588553379356007 2147483648 47950217089905906342 1 (by decide +kernel)⟩

private def data37_17_s1 : {v : ℕ // Piece 48076088562799171875 47950217089905906342 118383705 11211120555926619069 v} :=
  ⟨1, certify 48076088562799171875 47950217089905906342 118383705 11211120555926619069 1 (by decide +kernel)⟩

private def data37_17 : Record := (48076088562799171875, 6190588553379356007, 2265867353, 11211120555926619069, 0)

private def data37_17_cert : {o : Record // Valid o} :=
  ⟨data37_17, finish data37_17 (join (d := 48076088562799171875) (by decide) data37_17_s0.property data37_17_s1.property) (by decide +kernel)⟩

private def data37_18_s0 : {v : ℕ // Piece 48076088562799171875 9177583395889050624 2147483648 15355695614653719594 v} :=
  ⟨1, certify 48076088562799171875 9177583395889050624 2147483648 15355695614653719594 1 (by decide +kernel)⟩

private def data37_18_s1 : {v : ℕ // Piece 48076088562799171875 15355695614653719594 118383705 465387224985202383 v} :=
  ⟨1, certify 48076088562799171875 15355695614653719594 118383705 465387224985202383 1 (by decide +kernel)⟩

private def data37_18 : Record := (48076088562799171875, 9177583395889050624, 2265867353, 465387224985202383, 0)

private def data37_18_cert : {o : Record // Valid o} :=
  ⟨data37_18, finish data37_18 (join (d := 48076088562799171875) (by decide) data37_18_s0.property data37_18_s1.property) (by decide +kernel)⟩

private def data37_19_s0 : {v : ℕ // Piece 48076088562799171875 28201192119438079293 2147483648 27486260547518434833 v} :=
  ⟨0, certify 48076088562799171875 28201192119438079293 2147483648 27486260547518434833 0 (by decide +kernel)⟩

private def data37_19_s1 : {v : ℕ // Piece 48076088562799171875 27486260547518434833 118383705 10812837292463420406 v} :=
  ⟨0, certify 48076088562799171875 27486260547518434833 118383705 10812837292463420406 0 (by decide +kernel)⟩

private def data37_19 : Record := (48076088562799171875, 28201192119438079293, 2265867353, 10812837292463420406, 0)

private def data37_19_cert : {o : Record // Valid o} :=
  ⟨data37_19, finish data37_19 (join (d := 48076088562799171875) (by decide) data37_19_s0.property data37_19_s1.property) (by decide +kernel)⟩

private def data37_20_s0 : {v : ℕ // Piece 48076088562799171875 27382127061426902775 2147483648 47879289224919995400 v} :=
  ⟨0, certify 48076088562799171875 27382127061426902775 2147483648 47879289224919995400 0 (by decide +kernel)⟩

private def data37_20_s1 : {v : ℕ // Piece 48076088562799171875 47879289224919995400 118383705 33128042902404202800 v} :=
  ⟨1, certify 48076088562799171875 47879289224919995400 118383705 33128042902404202800 1 (by decide +kernel)⟩

private def data37_20 : Record := (48076088562799171875, 27382127061426902775, 2265867353, 33128042902404202800, 1)

private def data37_20_cert : {o : Record // Valid o} :=
  ⟨data37_20, finish data37_20 (join (d := 48076088562799171875) (by decide) data37_20_s0.property data37_20_s1.property) (by decide +kernel)⟩

private def data37_21_s0 : {v : ℕ // Piece 48076088562799171875 7168969132899096375 2147483648 46731741607688612625 v} :=
  ⟨0, certify 48076088562799171875 7168969132899096375 2147483648 46731741607688612625 0 (by decide +kernel)⟩

private def data37_21_s1 : {v : ℕ // Piece 48076088562799171875 46731741607688612625 118383705 31411050583468525875 v} :=
  ⟨1, certify 48076088562799171875 46731741607688612625 118383705 31411050583468525875 1 (by decide +kernel)⟩

private def data37_21 : Record := (48076088562799171875, 7168969132899096375, 2265867353, 31411050583468525875, 1)

private def data37_21_cert : {o : Record // Valid o} :=
  ⟨data37_21, finish data37_21 (join (d := 48076088562799171875) (by decide) data37_21_s0.property data37_21_s1.property) (by decide +kernel)⟩

private def data37_22_s0 : {v : ℕ // Piece 48076088562799171875 11115514844476166250 2147483648 23188231955735122500 v} :=
  ⟨0, certify 48076088562799171875 11115514844476166250 2147483648 23188231955735122500 0 (by decide +kernel)⟩

private def data37_22_s1 : {v : ℕ // Piece 48076088562799171875 23188231955735122500 118383705 17978738994121263750 v} :=
  ⟨0, certify 48076088562799171875 23188231955735122500 118383705 17978738994121263750 0 (by decide +kernel)⟩

private def data37_22 : Record := (48076088562799171875, 11115514844476166250, 2265867353, 17978738994121263750, 0)

private def data37_22_cert : {o : Record // Valid o} :=
  ⟨data37_22, finish data37_22 (join (d := 48076088562799171875) (by decide) data37_22_s0.property data37_22_s1.property) (by decide +kernel)⟩

private def data37_23_s0 : {v : ℕ // Piece 48076088562799171875 37173822672336879375 2147483648 4592436915676995000 v} :=
  ⟨1, certify 48076088562799171875 37173822672336879375 2147483648 4592436915676995000 1 (by decide +kernel)⟩

private def data37_23_s1 : {v : ℕ // Piece 48076088562799171875 4592436915676995000 118383705 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 4592436915676995000 118383705 9868706842348777500 1 (by decide +kernel)⟩

private def data37_23 : Record := (48076088562799171875, 37173822672336879375, 2265867353, 9868706842348777500, 0)

private def data37_23_cert : {o : Record // Valid o} :=
  ⟨data37_23, finish data37_23 (join (d := 48076088562799171875) (by decide) data37_23_s0.property data37_23_s1.property) (by decide +kernel)⟩

private def data37_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data37_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 118383705 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 118383705 36981606586768593750 0 (by decide +kernel)⟩

private def data37_24 : Record := (48076088562799171875, 22188963952061156250, 2265867353, 36981606586768593750, 1)

private def data37_24_cert : {o : Record // Valid o} :=
  ⟨data37_24, finish data37_24 (join (d := 48076088562799171875) (by decide) data37_24_s0.property data37_24_s1.property) (by decide +kernel)⟩


private def runs37 : List Record := [data37_0, data37_1, data37_2, data37_3, data37_4, data37_5, data37_6, data37_7, data37_8, data37_9, data37_10, data37_11, data37_12, data37_13, data37_14, data37_15, data37_16, data37_17, data37_18, data37_19, data37_20, data37_21, data37_22, data37_23, data37_24]

private lemma cert37 : ∀ o ∈ runs37, Valid o :=
  valid_cons (o := data37_0) data37_0_cert.property (
    valid_cons (o := data37_1) data37_1_cert.property (
    valid_cons (o := data37_2) data37_2_cert.property (
    valid_cons (o := data37_3) data37_3_cert.property (
    valid_cons (o := data37_4) data37_4_cert.property (
    valid_cons (o := data37_5) data37_5_cert.property (
    valid_cons (o := data37_6) data37_6_cert.property (
    valid_cons (o := data37_7) data37_7_cert.property (
    valid_cons (o := data37_8) data37_8_cert.property (
    valid_cons (o := data37_9) data37_9_cert.property (
    valid_cons (o := data37_10) data37_10_cert.property (
    valid_cons (o := data37_11) data37_11_cert.property (
    valid_cons (o := data37_12) data37_12_cert.property (
    valid_cons (o := data37_13) data37_13_cert.property (
    valid_cons (o := data37_14) data37_14_cert.property (
    valid_cons (o := data37_15) data37_15_cert.property (
    valid_cons (o := data37_16) data37_16_cert.property (
    valid_cons (o := data37_17) data37_17_cert.property (
    valid_cons (o := data37_18) data37_18_cert.property (
    valid_cons (o := data37_19) data37_19_cert.property (
    valid_cons (o := data37_20) data37_20_cert.property (
    valid_cons (o := data37_21) data37_21_cert.property (
    valid_cons (o := data37_22) data37_22_cert.property (
    valid_cons (o := data37_23) data37_23_cert.property (
    valid_cons (o := data37_24) data37_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row37 : Covered 37 :=
  col26 37 (by decide) runs37 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert37 (by decide +kernel)

private def data62_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data62_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 1649283705 1284860182650687455117 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 1649283705 1284860182650687455117 0 (by decide +kernel)⟩

private def data62_0 : Record := (1298054391195577640625, 1, 3796767353, 1284860182650687455117, 0)

private def data62_0_cert : {o : Record // Valid o} :=
  ⟨data62_0, finish data62_0 (join (d := 1298054391195577640625) (by decide) data62_0_s0.property data62_0_s1.property) (by decide +kernel)⟩

private def data62_1_s0 : {v : ℕ // Piece 1298054391195577640625 1032996096819982344731 2147483648 1201461552963016213286 v} :=
  ⟨0, certify 1298054391195577640625 1032996096819982344731 2147483648 1201461552963016213286 0 (by decide +kernel)⟩

private def data62_1_s1 : {v : ℕ // Piece 1298054391195577640625 1201461552963016213286 1649283705 714948082700299547902 v} :=
  ⟨0, certify 1298054391195577640625 1201461552963016213286 1649283705 714948082700299547902 0 (by decide +kernel)⟩

private def data62_1 : Record := (1298054391195577640625, 1032996096819982344731, 3796767353, 714948082700299547902, 0)

private def data62_1_cert : {o : Record // Valid o} :=
  ⟨data62_1, finish data62_1 (join (d := 1298054391195577640625) (by decide) data62_1_s0.property data62_1_s1.property) (by decide +kernel)⟩

private def data62_2_s0 : {v : ℕ // Piece 1298054391195577640625 723714626173408943317 2147483648 1061189709959739410452 v} :=
  ⟨0, certify 1298054391195577640625 723714626173408943317 2147483648 1061189709959739410452 0 (by decide +kernel)⟩

private def data62_2_s1 : {v : ℕ // Piece 1298054391195577640625 1061189709959739410452 1649283705 622010715963653009339 v} :=
  ⟨0, certify 1298054391195577640625 1061189709959739410452 1649283705 622010715963653009339 0 (by decide +kernel)⟩

private def data62_2 : Record := (1298054391195577640625, 723714626173408943317, 3796767353, 622010715963653009339, 0)

private def data62_2_cert : {o : Record // Valid o} :=
  ⟨data62_2, finish data62_2 (join (d := 1298054391195577640625) (by decide) data62_2_s0.property data62_2_s1.property) (by decide +kernel)⟩

private def data62_3_s0 : {v : ℕ // Piece 1298054391195577640625 668505694696137588194 2147483648 1136516082455195382389 v} :=
  ⟨0, certify 1298054391195577640625 668505694696137588194 2147483648 1136516082455195382389 0 (by decide +kernel)⟩

private def data62_3_s1 : {v : ℕ // Piece 1298054391195577640625 1136516082455195382389 1649283705 1128750666441021948073 v} :=
  ⟨1, certify 1298054391195577640625 1136516082455195382389 1649283705 1128750666441021948073 1 (by decide +kernel)⟩

private def data62_3 : Record := (1298054391195577640625, 668505694696137588194, 3796767353, 1128750666441021948073, 1)

private def data62_3_cert : {o : Record // Valid o} :=
  ⟨data62_3, finish data62_3 (join (d := 1298054391195577640625) (by decide) data62_3_s0.property data62_3_s1.property) (by decide +kernel)⟩

private def data62_4_s0 : {v : ℕ // Piece 1298054391195577640625 1236189892252021737403 2147483648 961392355075438761868 v} :=
  ⟨1, certify 1298054391195577640625 1236189892252021737403 2147483648 961392355075438761868 1 (by decide +kernel)⟩

private def data62_4_s1 : {v : ℕ // Piece 1298054391195577640625 961392355075438761868 1649283705 1179225205139998516151 v} :=
  ⟨0, certify 1298054391195577640625 961392355075438761868 1649283705 1179225205139998516151 0 (by decide +kernel)⟩

private def data62_4 : Record := (1298054391195577640625, 1236189892252021737403, 3796767353, 1179225205139998516151, 1)

private def data62_4_cert : {o : Record // Valid o} :=
  ⟨data62_4, finish data62_4 (join (d := 1298054391195577640625) (by decide) data62_4_s0.property data62_4_s1.property) (by decide +kernel)⟩

private def data62_5_s0 : {v : ℕ // Piece 1298054391195577640625 142726340402050371176 2147483648 1100822538038129406206 v} :=
  ⟨1, certify 1298054391195577640625 142726340402050371176 2147483648 1100822538038129406206 1 (by decide +kernel)⟩

private def data62_5_s1 : {v : ℕ // Piece 1298054391195577640625 1100822538038129406206 1649283705 854943957618433538842 v} :=
  ⟨1, certify 1298054391195577640625 1100822538038129406206 1649283705 854943957618433538842 1 (by decide +kernel)⟩

private def data62_5 : Record := (1298054391195577640625, 142726340402050371176, 3796767353, 854943957618433538842, 0)

private def data62_5_cert : {o : Record // Valid o} :=
  ⟨data62_5, finish data62_5 (join (d := 1298054391195577640625) (by decide) data62_5_s0.property data62_5_s1.property) (by decide +kernel)⟩

private def data62_6_s0 : {v : ℕ // Piece 1298054391195577640625 134352544728622006357 2147483648 1054946164045794807817 v} :=
  ⟨1, certify 1298054391195577640625 134352544728622006357 2147483648 1054946164045794807817 1 (by decide +kernel)⟩

private def data62_6_s1 : {v : ℕ // Piece 1298054391195577640625 1054946164045794807817 1649283705 1184358838877010835019 v} :=
  ⟨1, certify 1298054391195577640625 1054946164045794807817 1649283705 1184358838877010835019 1 (by decide +kernel)⟩

private def data62_6 : Record := (1298054391195577640625, 134352544728622006357, 3796767353, 1184358838877010835019, 0)

private def data62_6_cert : {o : Record // Valid o} :=
  ⟨data62_6, finish data62_6 (join (d := 1298054391195577640625) (by decide) data62_6_s0.property data62_6_s1.property) (by decide +kernel)⟩

private def data62_7_s0 : {v : ℕ // Piece 1298054391195577640625 508953328640072018099 2147483648 1075306887564072576944 v} :=
  ⟨1, certify 1298054391195577640625 508953328640072018099 2147483648 1075306887564072576944 1 (by decide +kernel)⟩

private def data62_7_s1 : {v : ℕ // Piece 1298054391195577640625 1075306887564072576944 1649283705 308902510900104865708 v} :=
  ⟨0, certify 1298054391195577640625 1075306887564072576944 1649283705 308902510900104865708 0 (by decide +kernel)⟩

private def data62_7 : Record := (1298054391195577640625, 508953328640072018099, 3796767353, 308902510900104865708, 1)

private def data62_7_cert : {o : Record // Valid o} :=
  ⟨data62_7, finish data62_7 (join (d := 1298054391195577640625) (by decide) data62_7_s0.property data62_7_s1.property) (by decide +kernel)⟩

private def data62_8_s0 : {v : ℕ // Piece 1298054391195577640625 451492580581982143753 2147483648 1055471269282543177468 v} :=
  ⟨0, certify 1298054391195577640625 451492580581982143753 2147483648 1055471269282543177468 0 (by decide +kernel)⟩

private def data62_8_s1 : {v : ℕ // Piece 1298054391195577640625 1055471269282543177468 1649283705 498344280212060980976 v} :=
  ⟨1, certify 1298054391195577640625 1055471269282543177468 1649283705 498344280212060980976 1 (by decide +kernel)⟩

private def data62_8 : Record := (1298054391195577640625, 451492580581982143753, 3796767353, 498344280212060980976, 1)

private def data62_8_cert : {o : Record // Valid o} :=
  ⟨data62_8, finish data62_8 (join (d := 1298054391195577640625) (by decide) data62_8_s0.property data62_8_s1.property) (by decide +kernel)⟩

private def data62_9_s0 : {v : ℕ // Piece 1298054391195577640625 288013642279226406236 2147483648 913866733296650087441 v} :=
  ⟨1, certify 1298054391195577640625 288013642279226406236 2147483648 913866733296650087441 1 (by decide +kernel)⟩

private def data62_9_s1 : {v : ℕ // Piece 1298054391195577640625 913866733296650087441 1649283705 959331842599621018987 v} :=
  ⟨0, certify 1298054391195577640625 913866733296650087441 1649283705 959331842599621018987 0 (by decide +kernel)⟩

private def data62_9 : Record := (1298054391195577640625, 288013642279226406236, 3796767353, 959331842599621018987, 1)

private def data62_9_cert : {o : Record // Valid o} :=
  ⟨data62_9, finish data62_9 (join (d := 1298054391195577640625) (by decide) data62_9_s0.property data62_9_s1.property) (by decide +kernel)⟩

private def data62_10_s0 : {v : ℕ // Piece 1298054391195577640625 35897135793345913402 2147483648 429839479621914258712 v} :=
  ⟨1, certify 1298054391195577640625 35897135793345913402 2147483648 429839479621914258712 1 (by decide +kernel)⟩

private def data62_10_s1 : {v : ℕ // Piece 1298054391195577640625 429839479621914258712 1649283705 48934165546059168659 v} :=
  ⟨1, certify 1298054391195577640625 429839479621914258712 1649283705 48934165546059168659 1 (by decide +kernel)⟩

private def data62_10 : Record := (1298054391195577640625, 35897135793345913402, 3796767353, 48934165546059168659, 0)

private def data62_10_cert : {o : Record // Valid o} :=
  ⟨data62_10, finish data62_10 (join (d := 1298054391195577640625) (by decide) data62_10_s0.property data62_10_s1.property) (by decide +kernel)⟩

private def data62_11_s0 : {v : ℕ // Piece 1298054391195577640625 1289280946808430972914 2147483648 1055127178433098003709 v} :=
  ⟨1, certify 1298054391195577640625 1289280946808430972914 2147483648 1055127178433098003709 1 (by decide +kernel)⟩

private def data62_11_s1 : {v : ℕ // Piece 1298054391195577640625 1055127178433098003709 1649283705 586169017815132107188 v} :=
  ⟨1, certify 1298054391195577640625 1055127178433098003709 1649283705 586169017815132107188 1 (by decide +kernel)⟩

private def data62_11 : Record := (1298054391195577640625, 1289280946808430972914, 3796767353, 586169017815132107188, 0)

private def data62_11_cert : {o : Record // Valid o} :=
  ⟨data62_11, finish data62_11 (join (d := 1298054391195577640625) (by decide) data62_11_s0.property data62_11_s1.property) (by decide +kernel)⟩

private def data62_12_s0 : {v : ℕ // Piece 1298054391195577640625 207242517204925113313 2147483648 1267915346482093703203 v} :=
  ⟨1, certify 1298054391195577640625 207242517204925113313 2147483648 1267915346482093703203 1 (by decide +kernel)⟩

private def data62_12_s1 : {v : ℕ // Piece 1298054391195577640625 1267915346482093703203 1649283705 1072218557341861688246 v} :=
  ⟨1, certify 1298054391195577640625 1267915346482093703203 1649283705 1072218557341861688246 1 (by decide +kernel)⟩

private def data62_12 : Record := (1298054391195577640625, 207242517204925113313, 3796767353, 1072218557341861688246, 0)

private def data62_12_cert : {o : Record // Valid o} :=
  ⟨data62_12, finish data62_12 (join (d := 1298054391195577640625) (by decide) data62_12_s0.property data62_12_s1.property) (by decide +kernel)⟩

private def data62_13_s0 : {v : ℕ // Piece 1298054391195577640625 979740414105849249926 2147483648 1144976826101494678706 v} :=
  ⟨1, certify 1298054391195577640625 979740414105849249926 2147483648 1144976826101494678706 1 (by decide +kernel)⟩

private def data62_13_s1 : {v : ℕ // Piece 1298054391195577640625 1144976826101494678706 1649283705 466828919884447649467 v} :=
  ⟨1, certify 1298054391195577640625 1144976826101494678706 1649283705 466828919884447649467 1 (by decide +kernel)⟩

private def data62_13 : Record := (1298054391195577640625, 979740414105849249926, 3796767353, 466828919884447649467, 0)

private def data62_13_cert : {o : Record // Valid o} :=
  ⟨data62_13, finish data62_13 (join (d := 1298054391195577640625) (by decide) data62_13_s0.property data62_13_s1.property) (by decide +kernel)⟩

private def data62_14_s0 : {v : ℕ // Piece 1298054391195577640625 880469155543175315107 2147483648 1169306118111589207192 v} :=
  ⟨0, certify 1298054391195577640625 880469155543175315107 2147483648 1169306118111589207192 0 (by decide +kernel)⟩

private def data62_14_s1 : {v : ℕ // Piece 1298054391195577640625 1169306118111589207192 1649283705 987255308809881677519 v} :=
  ⟨1, certify 1298054391195577640625 1169306118111589207192 1649283705 987255308809881677519 1 (by decide +kernel)⟩

private def data62_14 : Record := (1298054391195577640625, 880469155543175315107, 3796767353, 987255308809881677519, 1)

private def data62_14_cert : {o : Record // Valid o} :=
  ⟨data62_14, finish data62_14 (join (d := 1298054391195577640625) (by decide) data62_14_s0.property data62_14_s1.property) (by decide +kernel)⟩

private def data62_15_s0 : {v : ℕ // Piece 1298054391195577640625 1238770380226397079599 2147483648 88564356085366264694 v} :=
  ⟨1, certify 1298054391195577640625 1238770380226397079599 2147483648 88564356085366264694 1 (by decide +kernel)⟩

private def data62_15_s1 : {v : ℕ // Piece 1298054391195577640625 88564356085366264694 1649283705 769002466854447983083 v} :=
  ⟨0, certify 1298054391195577640625 88564356085366264694 1649283705 769002466854447983083 0 (by decide +kernel)⟩

private def data62_15 : Record := (1298054391195577640625, 1238770380226397079599, 3796767353, 769002466854447983083, 1)

private def data62_15_cert : {o : Record // Valid o} :=
  ⟨data62_15, finish data62_15 (join (d := 1298054391195577640625) (by decide) data62_15_s0.property data62_15_s1.property) (by decide +kernel)⟩

private def data62_16_s0 : {v : ℕ // Piece 1298054391195577640625 640653434084746488748 2147483648 521675665949666451688 v} :=
  ⟨1, certify 1298054391195577640625 640653434084746488748 2147483648 521675665949666451688 1 (by decide +kernel)⟩

private def data62_16_s1 : {v : ℕ // Piece 1298054391195577640625 521675665949666451688 1649283705 1061926751418902929766 v} :=
  ⟨1, certify 1298054391195577640625 521675665949666451688 1649283705 1061926751418902929766 1 (by decide +kernel)⟩

private def data62_16 : Record := (1298054391195577640625, 640653434084746488748, 3796767353, 1061926751418902929766, 0)

private def data62_16_cert : {o : Record // Valid o} :=
  ⟨data62_16, finish data62_16 (join (d := 1298054391195577640625) (by decide) data62_16_s0.property data62_16_s1.property) (by decide +kernel)⟩

private def data62_17_s0 : {v : ℕ // Piece 1298054391195577640625 397059221020758962456 2147483648 425327147829767150261 v} :=
  ⟨0, certify 1298054391195577640625 397059221020758962456 2147483648 425327147829767150261 0 (by decide +kernel)⟩

private def data62_17_s1 : {v : ℕ // Piece 1298054391195577640625 425327147829767150261 1649283705 463980174141170524852 v} :=
  ⟨1, certify 1298054391195577640625 425327147829767150261 1649283705 463980174141170524852 1 (by decide +kernel)⟩

private def data62_17 : Record := (1298054391195577640625, 397059221020758962456, 3796767353, 463980174141170524852, 1)

private def data62_17_cert : {o : Record // Valid o} :=
  ⟨data62_17, finish data62_17 (join (d := 1298054391195577640625) (by decide) data62_17_s0.property data62_17_s1.property) (by decide +kernel)⟩

private def data62_18_s0 : {v : ℕ // Piece 1298054391195577640625 424218634258985060067 2147483648 1169796230677083795327 v} :=
  ⟨1, certify 1298054391195577640625 424218634258985060067 2147483648 1169796230677083795327 1 (by decide +kernel)⟩

private def data62_18_s1 : {v : ℕ // Piece 1298054391195577640625 1169796230677083795327 1649283705 699331565740603294089 v} :=
  ⟨0, certify 1298054391195577640625 1169796230677083795327 1649283705 699331565740603294089 0 (by decide +kernel)⟩

private def data62_18 : Record := (1298054391195577640625, 424218634258985060067, 3796767353, 699331565740603294089, 1)

private def data62_18_cert : {o : Record // Valid o} :=
  ⟨data62_18, finish data62_18 (join (d := 1298054391195577640625) (by decide) data62_18_s0.property data62_18_s1.property) (by decide +kernel)⟩

private def data62_19_s0 : {v : ℕ // Piece 1298054391195577640625 99083110232754559944 2147483648 652749791259539303514 v} :=
  ⟨0, certify 1298054391195577640625 99083110232754559944 2147483648 652749791259539303514 0 (by decide +kernel)⟩

private def data62_19_s1 : {v : ℕ // Piece 1298054391195577640625 652749791259539303514 1649283705 418952034308315080323 v} :=
  ⟨1, certify 1298054391195577640625 652749791259539303514 1649283705 418952034308315080323 1 (by decide +kernel)⟩

private def data62_19 : Record := (1298054391195577640625, 99083110232754559944, 3796767353, 418952034308315080323, 1)

private def data62_19_cert : {o : Record // Valid o} :=
  ⟨data62_19, finish data62_19 (join (d := 1298054391195577640625) (by decide) data62_19_s0.property data62_19_s1.property) (by decide +kernel)⟩

private def data62_20_s0 : {v : ℕ // Piece 1298054391195577640625 488168391397465138032 2147483648 663292211715353095992 v} :=
  ⟨0, certify 1298054391195577640625 488168391397465138032 2147483648 663292211715353095992 0 (by decide +kernel)⟩

private def data62_20_s1 : {v : ℕ // Piece 1298054391195577640625 663292211715353095992 1649283705 715604221097916834744 v} :=
  ⟨1, certify 1298054391195577640625 663292211715353095992 1649283705 715604221097916834744 1 (by decide +kernel)⟩

private def data62_20 : Record := (1298054391195577640625, 488168391397465138032, 3796767353, 715604221097916834744, 1)

private def data62_20_cert : {o : Record // Valid o} :=
  ⟨data62_20, finish data62_20 (join (d := 1298054391195577640625) (by decide) data62_20_s0.property data62_20_s1.property) (by decide +kernel)⟩

private def data62_21_s0 : {v : ℕ // Piece 1298054391195577640625 1295424890450260327350 2147483648 1225472651709391529100 v} :=
  ⟨0, certify 1298054391195577640625 1295424890450260327350 2147483648 1225472651709391529100 0 (by decide +kernel)⟩

private def data62_21_s1 : {v : ℕ // Piece 1298054391195577640625 1225472651709391529100 1649283705 1128488747398421674950 v} :=
  ⟨1, certify 1298054391195577640625 1225472651709391529100 1649283705 1128488747398421674950 1 (by decide +kernel)⟩

private def data62_21 : Record := (1298054391195577640625, 1295424890450260327350, 3796767353, 1128488747398421674950, 1)

private def data62_21_cert : {o : Record // Valid o} :=
  ⟨data62_21, finish data62_21 (join (d := 1298054391195577640625) (by decide) data62_21_s0.property data62_21_s1.property) (by decide +kernel)⟩

private def data62_22_s0 : {v : ℕ // Piece 1298054391195577640625 601179442470471769875 2147483648 684521129683021928625 v} :=
  ⟨0, certify 1298054391195577640625 601179442470471769875 2147483648 684521129683021928625 0 (by decide +kernel)⟩

private def data62_22_s1 : {v : ℕ // Piece 1298054391195577640625 684521129683021928625 1649283705 777950329463710669125 v} :=
  ⟨0, certify 1298054391195577640625 684521129683021928625 1649283705 777950329463710669125 0 (by decide +kernel)⟩

private def data62_22 : Record := (1298054391195577640625, 601179442470471769875, 3796767353, 777950329463710669125, 0)

private def data62_22_cert : {o : Record // Valid o} :=
  ⟨data62_22, finish data62_22 (join (d := 1298054391195577640625) (by decide) data62_22_s0.property data62_22_s1.property) (by decide +kernel)⟩

private def data62_23_s0 : {v : ℕ // Piece 1298054391195577640625 171193240914013119375 2147483648 949897553593908622500 v} :=
  ⟨1, certify 1298054391195577640625 171193240914013119375 2147483648 949897553593908622500 1 (by decide +kernel)⟩

private def data62_23_s1 : {v : ℕ // Piece 1298054391195577640625 949897553593908622500 1649283705 700428147942619451250 v} :=
  ⟨1, certify 1298054391195577640625 949897553593908622500 1649283705 700428147942619451250 1 (by decide +kernel)⟩

private def data62_23 : Record := (1298054391195577640625, 171193240914013119375, 3796767353, 700428147942619451250, 0)

private def data62_23_cert : {o : Record // Valid o} :=
  ⟨data62_23, finish data62_23 (join (d := 1298054391195577640625) (by decide) data62_23_s0.property data62_23_s1.property) (by decide +kernel)⟩

private def data62_24_s0 : {v : ℕ // Piece 1298054391195577640625 391348730629070589375 2147483648 663481172674903708125 v} :=
  ⟨1, certify 1298054391195577640625 391348730629070589375 2147483648 663481172674903708125 1 (by decide +kernel)⟩

private def data62_24_s1 : {v : ℕ // Piece 1298054391195577640625 663481172674903708125 1649283705 645764822816085472500 v} :=
  ⟨1, certify 1298054391195577640625 663481172674903708125 1649283705 645764822816085472500 1 (by decide +kernel)⟩

private def data62_24 : Record := (1298054391195577640625, 391348730629070589375, 3796767353, 645764822816085472500, 0)

private def data62_24_cert : {o : Record // Valid o} :=
  ⟨data62_24, finish data62_24 (join (d := 1298054391195577640625) (by decide) data62_24_s0.property data62_24_s1.property) (by decide +kernel)⟩

private def data62_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data62_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 1649283705 192304354251196687500 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 1649283705 192304354251196687500 1 (by decide +kernel)⟩

private def data62_25 : Record := (1298054391195577640625, 1249978302632778468750, 3796767353, 192304354251196687500, 0)

private def data62_25_cert : {o : Record // Valid o} :=
  ⟨data62_25, finish data62_25 (join (d := 1298054391195577640625) (by decide) data62_25_s0.property data62_25_s1.property) (by decide +kernel)⟩


private def runs62 : List Record := [data62_0, data62_1, data62_2, data62_3, data62_4, data62_5, data62_6, data62_7, data62_8, data62_9, data62_10, data62_11, data62_12, data62_13, data62_14, data62_15, data62_16, data62_17, data62_18, data62_19, data62_20, data62_21, data62_22, data62_23, data62_24, data62_25]

private lemma cert62 : ∀ o ∈ runs62, Valid o :=
  valid_cons (o := data62_0) data62_0_cert.property (
    valid_cons (o := data62_1) data62_1_cert.property (
    valid_cons (o := data62_2) data62_2_cert.property (
    valid_cons (o := data62_3) data62_3_cert.property (
    valid_cons (o := data62_4) data62_4_cert.property (
    valid_cons (o := data62_5) data62_5_cert.property (
    valid_cons (o := data62_6) data62_6_cert.property (
    valid_cons (o := data62_7) data62_7_cert.property (
    valid_cons (o := data62_8) data62_8_cert.property (
    valid_cons (o := data62_9) data62_9_cert.property (
    valid_cons (o := data62_10) data62_10_cert.property (
    valid_cons (o := data62_11) data62_11_cert.property (
    valid_cons (o := data62_12) data62_12_cert.property (
    valid_cons (o := data62_13) data62_13_cert.property (
    valid_cons (o := data62_14) data62_14_cert.property (
    valid_cons (o := data62_15) data62_15_cert.property (
    valid_cons (o := data62_16) data62_16_cert.property (
    valid_cons (o := data62_17) data62_17_cert.property (
    valid_cons (o := data62_18) data62_18_cert.property (
    valid_cons (o := data62_19) data62_19_cert.property (
    valid_cons (o := data62_20) data62_20_cert.property (
    valid_cons (o := data62_21) data62_21_cert.property (
    valid_cons (o := data62_22) data62_22_cert.property (
    valid_cons (o := data62_23) data62_23_cert.property (
    valid_cons (o := data62_24) data62_24_cert.property (
    valid_cons (o := data62_25) data62_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row62 : Covered 62 :=
  col27 62 (by decide) runs62 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert62 (by decide +kernel)

private def data63_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data63_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 1710519705 29209622220425834492 v} :=
  ⟨1, certify 48076088562799171875 9399789213654990406 1710519705 29209622220425834492 1 (by decide +kernel)⟩

private def data63_0 : Record := (48076088562799171875, 1, 3858003353, 29209622220425834492, 0)

private def data63_0_cert : {o : Record // Valid o} :=
  ⟨data63_0, finish data63_0 (join (d := 48076088562799171875) (by decide) data63_0_s0.property data63_0_s1.property) (by decide +kernel)⟩

private def data63_1_s0 : {v : ℕ // Piece 48076088562799171875 14761603782453077257 2147483648 43810415206000593217 v} :=
  ⟨1, certify 48076088562799171875 14761603782453077257 2147483648 43810415206000593217 1 (by decide +kernel)⟩

private def data63_1_s1 : {v : ℕ // Piece 48076088562799171875 43810415206000593217 1710519705 8744462528915207819 v} :=
  ⟨0, certify 48076088562799171875 43810415206000593217 1710519705 8744462528915207819 0 (by decide +kernel)⟩

private def data63_1 : Record := (48076088562799171875, 14761603782453077257, 3858003353, 8744462528915207819, 1)

private def data63_1_cert : {o : Record // Valid o} :=
  ⟨data63_1, finish data63_1 (join (d := 48076088562799171875) (by decide) data63_1_s0.property data63_1_s1.property) (by decide +kernel)⟩

private def data63_2_s0 : {v : ℕ // Piece 48076088562799171875 22328710489976005749 2147483648 1995721276284437844 v} :=
  ⟨1, certify 48076088562799171875 22328710489976005749 2147483648 1995721276284437844 1 (by decide +kernel)⟩

private def data63_2_s1 : {v : ℕ // Piece 48076088562799171875 1995721276284437844 1710519705 39119773972989916383 v} :=
  ⟨1, certify 48076088562799171875 1995721276284437844 1710519705 39119773972989916383 1 (by decide +kernel)⟩

private def data63_2 : Record := (48076088562799171875, 22328710489976005749, 3858003353, 39119773972989916383, 0)

private def data63_2_cert : {o : Record // Valid o} :=
  ⟨data63_2, finish data63_2 (join (d := 48076088562799171875) (by decide) data63_2_s0.property data63_2_s1.property) (by decide +kernel)⟩

private def data63_3_s0 : {v : ℕ // Piece 48076088562799171875 7678599964680691418 2147483648 42612955461650520083 v} :=
  ⟨1, certify 48076088562799171875 7678599964680691418 2147483648 42612955461650520083 1 (by decide +kernel)⟩

private def data63_3_s1 : {v : ℕ // Piece 48076088562799171875 42612955461650520083 1710519705 3269437356525024031 v} :=
  ⟨0, certify 48076088562799171875 42612955461650520083 1710519705 3269437356525024031 0 (by decide +kernel)⟩

private def data63_3 : Record := (48076088562799171875, 7678599964680691418, 3858003353, 3269437356525024031, 1)

private def data63_3_cert : {o : Record // Valid o} :=
  ⟨data63_3, finish data63_3 (join (d := 48076088562799171875) (by decide) data63_3_s0.property data63_3_s1.property) (by decide +kernel)⟩

private def data63_4_s0 : {v : ℕ // Piece 48076088562799171875 16469732113594245521 2147483648 12373445042495737151 v} :=
  ⟨0, certify 48076088562799171875 16469732113594245521 2147483648 12373445042495737151 0 (by decide +kernel)⟩

private def data63_4_s1 : {v : ℕ // Piece 48076088562799171875 12373445042495737151 1710519705 19004508831607216582 v} :=
  ⟨1, certify 48076088562799171875 12373445042495737151 1710519705 19004508831607216582 1 (by decide +kernel)⟩

private def data63_4 : Record := (48076088562799171875, 16469732113594245521, 3858003353, 19004508831607216582, 1)

private def data63_4_cert : {o : Record // Valid o} :=
  ⟨data63_4, finish data63_4 (join (d := 48076088562799171875) (by decide) data63_4_s0.property data63_4_s1.property) (by decide +kernel)⟩

private def data63_5_s0 : {v : ℕ // Piece 48076088562799171875 34351052711809311597 2147483648 19280497394310600882 v} :=
  ⟨1, certify 48076088562799171875 34351052711809311597 2147483648 19280497394310600882 1 (by decide +kernel)⟩

private def data63_5_s1 : {v : ℕ // Piece 48076088562799171875 19280497394310600882 1710519705 12648607795640406849 v} :=
  ⟨1, certify 48076088562799171875 19280497394310600882 1710519705 12648607795640406849 1 (by decide +kernel)⟩

private def data63_5 : Record := (48076088562799171875, 34351052711809311597, 3858003353, 12648607795640406849, 0)

private def data63_5_cert : {o : Record // Valid o} :=
  ⟨data63_5, finish data63_5 (join (d := 48076088562799171875) (by decide) data63_5_s0.property data63_5_s1.property) (by decide +kernel)⟩

private def data63_6_s0 : {v : ℕ // Piece 48076088562799171875 38393322649124160379 2147483648 30485285117430339499 v} :=
  ⟨1, certify 48076088562799171875 38393322649124160379 2147483648 30485285117430339499 1 (by decide +kernel)⟩

private def data63_6_s1 : {v : ℕ // Piece 48076088562799171875 30485285117430339499 1710519705 17975818217402304968 v} :=
  ⟨1, certify 48076088562799171875 30485285117430339499 1710519705 17975818217402304968 1 (by decide +kernel)⟩

private def data63_6 : Record := (48076088562799171875, 38393322649124160379, 3858003353, 17975818217402304968, 0)

private def data63_6_cert : {o : Record // Valid o} :=
  ⟨data63_6, finish data63_6 (join (d := 48076088562799171875) (by decide) data63_6_s0.property data63_6_s1.property) (by decide +kernel)⟩

private def data63_7_s0 : {v : ℕ // Piece 48076088562799171875 30441238147391432953 2147483648 43349762465600483293 v} :=
  ⟨1, certify 48076088562799171875 30441238147391432953 2147483648 43349762465600483293 1 (by decide +kernel)⟩

private def data63_7_s1 : {v : ℕ // Piece 48076088562799171875 43349762465600483293 1710519705 12858639857256689876 v} :=
  ⟨0, certify 48076088562799171875 43349762465600483293 1710519705 12858639857256689876 0 (by decide +kernel)⟩

private def data63_7 : Record := (48076088562799171875, 30441238147391432953, 3858003353, 12858639857256689876, 1)

private def data63_7_cert : {o : Record // Valid o} :=
  ⟨data63_7, finish data63_7 (join (d := 48076088562799171875) (by decide) data63_7_s0.property data63_7_s1.property) (by decide +kernel)⟩

private def data63_8_s0 : {v : ℕ // Piece 48076088562799171875 3235305222754836156 2147483648 11199698420688294336 v} :=
  ⟨0, certify 48076088562799171875 3235305222754836156 2147483648 11199698420688294336 0 (by decide +kernel)⟩

private def data63_8_s1 : {v : ℕ // Piece 48076088562799171875 11199698420688294336 1710519705 24432250237956039627 v} :=
  ⟨1, certify 48076088562799171875 11199698420688294336 1710519705 24432250237956039627 1 (by decide +kernel)⟩

private def data63_8 : Record := (48076088562799171875, 3235305222754836156, 3858003353, 24432250237956039627, 1)

private def data63_8_cert : {o : Record // Valid o} :=
  ⟨data63_8, finish data63_8 (join (d := 48076088562799171875) (by decide) data63_8_s0.property data63_8_s1.property) (by decide +kernel)⟩

private def data63_9_s0 : {v : ℕ // Piece 48076088562799171875 38575027341165486917 2147483648 2083773056476002677 v} :=
  ⟨0, certify 48076088562799171875 38575027341165486917 2147483648 2083773056476002677 0 (by decide +kernel)⟩

private def data63_9_s1 : {v : ℕ // Piece 48076088562799171875 2083773056476002677 1710519705 3399330789256138039 v} :=
  ⟨1, certify 48076088562799171875 2083773056476002677 1710519705 3399330789256138039 1 (by decide +kernel)⟩

private def data63_9 : Record := (48076088562799171875, 38575027341165486917, 3858003353, 3399330789256138039, 1)

private def data63_9_cert : {o : Record // Valid o} :=
  ⟨data63_9, finish data63_9 (join (d := 48076088562799171875) (by decide) data63_9_s0.property data63_9_s1.property) (by decide +kernel)⟩

private def data63_10_s0 : {v : ℕ // Piece 48076088562799171875 38157609694261233869 2147483648 3129333254709620189 v} :=
  ⟨1, certify 48076088562799171875 38157609694261233869 2147483648 3129333254709620189 1 (by decide +kernel)⟩

private def data63_10_s1 : {v : ℕ // Piece 48076088562799171875 3129333254709620189 1710519705 40878722212696887673 v} :=
  ⟨1, certify 48076088562799171875 3129333254709620189 1710519705 40878722212696887673 1 (by decide +kernel)⟩

private def data63_10 : Record := (48076088562799171875, 38157609694261233869, 3858003353, 40878722212696887673, 0)

private def data63_10_cert : {o : Record // Valid o} :=
  ⟨data63_10, finish data63_10 (join (d := 48076088562799171875) (by decide) data63_10_s0.property data63_10_s1.property) (by decide +kernel)⟩

private def data63_11_s0 : {v : ℕ // Piece 48076088562799171875 33982348373782424133 2147483648 13348989255447367998 v} :=
  ⟨0, certify 48076088562799171875 33982348373782424133 2147483648 13348989255447367998 0 (by decide +kernel)⟩

private def data63_11_s1 : {v : ℕ // Piece 48076088562799171875 13348989255447367998 1710519705 41330985359827642311 v} :=
  ⟨1, certify 48076088562799171875 13348989255447367998 1710519705 41330985359827642311 1 (by decide +kernel)⟩

private def data63_11 : Record := (48076088562799171875, 33982348373782424133, 3858003353, 41330985359827642311, 1)

private def data63_11_cert : {o : Record // Valid o} :=
  ⟨data63_11, finish data63_11 (join (d := 48076088562799171875) (by decide) data63_11_s0.property data63_11_s1.property) (by decide +kernel)⟩

private def data63_12_s0 : {v : ℕ // Piece 48076088562799171875 686314453071412021 2147483648 16009865148478929901 v} :=
  ⟨0, certify 48076088562799171875 686314453071412021 2147483648 16009865148478929901 0 (by decide +kernel)⟩

private def data63_12_s1 : {v : ℕ // Piece 48076088562799171875 16009865148478929901 1710519705 37538850410440962707 v} :=
  ⟨1, certify 48076088562799171875 16009865148478929901 1710519705 37538850410440962707 1 (by decide +kernel)⟩

private def data63_12 : Record := (48076088562799171875, 686314453071412021, 3858003353, 37538850410440962707, 1)

private def data63_12_cert : {o : Record // Valid o} :=
  ⟨data63_12, finish data63_12 (join (d := 48076088562799171875) (by decide) data63_12_s0.property data63_12_s1.property) (by decide +kernel)⟩

private def data63_13_s0 : {v : ℕ // Piece 48076088562799171875 44367673078440852472 2147483648 18861475020249711757 v} :=
  ⟨1, certify 48076088562799171875 44367673078440852472 2147483648 18861475020249711757 1 (by decide +kernel)⟩

private def data63_13_s1 : {v : ℕ // Piece 48076088562799171875 18861475020249711757 1710519705 1156051571329970474 v} :=
  ⟨0, certify 48076088562799171875 18861475020249711757 1710519705 1156051571329970474 0 (by decide +kernel)⟩

private def data63_13 : Record := (48076088562799171875, 44367673078440852472, 3858003353, 1156051571329970474, 1)

private def data63_13_cert : {o : Record // Valid o} :=
  ⟨data63_13, finish data63_13 (join (d := 48076088562799171875) (by decide) data63_13_s0.property data63_13_s1.property) (by decide +kernel)⟩

private def data63_14_s0 : {v : ℕ // Piece 48076088562799171875 10872036273290082504 2147483648 37447119106428503499 v} :=
  ⟨0, certify 48076088562799171875 10872036273290082504 2147483648 37447119106428503499 0 (by decide +kernel)⟩

private def data63_14_s1 : {v : ℕ // Piece 48076088562799171875 37447119106428503499 1710519705 8972094863743646718 v} :=
  ⟨0, certify 48076088562799171875 37447119106428503499 1710519705 8972094863743646718 0 (by decide +kernel)⟩

private def data63_14 : Record := (48076088562799171875, 10872036273290082504, 3858003353, 8972094863743646718, 0)

private def data63_14_cert : {o : Record // Valid o} :=
  ⟨data63_14, finish data63_14 (join (d := 48076088562799171875) (by decide) data63_14_s0.property data63_14_s1.property) (by decide +kernel)⟩

private def data63_15_s0 : {v : ℕ // Piece 48076088562799171875 32683926221068339703 2147483648 37701028840300451918 v} :=
  ⟨0, certify 48076088562799171875 32683926221068339703 2147483648 37701028840300451918 0 (by decide +kernel)⟩

private def data63_15_s1 : {v : ℕ // Piece 48076088562799171875 37701028840300451918 1710519705 25239555578566623376 v} :=
  ⟨1, certify 48076088562799171875 37701028840300451918 1710519705 25239555578566623376 1 (by decide +kernel)⟩

private def data63_15 : Record := (48076088562799171875, 32683926221068339703, 3858003353, 25239555578566623376, 1)

private def data63_15_cert : {o : Record // Valid o} :=
  ⟨data63_15, finish data63_15 (join (d := 48076088562799171875) (by decide) data63_15_s0.property data63_15_s1.property) (by decide +kernel)⟩

private def data63_16_s0 : {v : ℕ // Piece 48076088562799171875 2651454940842268526 2147483648 1778206015637433431 v} :=
  ⟨1, certify 48076088562799171875 2651454940842268526 2147483648 1778206015637433431 1 (by decide +kernel)⟩

private def data63_16_s1 : {v : ℕ // Piece 48076088562799171875 1778206015637433431 1710519705 11961344810976767542 v} :=
  ⟨0, certify 48076088562799171875 1778206015637433431 1710519705 11961344810976767542 0 (by decide +kernel)⟩

private def data63_16 : Record := (48076088562799171875, 2651454940842268526, 3858003353, 11961344810976767542, 1)

private def data63_16_cert : {o : Record // Valid o} :=
  ⟨data63_16, finish data63_16 (join (d := 48076088562799171875) (by decide) data63_16_s0.property data63_16_s1.property) (by decide +kernel)⟩

private def data63_17_s0 : {v : ℕ // Piece 48076088562799171875 18826645980941049132 2147483648 34509543476572690092 v} :=
  ⟨1, certify 48076088562799171875 18826645980941049132 2147483648 34509543476572690092 1 (by decide +kernel)⟩

private def data63_17_s1 : {v : ℕ // Piece 48076088562799171875 34509543476572690092 1710519705 28189499342328151569 v} :=
  ⟨1, certify 48076088562799171875 34509543476572690092 1710519705 28189499342328151569 1 (by decide +kernel)⟩

private def data63_17 : Record := (48076088562799171875, 18826645980941049132, 3858003353, 28189499342328151569, 0)

private def data63_17_cert : {o : Record // Valid o} :=
  ⟨data63_17, finish data63_17 (join (d := 48076088562799171875) (by decide) data63_17_s0.property data63_17_s1.property) (by decide +kernel)⟩

private def data63_18_s0 : {v : ℕ // Piece 48076088562799171875 42954089569450451874 2147483648 39799305544347048969 v} :=
  ⟨1, certify 48076088562799171875 42954089569450451874 2147483648 39799305544347048969 1 (by decide +kernel)⟩

private def data63_18_s1 : {v : ℕ // Piece 48076088562799171875 39799305544347048969 1710519705 44389178494410144258 v} :=
  ⟨1, certify 48076088562799171875 39799305544347048969 1710519705 44389178494410144258 1 (by decide +kernel)⟩

private def data63_18 : Record := (48076088562799171875, 42954089569450451874, 3858003353, 44389178494410144258, 0)

private def data63_18_cert : {o : Record // Valid o} :=
  ⟨data63_18, finish data63_18 (join (d := 48076088562799171875) (by decide) data63_18_s0.property data63_18_s1.property) (by decide +kernel)⟩

private def data63_19_s0 : {v : ℕ // Piece 48076088562799171875 3792329447429889918 2147483648 3625753035853861083 v} :=
  ⟨0, certify 48076088562799171875 3792329447429889918 2147483648 3625753035853861083 0 (by decide +kernel)⟩

private def data63_19_s1 : {v : ℕ // Piece 48076088562799171875 3625753035853861083 1710519705 35977452819123404781 v} :=
  ⟨0, certify 48076088562799171875 3625753035853861083 1710519705 35977452819123404781 0 (by decide +kernel)⟩

private def data63_19 : Record := (48076088562799171875, 3792329447429889918, 3858003353, 35977452819123404781, 0)

private def data63_19_cert : {o : Record // Valid o} :=
  ⟨data63_19, finish data63_19 (join (d := 48076088562799171875) (by decide) data63_19_s0.property data63_19_s1.property) (by decide +kernel)⟩

private def data63_20_s0 : {v : ℕ // Piece 48076088562799171875 45325828100393730900 2147483648 36613576772316011025 v} :=
  ⟨0, certify 48076088562799171875 45325828100393730900 2147483648 36613576772316011025 0 (by decide +kernel)⟩

private def data63_20_s1 : {v : ℕ // Piece 48076088562799171875 36613576772316011025 1710519705 1882657280844718425 v} :=
  ⟨1, certify 48076088562799171875 36613576772316011025 1710519705 1882657280844718425 1 (by decide +kernel)⟩

private def data63_20 : Record := (48076088562799171875, 45325828100393730900, 3858003353, 1882657280844718425, 1)

private def data63_20_cert : {o : Record // Valid o} :=
  ⟨data63_20, finish data63_20 (join (d := 48076088562799171875) (by decide) data63_20_s0.property data63_20_s1.property) (by decide +kernel)⟩

private def data63_21_s0 : {v : ℕ // Piece 48076088562799171875 8797746836890033875 2147483648 22652977883689253250 v} :=
  ⟨0, certify 48076088562799171875 8797746836890033875 2147483648 22652977883689253250 0 (by decide +kernel)⟩

private def data63_21_s1 : {v : ℕ // Piece 48076088562799171875 22652977883689253250 1710519705 24190136095775369625 v} :=
  ⟨1, certify 48076088562799171875 22652977883689253250 1710519705 24190136095775369625 1 (by decide +kernel)⟩

private def data63_21 : Record := (48076088562799171875, 8797746836890033875, 3858003353, 24190136095775369625, 1)

private def data63_21_cert : {o : Record // Valid o} :=
  ⟨data63_21, finish data63_21 (join (d := 48076088562799171875) (by decide) data63_21_s0.property data63_21_s1.property) (by decide +kernel)⟩

private def data63_22_s0 : {v : ℕ // Piece 48076088562799171875 7315033535163978750 2147483648 47321288269867513125 v} :=
  ⟨1, certify 48076088562799171875 7315033535163978750 2147483648 47321288269867513125 1 (by decide +kernel)⟩

private def data63_22_s1 : {v : ℕ // Piece 48076088562799171875 47321288269867513125 1710519705 9617680113634451250 v} :=
  ⟨1, certify 48076088562799171875 47321288269867513125 1710519705 9617680113634451250 1 (by decide +kernel)⟩

private def data63_22 : Record := (48076088562799171875, 7315033535163978750, 3858003353, 9617680113634451250, 0)

private def data63_22_cert : {o : Record // Valid o} :=
  ⟨data63_22, finish data63_22 (join (d := 48076088562799171875) (by decide) data63_22_s0.property data63_22_s1.property) (by decide +kernel)⟩

private def data63_23_s0 : {v : ℕ // Piece 48076088562799171875 10000381310754738750 2147483648 40126937157745948125 v} :=
  ⟨0, certify 48076088562799171875 10000381310754738750 2147483648 40126937157745948125 0 (by decide +kernel)⟩

private def data63_23_s1 : {v : ℕ // Piece 48076088562799171875 40126937157745948125 1710519705 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 40126937157745948125 1710519705 9868706842348777500 1 (by decide +kernel)⟩

private def data63_23 : Record := (48076088562799171875, 10000381310754738750, 3858003353, 9868706842348777500, 1)

private def data63_23_cert : {o : Record // Valid o} :=
  ⟨data63_23, finish data63_23 (join (d := 48076088562799171875) (by decide) data63_23_s0.property data63_23_s1.property) (by decide +kernel)⟩

private def data63_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data63_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 1710519705 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 1710519705 36981606586768593750 0 (by decide +kernel)⟩

private def data63_24 : Record := (48076088562799171875, 22188963952061156250, 3858003353, 36981606586768593750, 1)

private def data63_24_cert : {o : Record // Valid o} :=
  ⟨data63_24, finish data63_24 (join (d := 48076088562799171875) (by decide) data63_24_s0.property data63_24_s1.property) (by decide +kernel)⟩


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
private lemma row63 : Covered 63 :=
  col26 63 (by decide) runs63 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert63 (by decide +kernel)

private def data94_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data94_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 0 (by decide +kernel)⟩

private def data94_0_s2 : {v : ℕ // Piece 1298054391195577640625 74865356524638044836 1461352057 81208484991713766992 v} :=
  ⟨1, certify 1298054391195577640625 74865356524638044836 1461352057 81208484991713766992 1 (by decide +kernel)⟩

private def data94_0 : Record := (1298054391195577640625, 1, 5756319353, 81208484991713766992, 1)

private def data94_0_cert : {o : Record // Valid o} :=
  ⟨data94_0, finish data94_0 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_0_s0.property data94_0_s1.property) data94_0_s2.property) (by decide +kernel)⟩

private def data94_1_s0 : {v : ℕ // Piece 1298054391195577640625 403369096119521456606 2147483648 258733082894912118911 v} :=
  ⟨1, certify 1298054391195577640625 403369096119521456606 2147483648 258733082894912118911 1 (by decide +kernel)⟩

private def data94_1_s1 : {v : ℕ // Piece 1298054391195577640625 258733082894912118911 2147483648 734090943440166652241 v} :=
  ⟨1, certify 1298054391195577640625 258733082894912118911 2147483648 734090943440166652241 1 (by decide +kernel)⟩

private def data94_1_s2 : {v : ℕ // Piece 1298054391195577640625 734090943440166652241 1461352057 15147658671710539777 v} :=
  ⟨1, certify 1298054391195577640625 734090943440166652241 1461352057 15147658671710539777 1 (by decide +kernel)⟩

private def data94_1 : Record := (1298054391195577640625, 403369096119521456606, 5756319353, 15147658671710539777, 1)

private def data94_1_cert : {o : Record // Valid o} :=
  ⟨data94_1, finish data94_1 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_1_s0.property data94_1_s1.property) data94_1_s2.property) (by decide +kernel)⟩

private def data94_2_s0 : {v : ℕ // Piece 1298054391195577640625 131733856890006694567 2147483648 763577656695080152327 v} :=
  ⟨0, certify 1298054391195577640625 131733856890006694567 2147483648 763577656695080152327 0 (by decide +kernel)⟩

private def data94_2_s1 : {v : ℕ // Piece 1298054391195577640625 763577656695080152327 2147483648 545038628381556762262 v} :=
  ⟨1, certify 1298054391195577640625 763577656695080152327 2147483648 545038628381556762262 1 (by decide +kernel)⟩

private def data94_2_s2 : {v : ℕ // Piece 1298054391195577640625 545038628381556762262 1461352057 235052363372071613714 v} :=
  ⟨0, certify 1298054391195577640625 545038628381556762262 1461352057 235052363372071613714 0 (by decide +kernel)⟩

private def data94_2 : Record := (1298054391195577640625, 131733856890006694567, 5756319353, 235052363372071613714, 1)

private def data94_2_cert : {o : Record // Valid o} :=
  ⟨data94_2, finish data94_2 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_2_s0.property data94_2_s1.property) data94_2_s2.property) (by decide +kernel)⟩

private def data94_3_s0 : {v : ℕ // Piece 1298054391195577640625 912503249076565561319 2147483648 1268196049815569314889 v} :=
  ⟨0, certify 1298054391195577640625 912503249076565561319 2147483648 1268196049815569314889 0 (by decide +kernel)⟩

private def data94_3_s1 : {v : ℕ // Piece 1298054391195577640625 1268196049815569314889 2147483648 1190853299786140720559 v} :=
  ⟨0, certify 1298054391195577640625 1268196049815569314889 2147483648 1190853299786140720559 0 (by decide +kernel)⟩

private def data94_3_s2 : {v : ℕ // Piece 1298054391195577640625 1190853299786140720559 1461352057 1028139768355652401198 v} :=
  ⟨1, certify 1298054391195577640625 1190853299786140720559 1461352057 1028139768355652401198 1 (by decide +kernel)⟩

private def data94_3 : Record := (1298054391195577640625, 912503249076565561319, 5756319353, 1028139768355652401198, 1)

private def data94_3_cert : {o : Record // Valid o} :=
  ⟨data94_3, finish data94_3 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_3_s0.property data94_3_s1.property) data94_3_s2.property) (by decide +kernel)⟩

private def data94_4_s0 : {v : ℕ // Piece 1298054391195577640625 65363457464340190528 2147483648 261005645319690121243 v} :=
  ⟨0, certify 1298054391195577640625 65363457464340190528 2147483648 261005645319690121243 0 (by decide +kernel)⟩

private def data94_4_s1 : {v : ℕ // Piece 1298054391195577640625 261005645319690121243 2147483648 402120693317346529033 v} :=
  ⟨1, certify 1298054391195577640625 261005645319690121243 2147483648 402120693317346529033 1 (by decide +kernel)⟩

private def data94_4_s2 : {v : ℕ // Piece 1298054391195577640625 402120693317346529033 1461352057 1283220638328768764276 v} :=
  ⟨0, certify 1298054391195577640625 402120693317346529033 1461352057 1283220638328768764276 0 (by decide +kernel)⟩

private def data94_4 : Record := (1298054391195577640625, 65363457464340190528, 5756319353, 1283220638328768764276, 1)

private def data94_4_cert : {o : Record // Valid o} :=
  ⟨data94_4, finish data94_4 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_4_s0.property data94_4_s1.property) data94_4_s2.property) (by decide +kernel)⟩

private def data94_5_s0 : {v : ℕ // Piece 1298054391195577640625 904281049728015300551 2147483648 763305059794306654331 v} :=
  ⟨1, certify 1298054391195577640625 904281049728015300551 2147483648 763305059794306654331 1 (by decide +kernel)⟩

private def data94_5_s1 : {v : ℕ // Piece 1298054391195577640625 763305059794306654331 2147483648 821201073239758285886 v} :=
  ⟨1, certify 1298054391195577640625 763305059794306654331 2147483648 821201073239758285886 1 (by decide +kernel)⟩

private def data94_5_s2 : {v : ℕ // Piece 1298054391195577640625 821201073239758285886 1461352057 1111569884936742837592 v} :=
  ⟨0, certify 1298054391195577640625 821201073239758285886 1461352057 1111569884936742837592 0 (by decide +kernel)⟩

private def data94_5 : Record := (1298054391195577640625, 904281049728015300551, 5756319353, 1111569884936742837592, 0)

private def data94_5_cert : {o : Record // Valid o} :=
  ⟨data94_5, finish data94_5 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_5_s0.property data94_5_s1.property) data94_5_s2.property) (by decide +kernel)⟩

private def data94_6_s0 : {v : ℕ // Piece 1298054391195577640625 1166960745782293748857 2147483648 706153330614129059692 v} :=
  ⟨1, certify 1298054391195577640625 1166960745782293748857 2147483648 706153330614129059692 1 (by decide +kernel)⟩

private def data94_6_s1 : {v : ℕ // Piece 1298054391195577640625 706153330614129059692 2147483648 206534548242088596202 v} :=
  ⟨0, certify 1298054391195577640625 706153330614129059692 2147483648 206534548242088596202 0 (by decide +kernel)⟩

private def data94_6_s2 : {v : ℕ // Piece 1298054391195577640625 206534548242088596202 1461352057 145848634202139156269 v} :=
  ⟨0, certify 1298054391195577640625 206534548242088596202 1461352057 145848634202139156269 0 (by decide +kernel)⟩

private def data94_6 : Record := (1298054391195577640625, 1166960745782293748857, 5756319353, 145848634202139156269, 1)

private def data94_6_cert : {o : Record // Valid o} :=
  ⟨data94_6, finish data94_6 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_6_s0.property data94_6_s1.property) data94_6_s2.property) (by decide +kernel)⟩

private def data94_7_s0 : {v : ℕ // Piece 1298054391195577640625 313541897623016014349 2147483648 499373031116866445069 v} :=
  ⟨0, certify 1298054391195577640625 313541897623016014349 2147483648 499373031116866445069 0 (by decide +kernel)⟩

private def data94_7_s1 : {v : ℕ // Piece 1298054391195577640625 499373031116866445069 2147483648 853421424300536179889 v} :=
  ⟨1, certify 1298054391195577640625 499373031116866445069 2147483648 853421424300536179889 1 (by decide +kernel)⟩

private def data94_7_s2 : {v : ℕ // Piece 1298054391195577640625 853421424300536179889 1461352057 789302550340581646333 v} :=
  ⟨0, certify 1298054391195577640625 853421424300536179889 1461352057 789302550340581646333 0 (by decide +kernel)⟩

private def data94_7 : Record := (1298054391195577640625, 313541897623016014349, 5756319353, 789302550340581646333, 1)

private def data94_7_cert : {o : Record // Valid o} :=
  ⟨data94_7, finish data94_7 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_7_s0.property data94_7_s1.property) data94_7_s2.property) (by decide +kernel)⟩

private def data94_8_s0 : {v : ℕ // Piece 1298054391195577640625 739740285023634724378 2147483648 498257776336745364343 v} :=
  ⟨0, certify 1298054391195577640625 739740285023634724378 2147483648 498257776336745364343 0 (by decide +kernel)⟩

private def data94_8_s1 : {v : ℕ // Piece 1298054391195577640625 498257776336745364343 2147483648 129476614892258696383 v} :=
  ⟨0, certify 1298054391195577640625 498257776336745364343 2147483648 129476614892258696383 0 (by decide +kernel)⟩

private def data94_8_s2 : {v : ℕ // Piece 1298054391195577640625 129476614892258696383 1461352057 133910280567793302851 v} :=
  ⟨1, certify 1298054391195577640625 129476614892258696383 1461352057 133910280567793302851 1 (by decide +kernel)⟩

private def data94_8 : Record := (1298054391195577640625, 739740285023634724378, 5756319353, 133910280567793302851, 1)

private def data94_8_cert : {o : Record // Valid o} :=
  ⟨data94_8, finish data94_8 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_8_s0.property data94_8_s1.property) data94_8_s2.property) (by decide +kernel)⟩

private def data94_9_s0 : {v : ℕ // Piece 1298054391195577640625 216026679386531556236 2147483648 883714299277999393691 v} :=
  ⟨1, certify 1298054391195577640625 216026679386531556236 2147483648 883714299277999393691 1 (by decide +kernel)⟩

private def data94_9_s1 : {v : ℕ // Piece 1298054391195577640625 883714299277999393691 2147483648 113039897769369194171 v} :=
  ⟨0, certify 1298054391195577640625 883714299277999393691 2147483648 113039897769369194171 0 (by decide +kernel)⟩

private def data94_9_s2 : {v : ℕ // Piece 1298054391195577640625 113039897769369194171 1461352057 745410582680672562112 v} :=
  ⟨1, certify 1298054391195577640625 113039897769369194171 1461352057 745410582680672562112 1 (by decide +kernel)⟩

private def data94_9 : Record := (1298054391195577640625, 216026679386531556236, 5756319353, 745410582680672562112, 0)

private def data94_9_cert : {o : Record // Valid o} :=
  ⟨data94_9, finish data94_9 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_9_s0.property data94_9_s1.property) data94_9_s2.property) (by decide +kernel)⟩

private def data94_10_s0 : {v : ℕ // Piece 1298054391195577640625 1180039866944014537777 2147483648 1169898193342392911212 v} :=
  ⟨1, certify 1298054391195577640625 1180039866944014537777 2147483648 1169898193342392911212 1 (by decide +kernel)⟩

private def data94_10_s1 : {v : ℕ // Piece 1298054391195577640625 1169898193342392911212 2147483648 429101963500016566447 v} :=
  ⟨0, certify 1298054391195577640625 1169898193342392911212 2147483648 429101963500016566447 0 (by decide +kernel)⟩

private def data94_10_s2 : {v : ℕ // Piece 1298054391195577640625 429101963500016566447 1461352057 643872934351678531784 v} :=
  ⟨1, certify 1298054391195577640625 429101963500016566447 1461352057 643872934351678531784 1 (by decide +kernel)⟩

private def data94_10 : Record := (1298054391195577640625, 1180039866944014537777, 5756319353, 643872934351678531784, 0)

private def data94_10_cert : {o : Record // Valid o} :=
  ⟨data94_10, finish data94_10 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_10_s0.property data94_10_s1.property) data94_10_s2.property) (by decide +kernel)⟩

private def data94_11_s0 : {v : ℕ // Piece 1298054391195577640625 913994842159741989164 2147483648 996104042439029507459 v} :=
  ⟨1, certify 1298054391195577640625 913994842159741989164 2147483648 996104042439029507459 1 (by decide +kernel)⟩

private def data94_11_s1 : {v : ℕ // Piece 1298054391195577640625 996104042439029507459 2147483648 413084759705686688354 v} :=
  ⟨1, certify 1298054391195577640625 996104042439029507459 2147483648 413084759705686688354 1 (by decide +kernel)⟩

private def data94_11_s2 : {v : ℕ // Piece 1298054391195577640625 413084759705686688354 1461352057 544045095514501937188 v} :=
  ⟨1, certify 1298054391195577640625 413084759705686688354 1461352057 544045095514501937188 1 (by decide +kernel)⟩

private def data94_11 : Record := (1298054391195577640625, 913994842159741989164, 5756319353, 544045095514501937188, 1)

private def data94_11_cert : {o : Record // Valid o} :=
  ⟨data94_11, finish data94_11 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_11_s0.property data94_11_s1.property) data94_11_s2.property) (by decide +kernel)⟩

private def data94_12_s0 : {v : ℕ // Piece 1298054391195577640625 177204125467907699563 2147483648 187504106830461064453 v} :=
  ⟨1, certify 1298054391195577640625 177204125467907699563 2147483648 187504106830461064453 1 (by decide +kernel)⟩

private def data94_12_s1 : {v : ℕ // Piece 1298054391195577640625 187504106830461064453 2147483648 1282483314367205841043 v} :=
  ⟨0, certify 1298054391195577640625 187504106830461064453 2147483648 1282483314367205841043 0 (by decide +kernel)⟩

private def data94_12_s2 : {v : ℕ // Piece 1298054391195577640625 1282483314367205841043 1461352057 218998187800060802621 v} :=
  ⟨1, certify 1298054391195577640625 1282483314367205841043 1461352057 218998187800060802621 1 (by decide +kernel)⟩

private def data94_12 : Record := (1298054391195577640625, 177204125467907699563, 5756319353, 218998187800060802621, 0)

private def data94_12_cert : {o : Record // Valid o} :=
  ⟨data94_12, finish data94_12 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_12_s0.property data94_12_s1.property) data94_12_s2.property) (by decide +kernel)⟩

private def data94_13_s0 : {v : ℕ // Piece 1298054391195577640625 426111986177128104926 2147483648 481794443202260355581 v} :=
  ⟨0, certify 1298054391195577640625 426111986177128104926 2147483648 481794443202260355581 0 (by decide +kernel)⟩

private def data94_13_s1 : {v : ℕ // Piece 1298054391195577640625 481794443202260355581 2147483648 339114799480770946511 v} :=
  ⟨0, certify 1298054391195577640625 481794443202260355581 2147483648 339114799480770946511 0 (by decide +kernel)⟩

private def data94_13_s2 : {v : ℕ // Piece 1298054391195577640625 339114799480770946511 1461352057 258179758171740308842 v} :=
  ⟨1, certify 1298054391195577640625 339114799480770946511 1461352057 258179758171740308842 1 (by decide +kernel)⟩

private def data94_13 : Record := (1298054391195577640625, 426111986177128104926, 5756319353, 258179758171740308842, 1)

private def data94_13_cert : {o : Record // Valid o} :=
  ⟨data94_13, finish data94_13 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_13_s0.property data94_13_s1.property) data94_13_s2.property) (by decide +kernel)⟩

private def data94_14_s0 : {v : ℕ // Piece 1298054391195577640625 97377243927930833857 2147483648 621145900649297397817 v} :=
  ⟨1, certify 1298054391195577640625 97377243927930833857 2147483648 621145900649297397817 1 (by decide +kernel)⟩

private def data94_14_s1 : {v : ℕ // Piece 1298054391195577640625 621145900649297397817 2147483648 227181055377102859327 v} :=
  ⟨0, certify 1298054391195577640625 621145900649297397817 2147483648 227181055377102859327 0 (by decide +kernel)⟩

private def data94_14_s2 : {v : ℕ // Piece 1298054391195577640625 227181055377102859327 1461352057 596894537042901913769 v} :=
  ⟨0, certify 1298054391195577640625 227181055377102859327 1461352057 596894537042901913769 0 (by decide +kernel)⟩

private def data94_14 : Record := (1298054391195577640625, 97377243927930833857, 5756319353, 596894537042901913769, 1)

private def data94_14_cert : {o : Record // Valid o} :=
  ⟨data94_14, finish data94_14 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_14_s0.property data94_14_s1.property) data94_14_s2.property) (by decide +kernel)⟩

private def data94_15_s0 : {v : ℕ // Piece 1298054391195577640625 828001023828410868974 2147483648 889218045890149454069 v} :=
  ⟨1, certify 1298054391195577640625 828001023828410868974 2147483648 889218045890149454069 1 (by decide +kernel)⟩

private def data94_15_s1 : {v : ℕ // Piece 1298054391195577640625 889218045890149454069 2147483648 674728646772879818264 v} :=
  ⟨1, certify 1298054391195577640625 889218045890149454069 2147483648 674728646772879818264 1 (by decide +kernel)⟩

private def data94_15_s2 : {v : ℕ // Piece 1298054391195577640625 674728646772879818264 1461352057 560959590959795434333 v} :=
  ⟨1, certify 1298054391195577640625 674728646772879818264 1461352057 560959590959795434333 1 (by decide +kernel)⟩

private def data94_15 : Record := (1298054391195577640625, 828001023828410868974, 5756319353, 560959590959795434333, 1)

private def data94_15_cert : {o : Record // Valid o} :=
  ⟨data94_15, finish data94_15 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_15_s0.property data94_15_s1.property) data94_15_s2.property) (by decide +kernel)⟩

private def data94_16_s0 : {v : ℕ // Piece 1298054391195577640625 578815074159333793123 2147483648 113028630101942027938 v} :=
  ⟨1, certify 1298054391195577640625 578815074159333793123 2147483648 113028630101942027938 1 (by decide +kernel)⟩

private def data94_16_s1 : {v : ℕ // Piece 1298054391195577640625 113028630101942027938 2147483648 1054875361631600540953 v} :=
  ⟨1, certify 1298054391195577640625 113028630101942027938 2147483648 1054875361631600540953 1 (by decide +kernel)⟩

private def data94_16_s2 : {v : ℕ // Piece 1298054391195577640625 1054875361631600540953 1461352057 1168041488902927574141 v} :=
  ⟨0, certify 1298054391195577640625 1054875361631600540953 1461352057 1168041488902927574141 0 (by decide +kernel)⟩

private def data94_16 : Record := (1298054391195577640625, 578815074159333793123, 5756319353, 1168041488902927574141, 0)

private def data94_16_cert : {o : Record // Valid o} :=
  ⟨data94_16, finish data94_16 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_16_s0.property data94_16_s1.property) data94_16_s2.property) (by decide +kernel)⟩

private def data94_17_s0 : {v : ℕ // Piece 1298054391195577640625 1223213147367070650581 2147483648 684850471146606607136 v} :=
  ⟨0, certify 1298054391195577640625 1223213147367070650581 2147483648 684850471146606607136 0 (by decide +kernel)⟩

private def data94_17_s1 : {v : ℕ // Piece 1298054391195577640625 684850471146606607136 2147483648 102264198498415730966 v} :=
  ⟨0, certify 1298054391195577640625 684850471146606607136 2147483648 102264198498415730966 0 (by decide +kernel)⟩

private def data94_17_s2 : {v : ℕ // Piece 1298054391195577640625 102264198498415730966 1461352057 1068922747112148016102 v} :=
  ⟨1, certify 1298054391195577640625 102264198498415730966 1461352057 1068922747112148016102 1 (by decide +kernel)⟩

private def data94_17 : Record := (1298054391195577640625, 1223213147367070650581, 5756319353, 1068922747112148016102, 1)

private def data94_17_cert : {o : Record // Valid o} :=
  ⟨data94_17, finish data94_17 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_17_s0.property data94_17_s1.property) data94_17_s2.property) (by decide +kernel)⟩

private def data94_18_s0 : {v : ℕ // Piece 1298054391195577640625 678224763128075157567 2147483648 502525597179262942827 v} :=
  ⟨1, certify 1298054391195577640625 678224763128075157567 2147483648 502525597179262942827 1 (by decide +kernel)⟩

private def data94_18_s1 : {v : ℕ // Piece 1298054391195577640625 502525597179262942827 2147483648 326873179401278283387 v} :=
  ⟨1, certify 1298054391195577640625 502525597179262942827 2147483648 326873179401278283387 1 (by decide +kernel)⟩

private def data94_18_s2 : {v : ℕ // Piece 1298054391195577640625 326873179401278283387 1461352057 43023107353011909714 v} :=
  ⟨0, certify 1298054391195577640625 326873179401278283387 1461352057 43023107353011909714 0 (by decide +kernel)⟩

private def data94_18 : Record := (1298054391195577640625, 678224763128075157567, 5756319353, 43023107353011909714, 0)

private def data94_18_cert : {o : Record // Valid o} :=
  ⟨data94_18, finish data94_18 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_18_s0.property data94_18_s1.property) data94_18_s2.property) (by decide +kernel)⟩

private def data94_19_s0 : {v : ℕ // Piece 1298054391195577640625 694653195132597738069 2147483648 117584806871089262889 v} :=
  ⟨0, certify 1298054391195577640625 694653195132597738069 2147483648 117584806871089262889 0 (by decide +kernel)⟩

private def data94_19_s1 : {v : ℕ // Piece 1298054391195577640625 117584806871089262889 2147483648 974561316547722280434 v} :=
  ⟨0, certify 1298054391195577640625 117584806871089262889 2147483648 974561316547722280434 0 (by decide +kernel)⟩

private def data94_19_s2 : {v : ℕ // Piece 1298054391195577640625 974561316547722280434 1461352057 1201837318534376346573 v} :=
  ⟨1, certify 1298054391195577640625 974561316547722280434 1461352057 1201837318534376346573 1 (by decide +kernel)⟩

private def data94_19 : Record := (1298054391195577640625, 694653195132597738069, 5756319353, 1201837318534376346573, 1)

private def data94_19_cert : {o : Record // Valid o} :=
  ⟨data94_19, finish data94_19 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_19_s0.property data94_19_s1.property) data94_19_s2.property) (by decide +kernel)⟩

private def data94_20_s0 : {v : ℕ // Piece 1298054391195577640625 879072033381067385532 2147483648 1010185027231194065367 v} :=
  ⟨1, certify 1298054391195577640625 879072033381067385532 2147483648 1010185027231194065367 1 (by decide +kernel)⟩

private def data94_20_s1 : {v : ℕ // Piece 1298054391195577640625 1010185027231194065367 2147483648 890499363646394587752 v} :=
  ⟨0, certify 1298054391195577640625 1010185027231194065367 2147483648 890499363646394587752 0 (by decide +kernel)⟩

private def data94_20_s2 : {v : ℕ // Piece 1298054391195577640625 890499363646394587752 1461352057 1242933531824244319119 v} :=
  ⟨0, certify 1298054391195577640625 890499363646394587752 1461352057 1242933531824244319119 0 (by decide +kernel)⟩

private def data94_20 : Record := (1298054391195577640625, 879072033381067385532, 5756319353, 1242933531824244319119, 1)

private def data94_20_cert : {o : Record // Valid o} :=
  ⟨data94_20, finish data94_20 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_20_s0.property data94_20_s1.property) data94_20_s2.property) (by decide +kernel)⟩

private def data94_21_s0 : {v : ℕ // Piece 1298054391195577640625 145031727180722639850 2147483648 1044546771444152044725 v} :=
  ⟨0, certify 1298054391195577640625 145031727180722639850 2147483648 1044546771444152044725 0 (by decide +kernel)⟩

private def data94_21_s1 : {v : ℕ // Piece 1298054391195577640625 1044546771444152044725 2147483648 1293706140694862720850 v} :=
  ⟨0, certify 1298054391195577640625 1044546771444152044725 2147483648 1293706140694862720850 0 (by decide +kernel)⟩

private def data94_21_s2 : {v : ℕ // Piece 1298054391195577640625 1293706140694862720850 1461352057 404954368637493565575 v} :=
  ⟨1, certify 1298054391195577640625 1293706140694862720850 1461352057 404954368637493565575 1 (by decide +kernel)⟩

private def data94_21 : Record := (1298054391195577640625, 145031727180722639850, 5756319353, 404954368637493565575, 1)

private def data94_21_cert : {o : Record // Valid o} :=
  ⟨data94_21, finish data94_21 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_21_s0.property data94_21_s1.property) data94_21_s2.property) (by decide +kernel)⟩

private def data94_22_s0 : {v : ℕ // Piece 1298054391195577640625 1252659201418693098000 2147483648 1030191610177314006750 v} :=
  ⟨0, certify 1298054391195577640625 1252659201418693098000 2147483648 1030191610177314006750 0 (by decide +kernel)⟩

private def data94_22_s1 : {v : ℕ // Piece 1298054391195577640625 1030191610177314006750 2147483648 583349566903102615500 v} :=
  ⟨0, certify 1298054391195577640625 1030191610177314006750 2147483648 583349566903102615500 0 (by decide +kernel)⟩

private def data94_22_s2 : {v : ℕ // Piece 1298054391195577640625 583349566903102615500 1461352057 798867593900732747250 v} :=
  ⟨1, certify 1298054391195577640625 583349566903102615500 1461352057 798867593900732747250 1 (by decide +kernel)⟩

private def data94_22 : Record := (1298054391195577640625, 1252659201418693098000, 5756319353, 798867593900732747250, 1)

private def data94_22_cert : {o : Record // Valid o} :=
  ⟨data94_22, finish data94_22 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_22_s0.property data94_22_s1.property) data94_22_s2.property) (by decide +kernel)⟩

private def data94_23_s0 : {v : ℕ // Piece 1298054391195577640625 1249024357470754541250 2147483648 840575247007963044375 v} :=
  ⟨1, certify 1298054391195577640625 1249024357470754541250 2147483648 840575247007963044375 1 (by decide +kernel)⟩

private def data94_23_s1 : {v : ℕ // Piece 1298054391195577640625 840575247007963044375 2147483648 260777632914320563125 v} :=
  ⟨1, certify 1298054391195577640625 840575247007963044375 2147483648 260777632914320563125 1 (by decide +kernel)⟩

private def data94_23_s2 : {v : ℕ // Piece 1298054391195577640625 260777632914320563125 1461352057 418242410726189529375 v} :=
  ⟨1, certify 1298054391195577640625 260777632914320563125 1461352057 418242410726189529375 1 (by decide +kernel)⟩

private def data94_23 : Record := (1298054391195577640625, 1249024357470754541250, 5756319353, 418242410726189529375, 1)

private def data94_23_cert : {o : Record // Valid o} :=
  ⟨data94_23, finish data94_23 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_23_s0.property data94_23_s1.property) data94_23_s2.property) (by decide +kernel)⟩

private def data94_24_s0 : {v : ℕ // Piece 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 v} :=
  ⟨0, certify 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 0 (by decide +kernel)⟩

private def data94_24_s1 : {v : ℕ // Piece 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 v} :=
  ⟨1, certify 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 1 (by decide +kernel)⟩

private def data94_24_s2 : {v : ℕ // Piece 1298054391195577640625 1124571940820921092500 1461352057 645764822816085472500 v} :=
  ⟨1, certify 1298054391195577640625 1124571940820921092500 1461352057 645764822816085472500 1 (by decide +kernel)⟩

private def data94_24 : Record := (1298054391195577640625, 447785878072356573750, 5756319353, 645764822816085472500, 0)

private def data94_24_cert : {o : Record // Valid o} :=
  ⟨data94_24, finish data94_24 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_24_s0.property data94_24_s1.property) data94_24_s2.property) (by decide +kernel)⟩

private def data94_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data94_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 1 (by decide +kernel)⟩

private def data94_25_s2 : {v : ℕ // Piece 1298054391195577640625 528836974190790890625 1461352057 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 528836974190790890625 1461352057 192304354251196687500 0 (by decide +kernel)⟩

private def data94_25 : Record := (1298054391195577640625, 1249978302632778468750, 5756319353, 192304354251196687500, 0)

private def data94_25_cert : {o : Record // Valid o} :=
  ⟨data94_25, finish data94_25 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data94_25_s0.property data94_25_s1.property) data94_25_s2.property) (by decide +kernel)⟩


private def runs94 : List Record := [data94_0, data94_1, data94_2, data94_3, data94_4, data94_5, data94_6, data94_7, data94_8, data94_9, data94_10, data94_11, data94_12, data94_13, data94_14, data94_15, data94_16, data94_17, data94_18, data94_19, data94_20, data94_21, data94_22, data94_23, data94_24, data94_25]

private lemma cert94 : ∀ o ∈ runs94, Valid o :=
  valid_cons (o := data94_0) data94_0_cert.property (
    valid_cons (o := data94_1) data94_1_cert.property (
    valid_cons (o := data94_2) data94_2_cert.property (
    valid_cons (o := data94_3) data94_3_cert.property (
    valid_cons (o := data94_4) data94_4_cert.property (
    valid_cons (o := data94_5) data94_5_cert.property (
    valid_cons (o := data94_6) data94_6_cert.property (
    valid_cons (o := data94_7) data94_7_cert.property (
    valid_cons (o := data94_8) data94_8_cert.property (
    valid_cons (o := data94_9) data94_9_cert.property (
    valid_cons (o := data94_10) data94_10_cert.property (
    valid_cons (o := data94_11) data94_11_cert.property (
    valid_cons (o := data94_12) data94_12_cert.property (
    valid_cons (o := data94_13) data94_13_cert.property (
    valid_cons (o := data94_14) data94_14_cert.property (
    valid_cons (o := data94_15) data94_15_cert.property (
    valid_cons (o := data94_16) data94_16_cert.property (
    valid_cons (o := data94_17) data94_17_cert.property (
    valid_cons (o := data94_18) data94_18_cert.property (
    valid_cons (o := data94_19) data94_19_cert.property (
    valid_cons (o := data94_20) data94_20_cert.property (
    valid_cons (o := data94_21) data94_21_cert.property (
    valid_cons (o := data94_22) data94_22_cert.property (
    valid_cons (o := data94_23) data94_23_cert.property (
    valid_cons (o := data94_24) data94_24_cert.property (
    valid_cons (o := data94_25) data94_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row94 : Covered 94 :=
  col27 94 (by decide) runs94 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert94 (by decide +kernel)

private def data105_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data105_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 0 (by decide +kernel)⟩

private def data105_0_s2 : {v : ℕ // Piece 1298054391195577640625 74865356524638044836 2134948057 953161979113800393242 v} :=
  ⟨0, certify 1298054391195577640625 74865356524638044836 2134948057 953161979113800393242 0 (by decide +kernel)⟩

private def data105_0 : Record := (1298054391195577640625, 1, 6429915353, 953161979113800393242, 0)

private def data105_0_cert : {o : Record // Valid o} :=
  ⟨data105_0, finish data105_0 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_0_s0.property data105_0_s1.property) data105_0_s2.property) (by decide +kernel)⟩

private def data105_1_s0 : {v : ℕ // Piece 1298054391195577640625 400337778398663154731 2147483648 828846226113563651411 v} :=
  ⟨0, certify 1298054391195577640625 400337778398663154731 2147483648 828846226113563651411 0 (by decide +kernel)⟩

private def data105_1_s1 : {v : ℕ // Piece 1298054391195577640625 828846226113563651411 2147483648 195213756565882269116 v} :=
  ⟨0, certify 1298054391195577640625 828846226113563651411 2147483648 195213756565882269116 0 (by decide +kernel)⟩

private def data105_1_s2 : {v : ℕ // Piece 1298054391195577640625 195213756565882269116 2134948057 721677143444525993527 v} :=
  ⟨0, certify 1298054391195577640625 195213756565882269116 2134948057 721677143444525993527 0 (by decide +kernel)⟩

private def data105_1 : Record := (1298054391195577640625, 400337778398663154731, 6429915353, 721677143444525993527, 0)

private def data105_1_cert : {o : Record // Valid o} :=
  ⟨data105_1, finish data105_1 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_1_s0.property data105_1_s1.property) data105_1_s2.property) (by decide +kernel)⟩

private def data105_2_s0 : {v : ℕ // Piece 1298054391195577640625 136352448645954238942 2147483648 1128643640650065590452 v} :=
  ⟨1, certify 1298054391195577640625 136352448645954238942 2147483648 1128643640650065590452 1 (by decide +kernel)⟩

private def data105_2_s1 : {v : ℕ // Piece 1298054391195577640625 1128643640650065590452 2147483648 1167003506092628031637 v} :=
  ⟨0, certify 1298054391195577640625 1128643640650065590452 2147483648 1167003506092628031637 0 (by decide +kernel)⟩

private def data105_2_s2 : {v : ℕ // Piece 1298054391195577640625 1167003506092628031637 2134948057 703443782111231779964 v} :=
  ⟨1, certify 1298054391195577640625 1167003506092628031637 2134948057 703443782111231779964 1 (by decide +kernel)⟩

private def data105_2 : Record := (1298054391195577640625, 136352448645954238942, 6429915353, 703443782111231779964, 0)

private def data105_2_cert : {o : Record // Valid o} :=
  ⟨data105_2, finish data105_2 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_2_s0.property data105_2_s1.property) data105_2_s2.property) (by decide +kernel)⟩

private def data105_3_s0 : {v : ℕ // Piece 1298054391195577640625 486679420547661130694 2147483648 572723478402569309264 v} :=
  ⟨1, certify 1298054391195577640625 486679420547661130694 2147483648 572723478402569309264 1 (by decide +kernel)⟩

private def data105_3_s1 : {v : ℕ // Piece 1298054391195577640625 572723478402569309264 2147483648 694870080475481014934 v} :=
  ⟨1, certify 1298054391195577640625 572723478402569309264 2147483648 694870080475481014934 1 (by decide +kernel)⟩

private def data105_3_s2 : {v : ℕ // Piece 1298054391195577640625 694870080475481014934 2134948057 370982489405058104323 v} :=
  ⟨0, certify 1298054391195577640625 694870080475481014934 2134948057 370982489405058104323 0 (by decide +kernel)⟩

private def data105_3 : Record := (1298054391195577640625, 486679420547661130694, 6429915353, 370982489405058104323, 0)

private def data105_3_cert : {o : Record // Valid o} :=
  ⟨data105_3, finish data105_3 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_3_s0.property data105_3_s1.property) data105_3_s2.property) (by decide +kernel)⟩

private def data105_4_s0 : {v : ℕ // Piece 1298054391195577640625 225499684081331815528 2147483648 1256573975020635121243 v} :=
  ⟨0, certify 1298054391195577640625 225499684081331815528 2147483648 1256573975020635121243 0 (by decide +kernel)⟩

private def data105_4_s1 : {v : ℕ // Piece 1298054391195577640625 1256573975020635121243 2147483648 512419802486454763408 v} :=
  ⟨1, certify 1298054391195577640625 1256573975020635121243 2147483648 512419802486454763408 1 (by decide +kernel)⟩

private def data105_4_s2 : {v : ℕ // Piece 1298054391195577640625 512419802486454763408 2134948057 315446040511479627401 v} :=
  ⟨1, certify 1298054391195577640625 512419802486454763408 2134948057 315446040511479627401 1 (by decide +kernel)⟩

private def data105_4 : Record := (1298054391195577640625, 225499684081331815528, 6429915353, 315446040511479627401, 0)

private def data105_4_cert : {o : Record // Valid o} :=
  ⟨data105_4, finish data105_4 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_4_s0.property data105_4_s1.property) data105_4_s2.property) (by decide +kernel)⟩

private def data105_5_s0 : {v : ℕ // Piece 1298054391195577640625 3812975898645004301 2147483648 95257578218351548706 v} :=
  ⟨0, certify 1298054391195577640625 3812975898645004301 2147483648 95257578218351548706 0 (by decide +kernel)⟩

private def data105_5_s1 : {v : ℕ // Piece 1298054391195577640625 95257578218351548706 2147483648 230779744918315542761 v} :=
  ⟨0, certify 1298054391195577640625 95257578218351548706 2147483648 230779744918315542761 0 (by decide +kernel)⟩

private def data105_5_s2 : {v : ℕ // Piece 1298054391195577640625 230779744918315542761 2134948057 1189203082306795536967 v} :=
  ⟨0, certify 1298054391195577640625 230779744918315542761 2134948057 1189203082306795536967 0 (by decide +kernel)⟩

private def data105_5 : Record := (1298054391195577640625, 3812975898645004301, 6429915353, 1189203082306795536967, 0)

private def data105_5_cert : {o : Record // Valid o} :=
  ⟨data105_5, finish data105_5 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_5_s0.property data105_5_s1.property) data105_5_s2.property) (by decide +kernel)⟩

private def data105_6_s0 : {v : ℕ // Piece 1298054391195577640625 696526533536435888857 2147483648 1138281642551634993442 v} :=
  ⟨0, certify 1298054391195577640625 696526533536435888857 2147483648 1138281642551634993442 0 (by decide +kernel)⟩

private def data105_6_s1 : {v : ℕ // Piece 1298054391195577640625 1138281642551634993442 2147483648 1073672215373098245577 v} :=
  ⟨0, certify 1298054391195577640625 1138281642551634993442 2147483648 1073672215373098245577 0 (by decide +kernel)⟩

private def data105_6_s2 : {v : ℕ // Piece 1298054391195577640625 1073672215373098245577 2134948057 702437075583343888769 v} :=
  ⟨0, certify 1298054391195577640625 1073672215373098245577 2134948057 702437075583343888769 0 (by decide +kernel)⟩

private def data105_6 : Record := (1298054391195577640625, 696526533536435888857, 6429915353, 702437075583343888769, 0)

private def data105_6_cert : {o : Record // Valid o} :=
  ⟨data105_6, finish data105_6 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_6_s0.property data105_6_s1.property) data105_6_s2.property) (by decide +kernel)⟩

private def data105_7_s0 : {v : ℕ // Piece 1298054391195577640625 1004743386980058428099 2147483648 1103861458172361927569 v} :=
  ⟨0, certify 1298054391195577640625 1004743386980058428099 2147483648 1103861458172361927569 0 (by decide +kernel)⟩

private def data105_7_s1 : {v : ℕ // Piece 1298054391195577640625 1103861458172361927569 2147483648 605149224042849574889 v} :=
  ⟨0, certify 1298054391195577640625 1103861458172361927569 2147483648 605149224042849574889 0 (by decide +kernel)⟩

private def data105_7_s2 : {v : ℕ // Piece 1298054391195577640625 605149224042849574889 2134948057 677545309254623678833 v} :=
  ⟨1, certify 1298054391195577640625 605149224042849574889 2134948057 677545309254623678833 1 (by decide +kernel)⟩

private def data105_7 : Record := (1298054391195577640625, 1004743386980058428099, 6429915353, 677545309254623678833, 1)

private def data105_7_cert : {o : Record // Valid o} :=
  ⟨data105_7, finish data105_7 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_7_s0.property data105_7_s1.property) data105_7_s2.property) (by decide +kernel)⟩

private def data105_8_s0 : {v : ℕ // Piece 1298054391195577640625 618367826225116922503 2147483648 195605004107658084343 v} :=
  ⟨1, certify 1298054391195577640625 618367826225116922503 2147483648 195605004107658084343 1 (by decide +kernel)⟩

private def data105_8_s1 : {v : ℕ // Piece 1298054391195577640625 195605004107658084343 2147483648 293249953166577594508 v} :=
  ⟨0, certify 1298054391195577640625 195605004107658084343 2147483648 293249953166577594508 0 (by decide +kernel)⟩

private def data105_8_s2 : {v : ℕ // Piece 1298054391195577640625 293249953166577594508 2134948057 193820483238358424726 v} :=
  ⟨1, certify 1298054391195577640625 293249953166577594508 2134948057 193820483238358424726 1 (by decide +kernel)⟩

private def data105_8 : Record := (1298054391195577640625, 618367826225116922503, 6429915353, 193820483238358424726, 0)

private def data105_8_cert : {o : Record // Valid o} :=
  ⟨data105_8, finish data105_8 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_8_s0.property data105_8_s1.property) data105_8_s2.property) (by decide +kernel)⟩

private def data105_9_s0 : {v : ℕ // Piece 1298054391195577640625 275936882057096678111 2147483648 644073488595738906191 v} :=
  ⟨0, certify 1298054391195577640625 275936882057096678111 2147483648 644073488595738906191 0 (by decide +kernel)⟩

private def data105_9_s1 : {v : ℕ // Piece 1298054391195577640625 644073488595738906191 2147483648 1071603140498411144171 v} :=
  ⟨0, certify 1298054391195577640625 644073488595738906191 2147483648 1071603140498411144171 0 (by decide +kernel)⟩

private def data105_9_s2 : {v : ℕ // Piece 1298054391195577640625 1071603140498411144171 2134948057 698330062447574335237 v} :=
  ⟨0, certify 1298054391195577640625 1071603140498411144171 2134948057 698330062447574335237 0 (by decide +kernel)⟩

private def data105_9 : Record := (1298054391195577640625, 275936882057096678111, 6429915353, 698330062447574335237, 0)

private def data105_9_cert : {o : Record // Valid o} :=
  ⟨data105_9, finish data105_9 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_9_s0.property data105_9_s1.property) data105_9_s2.property) (by decide +kernel)⟩

private def data105_10_s0 : {v : ℕ // Piece 1298054391195577640625 594507154807565585902 2147483648 1078615848093680793712 v} :=
  ⟨1, certify 1298054391195577640625 594507154807565585902 2147483648 1078615848093680793712 1 (by decide +kernel)⟩

private def data105_10_s1 : {v : ℕ // Piece 1298054391195577640625 1078615848093680793712 2147483648 1243094126917697939572 v} :=
  ⟨1, certify 1298054391195577640625 1078615848093680793712 2147483648 1243094126917697939572 1 (by decide +kernel)⟩

private def data105_10_s2 : {v : ℕ // Piece 1298054391195577640625 1243094126917697939572 2134948057 931275196435936477409 v} :=
  ⟨1, certify 1298054391195577640625 1243094126917697939572 2134948057 931275196435936477409 1 (by decide +kernel)⟩

private def data105_10 : Record := (1298054391195577640625, 594507154807565585902, 6429915353, 931275196435936477409, 1)

private def data105_10_cert : {o : Record // Valid o} :=
  ⟨data105_10, finish data105_10 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_10_s0.property data105_10_s1.property) data105_10_s2.property) (by decide +kernel)⟩

private def data105_11_s0 : {v : ℕ // Piece 1298054391195577640625 922555790579764737914 2147483648 1120435029764488796834 v} :=
  ⟨0, certify 1298054391195577640625 922555790579764737914 2147483648 1120435029764488796834 0 (by decide +kernel)⟩

private def data105_11_s1 : {v : ℕ // Piece 1298054391195577640625 1120435029764488796834 2147483648 607751240701409674604 v} :=
  ⟨0, certify 1298054391195577640625 1120435029764488796834 2147483648 607751240701409674604 0 (by decide +kernel)⟩

private def data105_11_s2 : {v : ℕ // Piece 1298054391195577640625 607751240701409674604 2134948057 1009280750491591183438 v} :=
  ⟨1, certify 1298054391195577640625 607751240701409674604 2134948057 1009280750491591183438 1 (by decide +kernel)⟩

private def data105_11 : Record := (1298054391195577640625, 922555790579764737914, 6429915353, 1009280750491591183438, 1)

private def data105_11_cert : {o : Record // Valid o} :=
  ⟨data105_11, finish data105_11 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_11_s0.property data105_11_s1.property) data105_11_s2.property) (by decide +kernel)⟩

private def data105_12_s0 : {v : ℕ // Piece 1298054391195577640625 671285433582676448938 2147483648 616814772551832248203 v} :=
  ⟨1, certify 1298054391195577640625 671285433582676448938 2147483648 616814772551832248203 1 (by decide +kernel)⟩

private def data105_12_s1 : {v : ℕ // Piece 1298054391195577640625 616814772551832248203 2147483648 274477424660539365418 v} :=
  ⟨0, certify 1298054391195577640625 616814772551832248203 2147483648 274477424660539365418 0 (by decide +kernel)⟩

private def data105_12_s2 : {v : ℕ // Piece 1298054391195577640625 274477424660539365418 2134948057 442456317047654042621 v} :=
  ⟨1, certify 1298054391195577640625 274477424660539365418 2134948057 442456317047654042621 1 (by decide +kernel)⟩

private def data105_12 : Record := (1298054391195577640625, 671285433582676448938, 6429915353, 442456317047654042621, 0)

private def data105_12_cert : {o : Record // Valid o} :=
  ⟨data105_12, finish data105_12 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_12_s0.property data105_12_s1.property) data105_12_s2.property) (by decide +kernel)⟩

private def data105_13_s0 : {v : ℕ // Piece 1298054391195577640625 870720122813597535551 2147483648 1130364945309184001831 v} :=
  ⟨0, certify 1298054391195577640625 870720122813597535551 2147483648 1130364945309184001831 0 (by decide +kernel)⟩

private def data105_13_s1 : {v : ℕ // Piece 1298054391195577640625 1130364945309184001831 2147483648 558733885758880589636 v} :=
  ⟨0, certify 1298054391195577640625 1130364945309184001831 2147483648 558733885758880589636 0 (by decide +kernel)⟩

private def data105_13_s2 : {v : ℕ // Piece 1298054391195577640625 558733885758880589636 2134948057 463351363476619021342 v} :=
  ⟨0, certify 1298054391195577640625 558733885758880589636 2134948057 463351363476619021342 0 (by decide +kernel)⟩

private def data105_13 : Record := (1298054391195577640625, 870720122813597535551, 6429915353, 463351363476619021342, 0)

private def data105_13_cert : {o : Record // Valid o} :=
  ⟨data105_13, finish data105_13 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_13_s0.property data105_13_s1.property) data105_13_s2.property) (by decide +kernel)⟩

private def data105_14_s0 : {v : ℕ // Piece 1298054391195577640625 494853203484006233857 2147483648 1030596856623945485317 v} :=
  ⟨1, certify 1298054391195577640625 494853203484006233857 2147483648 1030596856623945485317 1 (by decide +kernel)⟩

private def data105_14_s1 : {v : ℕ // Piece 1298054391195577640625 1030596856623945485317 2147483648 817665780738408634327 v} :=
  ⟨0, certify 1298054391195577640625 1030596856623945485317 2147483648 817665780738408634327 0 (by decide +kernel)⟩

private def data105_14_s2 : {v : ℕ // Piece 1298054391195577640625 817665780738408634327 2134948057 205213536538010316269 v} :=
  ⟨0, certify 1298054391195577640625 817665780738408634327 2134948057 205213536538010316269 0 (by decide +kernel)⟩

private def data105_14 : Record := (1298054391195577640625, 494853203484006233857, 6429915353, 205213536538010316269, 1)

private def data105_14_cert : {o : Record // Valid o} :=
  ⟨data105_14, finish data105_14 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_14_s0.property data105_14_s1.property) data105_14_s2.property) (by decide +kernel)⟩

private def data105_15_s0 : {v : ℕ // Piece 1298054391195577640625 32480879396006227724 2147483648 453687426146660809694 v} :=
  ⟨1, certify 1298054391195577640625 32480879396006227724 2147483648 453687426146660809694 1 (by decide +kernel)⟩

private def data105_15_s1 : {v : ℕ // Piece 1298054391195577640625 453687426146660809694 2147483648 1100024166636258983264 v} :=
  ⟨1, certify 1298054391195577640625 453687426146660809694 2147483648 1100024166636258983264 1 (by decide +kernel)⟩

private def data105_15_s2 : {v : ℕ // Piece 1298054391195577640625 1100024166636258983264 2134948057 1149054013114413563083 v} :=
  ⟨1, certify 1298054391195577640625 1100024166636258983264 2134948057 1149054013114413563083 1 (by decide +kernel)⟩

private def data105_15 : Record := (1298054391195577640625, 32480879396006227724, 6429915353, 1149054013114413563083, 1)

private def data105_15_cert : {o : Record // Valid o} :=
  ⟨data105_15, finish data105_15 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_15_s0.property data105_15_s1.property) data105_15_s2.property) (by decide +kernel)⟩

private def data105_16_s0 : {v : ℕ // Piece 1298054391195577640625 368846426171485668748 2147483648 110121758422296344188 v} :=
  ⟨1, certify 1298054391195577640625 368846426171485668748 2147483648 110121758422296344188 1 (by decide +kernel)⟩

private def data105_16_s1 : {v : ℕ // Piece 1298054391195577640625 110121758422296344188 2147483648 1128009717209891422828 v} :=
  ⟨1, certify 1298054391195577640625 110121758422296344188 2147483648 1128009717209891422828 1 (by decide +kernel)⟩

private def data105_16_s2 : {v : ℕ // Piece 1298054391195577640625 1128009717209891422828 2134948057 1072243865592859519766 v} :=
  ⟨0, certify 1298054391195577640625 1128009717209891422828 2134948057 1072243865592859519766 0 (by decide +kernel)⟩

private def data105_16 : Record := (1298054391195577640625, 368846426171485668748, 6429915353, 1072243865592859519766, 0)

private def data105_16_cert : {o : Record // Valid o} :=
  ⟨data105_16, finish data105_16 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_16_s0.property data105_16_s1.property) data105_16_s2.property) (by decide +kernel)⟩

private def data105_17_s0 : {v : ℕ // Piece 1298054391195577640625 560117679015972368081 2147483648 352546668569727974636 v} :=
  ⟨0, certify 1298054391195577640625 560117679015972368081 2147483648 352546668569727974636 0 (by decide +kernel)⟩

private def data105_17_s1 : {v : ℕ // Piece 1298054391195577640625 352546668569727974636 2147483648 800232734851208435966 v} :=
  ⟨1, certify 1298054391195577640625 352546668569727974636 2147483648 800232734851208435966 1 (by decide +kernel)⟩

private def data105_17_s2 : {v : ℕ // Piece 1298054391195577640625 800232734851208435966 2134948057 243366494015746939852 v} :=
  ⟨0, certify 1298054391195577640625 800232734851208435966 2134948057 243366494015746939852 0 (by decide +kernel)⟩

private def data105_17 : Record := (1298054391195577640625, 560117679015972368081, 6429915353, 243366494015746939852, 1)

private def data105_17_cert : {o : Record // Valid o} :=
  ⟨data105_17, finish data105_17 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_17_s0.property data105_17_s1.property) data105_17_s2.property) (by decide +kernel)⟩

private def data105_18_s0 : {v : ℕ // Piece 1298054391195577640625 631501144749020665692 2147483648 223768812901511788452 v} :=
  ⟨0, certify 1298054391195577640625 631501144749020665692 2147483648 223768812901511788452 0 (by decide +kernel)⟩

private def data105_18_s1 : {v : ℕ // Piece 1298054391195577640625 223768812901511788452 2147483648 358127920053752997762 v} :=
  ⟨1, certify 1298054391195577640625 223768812901511788452 2147483648 358127920053752997762 1 (by decide +kernel)⟩

private def data105_18_s2 : {v : ℕ // Piece 1298054391195577640625 358127920053752997762 2134948057 514063113535338740964 v} :=
  ⟨1, certify 1298054391195577640625 358127920053752997762 2134948057 514063113535338740964 1 (by decide +kernel)⟩

private def data105_18 : Record := (1298054391195577640625, 631501144749020665692, 6429915353, 514063113535338740964, 0)

private def data105_18_cert : {o : Record // Valid o} :=
  ⟨data105_18, finish data105_18 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_18_s0.property data105_18_s1.property) data105_18_s2.property) (by decide +kernel)⟩

private def data105_19_s0 : {v : ℕ // Piece 1298054391195577640625 1165693201314924569319 2147483648 1282822399553615125389 v} :=
  ⟨1, certify 1298054391195577640625 1165693201314924569319 2147483648 1282822399553615125389 1 (by decide +kernel)⟩

private def data105_19_s1 : {v : ℕ // Piece 1298054391195577640625 1282822399553615125389 2147483648 722875068291485736684 v} :=
  ⟨1, certify 1298054391195577640625 1282822399553615125389 2147483648 722875068291485736684 1 (by decide +kernel)⟩

private def data105_19_s2 : {v : ℕ // Piece 1298054391195577640625 722875068291485736684 2134948057 1128803928612163626573 v} :=
  ⟨1, certify 1298054391195577640625 722875068291485736684 2134948057 1128803928612163626573 1 (by decide +kernel)⟩

private def data105_19 : Record := (1298054391195577640625, 1165693201314924569319, 6429915353, 1128803928612163626573, 1)

private def data105_19_cert : {o : Record // Valid o} :=
  ⟨data105_19, finish data105_19 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_19_s0.property data105_19_s1.property) data105_19_s2.property) (by decide +kernel)⟩

private def data105_20_s0 : {v : ℕ // Piece 1298054391195577640625 286816886980623609282 2147483648 1265231318600171298492 v} :=
  ⟨1, certify 1298054391195577640625 286816886980623609282 2147483648 1265231318600171298492 1 (by decide +kernel)⟩

private def data105_20_s1 : {v : ℕ // Piece 1298054391195577640625 1265231318600171298492 2147483648 1279630394325684236502 v} :=
  ⟨1, certify 1298054391195577640625 1265231318600171298492 2147483648 1279630394325684236502 1 (by decide +kernel)⟩

private def data105_20_s2 : {v : ℕ // Piece 1298054391195577640625 1279630394325684236502 2134948057 558245501303500069119 v} :=
  ⟨1, certify 1298054391195577640625 1279630394325684236502 2134948057 558245501303500069119 1 (by decide +kernel)⟩

private def data105_20 : Record := (1298054391195577640625, 286816886980623609282, 6429915353, 558245501303500069119, 1)

private def data105_20_cert : {o : Record // Valid o} :=
  ⟨data105_20, finish data105_20 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_20_s0.property data105_20_s1.property) data105_20_s2.property) (by decide +kernel)⟩

private def data105_21_s0 : {v : ℕ // Piece 1298054391195577640625 758398087855556030475 2147483648 1001753769536605529100 v} :=
  ⟨1, certify 1298054391195577640625 758398087855556030475 2147483648 1001753769536605529100 1 (by decide +kernel)⟩

private def data105_21_s1 : {v : ℕ // Piece 1298054391195577640625 1001753769536605529100 2147483648 723132781927575845850 v} :=
  ⟨1, certify 1298054391195577640625 1001753769536605529100 2147483648 723132781927575845850 1 (by decide +kernel)⟩

private def data105_21_s2 : {v : ℕ // Piece 1298054391195577640625 723132781927575845850 2134948057 76874687346303612450 v} :=
  ⟨0, certify 1298054391195577640625 723132781927575845850 2134948057 76874687346303612450 0 (by decide +kernel)⟩

private def data105_21 : Record := (1298054391195577640625, 758398087855556030475, 6429915353, 76874687346303612450, 0)

private def data105_21_cert : {o : Record // Valid o} :=
  ⟨data105_21, finish data105_21 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_21_s0.property data105_21_s1.property) data105_21_s2.property) (by decide +kernel)⟩

private def data105_22_s0 : {v : ℕ // Piece 1298054391195577640625 924579520127503144875 2147483648 117274236149655006750 v} :=
  ⟨0, certify 1298054391195577640625 924579520127503144875 2147483648 117274236149655006750 0 (by decide +kernel)⟩

private def data105_22_s1 : {v : ℕ // Piece 1298054391195577640625 117274236149655006750 2147483648 526292231026373928000 v} :=
  ⟨1, certify 1298054391195577640625 117274236149655006750 2147483648 526292231026373928000 1 (by decide +kernel)⟩

private def data105_22_s2 : {v : ℕ // Piece 1298054391195577640625 526292231026373928000 2134948057 64891626531122250 v} :=
  ⟨0, certify 1298054391195577640625 526292231026373928000 2134948057 64891626531122250 0 (by decide +kernel)⟩

private def data105_22 : Record := (1298054391195577640625, 924579520127503144875, 6429915353, 64891626531122250, 1)

private def data105_22_cert : {o : Record // Valid o} :=
  ⟨data105_22, finish data105_22 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_22_s0.property data105_22_s1.property) data105_22_s2.property) (by decide +kernel)⟩

private def data105_23_s0 : {v : ℕ // Piece 1298054391195577640625 450221655196552916250 2147483648 141622882518036622500 v} :=
  ⟨1, certify 1298054391195577640625 450221655196552916250 2147483648 141622882518036622500 1 (by decide +kernel)⟩

private def data105_23_s1 : {v : ℕ // Piece 1298054391195577640625 141622882518036622500 2147483648 460478308482870969375 v} :=
  ⟨0, certify 1298054391195577640625 141622882518036622500 2147483648 460478308482870969375 0 (by decide +kernel)⟩

private def data105_23_s2 : {v : ℕ // Piece 1298054391195577640625 460478308482870969375 2134948057 418242410726189529375 v} :=
  ⟨0, certify 1298054391195577640625 460478308482870969375 2134948057 418242410726189529375 0 (by decide +kernel)⟩

private def data105_23 : Record := (1298054391195577640625, 450221655196552916250, 6429915353, 418242410726189529375, 1)

private def data105_23_cert : {o : Record // Valid o} :=
  ⟨data105_23, finish data105_23 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_23_s0.property data105_23_s1.property) data105_23_s2.property) (by decide +kernel)⟩

private def data105_24_s0 : {v : ℕ // Piece 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 v} :=
  ⟨0, certify 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 0 (by decide +kernel)⟩

private def data105_24_s1 : {v : ℕ // Piece 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 v} :=
  ⟨1, certify 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 1 (by decide +kernel)⟩

private def data105_24_s2 : {v : ℕ // Piece 1298054391195577640625 1124571940820921092500 2134948057 645764822816085472500 v} :=
  ⟨1, certify 1298054391195577640625 1124571940820921092500 2134948057 645764822816085472500 1 (by decide +kernel)⟩

private def data105_24 : Record := (1298054391195577640625, 447785878072356573750, 6429915353, 645764822816085472500, 0)

private def data105_24_cert : {o : Record // Valid o} :=
  ⟨data105_24, finish data105_24 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_24_s0.property data105_24_s1.property) data105_24_s2.property) (by decide +kernel)⟩

private def data105_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data105_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 1 (by decide +kernel)⟩

private def data105_25_s2 : {v : ℕ // Piece 1298054391195577640625 528836974190790890625 2134948057 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 528836974190790890625 2134948057 192304354251196687500 0 (by decide +kernel)⟩

private def data105_25 : Record := (1298054391195577640625, 1249978302632778468750, 6429915353, 192304354251196687500, 0)

private def data105_25_cert : {o : Record // Valid o} :=
  ⟨data105_25, finish data105_25 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data105_25_s0.property data105_25_s1.property) data105_25_s2.property) (by decide +kernel)⟩


private def runs105 : List Record := [data105_0, data105_1, data105_2, data105_3, data105_4, data105_5, data105_6, data105_7, data105_8, data105_9, data105_10, data105_11, data105_12, data105_13, data105_14, data105_15, data105_16, data105_17, data105_18, data105_19, data105_20, data105_21, data105_22, data105_23, data105_24, data105_25]

private lemma cert105 : ∀ o ∈ runs105, Valid o :=
  valid_cons (o := data105_0) data105_0_cert.property (
    valid_cons (o := data105_1) data105_1_cert.property (
    valid_cons (o := data105_2) data105_2_cert.property (
    valid_cons (o := data105_3) data105_3_cert.property (
    valid_cons (o := data105_4) data105_4_cert.property (
    valid_cons (o := data105_5) data105_5_cert.property (
    valid_cons (o := data105_6) data105_6_cert.property (
    valid_cons (o := data105_7) data105_7_cert.property (
    valid_cons (o := data105_8) data105_8_cert.property (
    valid_cons (o := data105_9) data105_9_cert.property (
    valid_cons (o := data105_10) data105_10_cert.property (
    valid_cons (o := data105_11) data105_11_cert.property (
    valid_cons (o := data105_12) data105_12_cert.property (
    valid_cons (o := data105_13) data105_13_cert.property (
    valid_cons (o := data105_14) data105_14_cert.property (
    valid_cons (o := data105_15) data105_15_cert.property (
    valid_cons (o := data105_16) data105_16_cert.property (
    valid_cons (o := data105_17) data105_17_cert.property (
    valid_cons (o := data105_18) data105_18_cert.property (
    valid_cons (o := data105_19) data105_19_cert.property (
    valid_cons (o := data105_20) data105_20_cert.property (
    valid_cons (o := data105_21) data105_21_cert.property (
    valid_cons (o := data105_22) data105_22_cert.property (
    valid_cons (o := data105_23) data105_23_cert.property (
    valid_cons (o := data105_24) data105_24_cert.property (
    valid_cons (o := data105_25) data105_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row105 : Covered 105 :=
  col27 105 (by decide) runs105 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert105 (by decide +kernel)

private def data113_0_s0 : {v : ℕ // Piece 263505041412702261046875 1 2147483648 152458676621849829006031 v} :=
  ⟨1, certify 263505041412702261046875 1 2147483648 152458676621849829006031 1 (by decide +kernel)⟩

private def data113_0_s1 : {v : ℕ // Piece 263505041412702261046875 152458676621849829006031 2147483648 15651518050871569732336 v} :=
  ⟨1, certify 263505041412702261046875 152458676621849829006031 2147483648 15651518050871569732336 1 (by decide +kernel)⟩

private def data113_0_s2 : {v : ℕ // Piece 263505041412702261046875 15651518050871569732336 2147483648 234777846016154965109041 v} :=
  ⟨1, certify 263505041412702261046875 15651518050871569732336 2147483648 234777846016154965109041 1 (by decide +kernel)⟩

private def data113_0_s3 : {v : ℕ // Piece 263505041412702261046875 234777846016154965109041 477352409 199409773063091472443867 v} :=
  ⟨0, certify 263505041412702261046875 234777846016154965109041 477352409 199409773063091472443867 0 (by decide +kernel)⟩

private def data113_0 : Record := (263505041412702261046875, 1, 6919803353, 199409773063091472443867, 1)

private def data113_0_cert : {o : Record // Valid o} :=
  ⟨data113_0, finish data113_0 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_0_s0.property data113_0_s1.property) data113_0_s2.property) data113_0_s3.property) (by decide +kernel)⟩

private def data113_1_s0 : {v : ℕ // Piece 263505041412702261046875 204136235453954987983426 2147483648 81347235718717421932831 v} :=
  ⟨1, certify 263505041412702261046875 204136235453954987983426 2147483648 81347235718717421932831 1 (by decide +kernel)⟩

private def data113_1_s1 : {v : ℕ // Piece 263505041412702261046875 81347235718717421932831 2147483648 202707426587855807481886 v} :=
  ⟨1, certify 263505041412702261046875 81347235718717421932831 2147483648 202707426587855807481886 1 (by decide +kernel)⟩

private def data113_1_s2 : {v : ℕ // Piece 263505041412702261046875 202707426587855807481886 2147483648 173274670782030185332591 v} :=
  ⟨0, certify 263505041412702261046875 202707426587855807481886 2147483648 173274670782030185332591 0 (by decide +kernel)⟩

private def data113_1_s3 : {v : ℕ // Piece 263505041412702261046875 173274670782030185332591 477352409 76841859572520139270217 v} :=
  ⟨1, certify 263505041412702261046875 173274670782030185332591 477352409 76841859572520139270217 1 (by decide +kernel)⟩

private def data113_1 : Record := (263505041412702261046875, 204136235453954987983426, 6919803353, 76841859572520139270217, 1)

private def data113_1_cert : {o : Record // Valid o} :=
  ⟨data113_1, finish data113_1 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_1_s0.property data113_1_s1.property) data113_1_s2.property) data113_1_s3.property) (by decide +kernel)⟩

private def data113_2_s0 : {v : ℕ // Piece 263505041412702261046875 21632291405728099187618 2147483648 210314988664117198992908 v} :=
  ⟨1, certify 263505041412702261046875 21632291405728099187618 2147483648 210314988664117198992908 1 (by decide +kernel)⟩

private def data113_2_s1 : {v : ℕ // Piece 263505041412702261046875 210314988664117198992908 2147483648 240630463471874869321898 v} :=
  ⟨0, certify 263505041412702261046875 210314988664117198992908 2147483648 240630463471874869321898 0 (by decide +kernel)⟩

private def data113_2_s2 : {v : ℕ // Piece 263505041412702261046875 240630463471874869321898 2147483648 190232308479976597976213 v} :=
  ⟨0, certify 263505041412702261046875 240630463471874869321898 2147483648 190232308479976597976213 0 (by decide +kernel)⟩

private def data113_2_s3 : {v : ℕ // Piece 263505041412702261046875 190232308479976597976213 477352409 112061792489444536220056 v} :=
  ⟨0, certify 263505041412702261046875 190232308479976597976213 477352409 112061792489444536220056 0 (by decide +kernel)⟩

private def data113_2 : Record := (263505041412702261046875, 21632291405728099187618, 6919803353, 112061792489444536220056, 1)

private def data113_2_cert : {o : Record // Valid o} :=
  ⟨data113_2, finish data113_2 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_2_s0.property data113_2_s1.property) data113_2_s2.property) data113_2_s3.property) (by decide +kernel)⟩

private def data113_3_s0 : {v : ℕ // Piece 263505041412702261046875 77260574734500395308645 2147483648 176522768347069718641120 v} :=
  ⟨0, certify 263505041412702261046875 77260574734500395308645 2147483648 176522768347069718641120 0 (by decide +kernel)⟩

private def data113_3_s1 : {v : ℕ // Piece 263505041412702261046875 176522768347069718641120 2147483648 251241359683750505860345 v} :=
  ⟨1, certify 263505041412702261046875 176522768347069718641120 2147483648 251241359683750505860345 1 (by decide +kernel)⟩

private def data113_3_s2 : {v : ℕ // Piece 263505041412702261046875 251241359683750505860345 2147483648 68995027258914678178195 v} :=
  ⟨1, certify 263505041412702261046875 251241359683750505860345 2147483648 68995027258914678178195 1 (by decide +kernel)⟩

private def data113_3_s3 : {v : ℕ // Piece 263505041412702261046875 68995027258914678178195 477352409 186441137931871184252090 v} :=
  ⟨0, certify 263505041412702261046875 68995027258914678178195 477352409 186441137931871184252090 0 (by decide +kernel)⟩

private def data113_3 : Record := (263505041412702261046875, 77260574734500395308645, 6919803353, 186441137931871184252090, 0)

private def data113_3_cert : {o : Record // Valid o} :=
  ⟨data113_3, finish data113_3 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_3_s0.property data113_3_s1.property) data113_3_s2.property) data113_3_s3.property) (by decide +kernel)⟩

private def data113_4_s0 : {v : ℕ // Piece 263505041412702261046875 221099138346694003228760 2147483648 38811863848815792464060 v} :=
  ⟨0, certify 263505041412702261046875 221099138346694003228760 2147483648 38811863848815792464060 0 (by decide +kernel)⟩

private def data113_4_s1 : {v : ℕ // Piece 263505041412702261046875 38811863848815792464060 2147483648 110734796144038822714610 v} :=
  ⟨0, certify 263505041412702261046875 38811863848815792464060 2147483648 110734796144038822714610 0 (by decide +kernel)⟩

private def data113_4_s2 : {v : ℕ // Piece 263505041412702261046875 110734796144038822714610 2147483648 227765755870234229812910 v} :=
  ⟨0, certify 263505041412702261046875 110734796144038822714610 2147483648 227765755870234229812910 0 (by decide +kernel)⟩

private def data113_4_s3 : {v : ℕ // Piece 263505041412702261046875 227765755870234229812910 477352409 249880647303777811233670 v} :=
  ⟨0, certify 263505041412702261046875 227765755870234229812910 477352409 249880647303777811233670 0 (by decide +kernel)⟩

private def data113_4 : Record := (263505041412702261046875, 221099138346694003228760, 6919803353, 249880647303777811233670, 0)

private def data113_4_cert : {o : Record // Valid o} :=
  ⟨data113_4, finish data113_4 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_4_s0.property data113_4_s1.property) data113_4_s2.property) data113_4_s3.property) (by decide +kernel)⟩

private def data113_5_s0 : {v : ℕ // Piece 263505041412702261046875 73161228487986130830550 2147483648 160287765281893510968925 v} :=
  ⟨1, certify 263505041412702261046875 73161228487986130830550 2147483648 160287765281893510968925 1 (by decide +kernel)⟩

private def data113_5_s1 : {v : ℕ // Piece 263505041412702261046875 160287765281893510968925 2147483648 45416209698634876524175 v} :=
  ⟨0, certify 263505041412702261046875 160287765281893510968925 2147483648 45416209698634876524175 0 (by decide +kernel)⟩

private def data113_5_s2 : {v : ℕ // Piece 263505041412702261046875 45416209698634876524175 2147483648 259875949898338066893175 v} :=
  ⟨0, certify 263505041412702261046875 45416209698634876524175 2147483648 259875949898338066893175 0 (by decide +kernel)⟩

private def data113_5_s3 : {v : ℕ // Piece 263505041412702261046875 259875949898338066893175 477352409 175279511803851906455600 v} :=
  ⟨1, certify 263505041412702261046875 259875949898338066893175 477352409 175279511803851906455600 1 (by decide +kernel)⟩

private def data113_5 : Record := (263505041412702261046875, 73161228487986130830550, 6919803353, 175279511803851906455600, 0)

private def data113_5_cert : {o : Record // Valid o} :=
  ⟨data113_5, finish data113_5 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_5_s0.property data113_5_s1.property) data113_5_s2.property) data113_5_s3.property) (by decide +kernel)⟩

private def data113_6_s0 : {v : ℕ // Piece 263505041412702261046875 144656511463684418680220 2147483648 216147441447155581438070 v} :=
  ⟨0, certify 263505041412702261046875 144656511463684418680220 2147483648 216147441447155581438070 0 (by decide +kernel)⟩

private def data113_6_s1 : {v : ℕ // Piece 263505041412702261046875 216147441447155581438070 2147483648 155942560297499026500170 v} :=
  ⟨1, certify 263505041412702261046875 216147441447155581438070 2147483648 155942560297499026500170 1 (by decide +kernel)⟩

private def data113_6_s2 : {v : ℕ // Piece 263505041412702261046875 155942560297499026500170 2147483648 194192848391842671744020 v} :=
  ⟨0, certify 263505041412702261046875 155942560297499026500170 2147483648 194192848391842671744020 0 (by decide +kernel)⟩

private def data113_6_s3 : {v : ℕ // Piece 263505041412702261046875 194192848391842671744020 477352409 205273466838060511460740 v} :=
  ⟨1, certify 263505041412702261046875 194192848391842671744020 477352409 205273466838060511460740 1 (by decide +kernel)⟩

private def data113_6 : Record := (263505041412702261046875, 144656511463684418680220, 6919803353, 205273466838060511460740, 0)

private def data113_6_cert : {o : Record // Valid o} :=
  ⟨data113_6, finish data113_6 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_6_s0.property data113_6_s1.property) data113_6_s2.property) data113_6_s3.property) (by decide +kernel)⟩

private def data113_7_s0 : {v : ℕ // Piece 263505041412702261046875 227525473295557533366895 2147483648 126047186195367432149995 v} :=
  ⟨1, certify 263505041412702261046875 227525473295557533366895 2147483648 126047186195367432149995 1 (by decide +kernel)⟩

private def data113_7_s1 : {v : ℕ // Piece 263505041412702261046875 126047186195367432149995 2147483648 182853296143784528276095 v} :=
  ⟨0, certify 263505041412702261046875 126047186195367432149995 2147483648 182853296143784528276095 0 (by decide +kernel)⟩

private def data113_7_s2 : {v : ℕ // Piece 263505041412702261046875 182853296143784528276095 2147483648 61282253371334535394570 v} :=
  ⟨1, certify 263505041412702261046875 182853296143784528276095 2147483648 61282253371334535394570 1 (by decide +kernel)⟩

private def data113_7_s3 : {v : ℕ // Piece 263505041412702261046875 61282253371334535394570 477352409 256543137012247325270465 v} :=
  ⟨0, certify 263505041412702261046875 61282253371334535394570 477352409 256543137012247325270465 0 (by decide +kernel)⟩

private def data113_7 : Record := (263505041412702261046875, 227525473295557533366895, 6919803353, 256543137012247325270465, 0)

private def data113_7_cert : {o : Record // Valid o} :=
  ⟨data113_7, finish data113_7 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_7_s0.property data113_7_s1.property) data113_7_s2.property) data113_7_s3.property) (by decide +kernel)⟩

private def data113_8_s0 : {v : ℕ // Piece 263505041412702261046875 231548463666186551729825 2147483648 117969423222465058308950 v} :=
  ⟨0, certify 263505041412702261046875 231548463666186551729825 2147483648 117969423222465058308950 0 (by decide +kernel)⟩

private def data113_8_s1 : {v : ℕ // Piece 263505041412702261046875 117969423222465058308950 2147483648 198867332845254865652450 v} :=
  ⟨0, certify 263505041412702261046875 117969423222465058308950 2147483648 198867332845254865652450 0 (by decide +kernel)⟩

private def data113_8_s2 : {v : ℕ // Piece 263505041412702261046875 198867332845254865652450 2147483648 155972058211144165050950 v} :=
  ⟨1, certify 263505041412702261046875 198867332845254865652450 2147483648 155972058211144165050950 1 (by decide +kernel)⟩

private def data113_8_s3 : {v : ℕ // Piece 263505041412702261046875 155972058211144165050950 477352409 12027400077311045295775 v} :=
  ⟨1, certify 263505041412702261046875 155972058211144165050950 477352409 12027400077311045295775 1 (by decide +kernel)⟩

private def data113_8 : Record := (263505041412702261046875, 231548463666186551729825, 6919803353, 12027400077311045295775, 0)

private def data113_8_cert : {o : Record // Valid o} :=
  ⟨data113_8, finish data113_8 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_8_s0.property data113_8_s1.property) data113_8_s2.property) data113_8_s3.property) (by decide +kernel)⟩

private def data113_9_s0 : {v : ℕ // Piece 263505041412702261046875 210540991736179193018290 2147483648 109072780000980999369490 v} :=
  ⟨0, certify 263505041412702261046875 210540991736179193018290 2147483648 109072780000980999369490 0 (by decide +kernel)⟩

private def data113_9_s1 : {v : ℕ // Piece 263505041412702261046875 109072780000980999369490 2147483648 73518070287460098003565 v} :=
  ⟨0, certify 263505041412702261046875 109072780000980999369490 2147483648 73518070287460098003565 0 (by decide +kernel)⟩

private def data113_9_s2 : {v : ℕ // Piece 263505041412702261046875 73518070287460098003565 2147483648 14461587505794334719265 v} :=
  ⟨1, certify 263505041412702261046875 73518070287460098003565 2147483648 14461587505794334719265 1 (by decide +kernel)⟩

private def data113_9_s3 : {v : ℕ // Piece 263505041412702261046875 14461587505794334719265 477352409 10843469915265035733680 v} :=
  ⟨0, certify 263505041412702261046875 14461587505794334719265 477352409 10843469915265035733680 0 (by decide +kernel)⟩

private def data113_9 : Record := (263505041412702261046875, 210540991736179193018290, 6919803353, 10843469915265035733680, 1)

private def data113_9_cert : {o : Record // Valid o} :=
  ⟨data113_9, finish data113_9 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_9_s0.property data113_9_s1.property) data113_9_s2.property) data113_9_s3.property) (by decide +kernel)⟩

private def data113_10_s0 : {v : ℕ // Piece 263505041412702261046875 29831859634191087850190 2147483648 238545626228043932136515 v} :=
  ⟨1, certify 263505041412702261046875 29831859634191087850190 2147483648 238545626228043932136515 1 (by decide +kernel)⟩

private def data113_10_s1 : {v : ℕ // Piece 263505041412702261046875 238545626228043932136515 2147483648 171039448065475748337590 v} :=
  ⟨0, certify 263505041412702261046875 238545626228043932136515 2147483648 171039448065475748337590 0 (by decide +kernel)⟩

private def data113_10_s2 : {v : ℕ // Piece 263505041412702261046875 171039448065475748337590 2147483648 161776140402187183099040 v} :=
  ⟨1, certify 263505041412702261046875 171039448065475748337590 2147483648 161776140402187183099040 1 (by decide +kernel)⟩

private def data113_10_s3 : {v : ℕ // Piece 263505041412702261046875 161776140402187183099040 477352409 114741180410260371300355 v} :=
  ⟨0, certify 263505041412702261046875 161776140402187183099040 477352409 114741180410260371300355 0 (by decide +kernel)⟩

private def data113_10 : Record := (263505041412702261046875, 29831859634191087850190, 6919803353, 114741180410260371300355, 0)

private def data113_10_cert : {o : Record // Valid o} :=
  ⟨data113_10, finish data113_10 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_10_s0.property data113_10_s1.property) data113_10_s2.property) data113_10_s3.property) (by decide +kernel)⟩

private def data113_11_s0 : {v : ℕ // Piece 263505041412702261046875 93969755703194547977095 2147483648 185469699160532990453695 v} :=
  ⟨1, certify 263505041412702261046875 93969755703194547977095 2147483648 185469699160532990453695 1 (by decide +kernel)⟩

private def data113_11_s1 : {v : ℕ // Piece 263505041412702261046875 185469699160532990453695 2147483648 241743494924373797468920 v} :=
  ⟨0, certify 263505041412702261046875 185469699160532990453695 2147483648 241743494924373797468920 0 (by decide +kernel)⟩

private def data113_11_s2 : {v : ℕ // Piece 263505041412702261046875 241743494924373797468920 2147483648 13768612525152704228395 v} :=
  ⟨0, certify 263505041412702261046875 241743494924373797468920 2147483648 13768612525152704228395 0 (by decide +kernel)⟩

private def data113_11_s3 : {v : ℕ // Piece 263505041412702261046875 13768612525152704228395 477352409 227299485010217741601365 v} :=
  ⟨0, certify 263505041412702261046875 13768612525152704228395 477352409 227299485010217741601365 0 (by decide +kernel)⟩

private def data113_11 : Record := (263505041412702261046875, 93969755703194547977095, 6919803353, 227299485010217741601365, 1)

private def data113_11_cert : {o : Record // Valid o} :=
  ⟨data113_11, finish data113_11 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_11_s0.property data113_11_s1.property) data113_11_s2.property) data113_11_s3.property) (by decide +kernel)⟩

private def data113_12_s0 : {v : ℕ // Piece 263505041412702261046875 36705737624110135688705 2147483648 75992459242867280157980 v} :=
  ⟨1, certify 263505041412702261046875 36705737624110135688705 2147483648 75992459242867280157980 1 (by decide +kernel)⟩

private def data113_12_s1 : {v : ℕ // Piece 263505041412702261046875 75992459242867280157980 2147483648 152794576997017557730505 v} :=
  ⟨1, certify 263505041412702261046875 75992459242867280157980 2147483648 152794576997017557730505 1 (by decide +kernel)⟩

private def data113_12_s2 : {v : ℕ // Piece 263505041412702261046875 152794576997017557730505 2147483648 230957225508926947019405 v} :=
  ⟨0, certify 263505041412702261046875 152794576997017557730505 2147483648 230957225508926947019405 0 (by decide +kernel)⟩

private def data113_12_s3 : {v : ℕ // Piece 263505041412702261046875 230957225508926947019405 477352409 185209382121617952250360 v} :=
  ⟨1, certify 263505041412702261046875 230957225508926947019405 477352409 185209382121617952250360 1 (by decide +kernel)⟩

private def data113_12 : Record := (263505041412702261046875, 36705737624110135688705, 6919803353, 185209382121617952250360, 1)

private def data113_12_cert : {o : Record // Valid o} :=
  ⟨data113_12, finish data113_12 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_12_s0.property data113_12_s1.property) data113_12_s2.property) data113_12_s3.property) (by decide +kernel)⟩

private def data113_13_s0 : {v : ℕ // Piece 263505041412702261046875 7385171407342548438820 2147483648 91005445715742049882795 v} :=
  ⟨1, certify 263505041412702261046875 7385171407342548438820 2147483648 91005445715742049882795 1 (by decide +kernel)⟩

private def data113_13_s1 : {v : ℕ // Piece 263505041412702261046875 91005445715742049882795 2147483648 105786281597892369792895 v} :=
  ⟨0, certify 263505041412702261046875 91005445715742049882795 2147483648 105786281597892369792895 0 (by decide +kernel)⟩

private def data113_13_s2 : {v : ℕ // Piece 263505041412702261046875 105786281597892369792895 2147483648 243293531391697774918495 v} :=
  ⟨0, certify 263505041412702261046875 105786281597892369792895 2147483648 243293531391697774918495 0 (by decide +kernel)⟩

private def data113_13_s3 : {v : ℕ // Piece 263505041412702261046875 243293531391697774918495 477352409 46400079749580374388815 v} :=
  ⟨0, certify 263505041412702261046875 243293531391697774918495 477352409 46400079749580374388815 0 (by decide +kernel)⟩

private def data113_13 : Record := (263505041412702261046875, 7385171407342548438820, 6919803353, 46400079749580374388815, 1)

private def data113_13_cert : {o : Record // Valid o} :=
  ⟨data113_13, finish data113_13 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_13_s0.property data113_13_s1.property) data113_13_s2.property) data113_13_s3.property) (by decide +kernel)⟩

private def data113_14_s0 : {v : ℕ // Piece 263505041412702261046875 211452991472921080920680 2147483648 242972217584466636152330 v} :=
  ⟨0, certify 263505041412702261046875 211452991472921080920680 2147483648 242972217584466636152330 0 (by decide +kernel)⟩

private def data113_14_s1 : {v : ℕ // Piece 263505041412702261046875 242972217584466636152330 2147483648 248831768589271139952230 v} :=
  ⟨1, certify 263505041412702261046875 242972217584466636152330 2147483648 248831768589271139952230 1 (by decide +kernel)⟩

private def data113_14_s2 : {v : ℕ // Piece 263505041412702261046875 248831768589271139952230 2147483648 207941832203413867774130 v} :=
  ⟨1, certify 263505041412702261046875 248831768589271139952230 2147483648 207941832203413867774130 1 (by decide +kernel)⟩

private def data113_14_s3 : {v : ℕ // Piece 263505041412702261046875 207941832203413867774130 477352409 77545679223476933735185 v} :=
  ⟨1, certify 263505041412702261046875 207941832203413867774130 477352409 77545679223476933735185 1 (by decide +kernel)⟩

private def data113_14 : Record := (263505041412702261046875, 211452991472921080920680, 6919803353, 77545679223476933735185, 1)

private def data113_14_cert : {o : Record // Valid o} :=
  ⟨data113_14, finish data113_14 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_14_s0.property data113_14_s1.property) data113_14_s2.property) data113_14_s3.property) (by decide +kernel)⟩

private def data113_15_s0 : {v : ℕ // Piece 263505041412702261046875 43298085260045677116520 2147483648 42474954574053988310245 v} :=
  ⟨1, certify 263505041412702261046875 43298085260045677116520 2147483648 42474954574053988310245 1 (by decide +kernel)⟩

private def data113_15_s1 : {v : ℕ // Piece 263505041412702261046875 42474954574053988310245 2147483648 120586989937541994790720 v} :=
  ⟨1, certify 263505041412702261046875 42474954574053988310245 2147483648 120586989937541994790720 1 (by decide +kernel)⟩

private def data113_15_s2 : {v : ℕ // Piece 263505041412702261046875 120586989937541994790720 2147483648 195549182946349416426070 v} :=
  ⟨0, certify 263505041412702261046875 120586989937541994790720 2147483648 195549182946349416426070 0 (by decide +kernel)⟩

private def data113_15_s3 : {v : ℕ // Piece 263505041412702261046875 195549182946349416426070 477352409 152922717607333571929715 v} :=
  ⟨1, certify 263505041412702261046875 195549182946349416426070 477352409 152922717607333571929715 1 (by decide +kernel)⟩

private def data113_15 : Record := (263505041412702261046875, 43298085260045677116520, 6919803353, 152922717607333571929715, 1)

private def data113_15_cert : {o : Record // Valid o} :=
  ⟨data113_15, finish data113_15 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_15_s0.property data113_15_s1.property) data113_15_s2.property) data113_15_s3.property) (by decide +kernel)⟩

private def data113_16_s0 : {v : ℕ // Piece 263505041412702261046875 52345123196107254479195 2147483648 196049673363984157071920 v} :=
  ⟨1, certify 263505041412702261046875 52345123196107254479195 2147483648 196049673363984157071920 1 (by decide +kernel)⟩

private def data113_16_s1 : {v : ℕ // Piece 263505041412702261046875 196049673363984157071920 2147483648 177687754761482587015145 v} :=
  ⟨1, certify 263505041412702261046875 196049673363984157071920 2147483648 177687754761482587015145 1 (by decide +kernel)⟩

private def data113_16_s2 : {v : ℕ // Piece 263505041412702261046875 177687754761482587015145 2147483648 23806634978388582745745 v} :=
  ⟨0, certify 263505041412702261046875 177687754761482587015145 2147483648 23806634978388582745745 0 (by decide +kernel)⟩

private def data113_16_s3 : {v : ℕ // Piece 263505041412702261046875 23806634978388582745745 477352409 246194223767705395472065 v} :=
  ⟨0, certify 263505041412702261046875 23806634978388582745745 477352409 246194223767705395472065 0 (by decide +kernel)⟩

private def data113_16 : Record := (263505041412702261046875, 52345123196107254479195, 6919803353, 246194223767705395472065, 0)

private def data113_16_cert : {o : Record // Valid o} :=
  ⟨data113_16, finish data113_16 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_16_s0.property data113_16_s1.property) data113_16_s2.property) data113_16_s3.property) (by decide +kernel)⟩

private def data113_17_s0 : {v : ℕ // Piece 263505041412702261046875 259028637799405731846910 2147483648 43936541758497110839210 v} :=
  ⟨1, certify 263505041412702261046875 259028637799405731846910 2147483648 43936541758497110839210 1 (by decide +kernel)⟩

private def data113_17_s1 : {v : ℕ // Piece 263505041412702261046875 43936541758497110839210 2147483648 18193419398981898166135 v} :=
  ⟨0, certify 263505041412702261046875 43936541758497110839210 2147483648 18193419398981898166135 0 (by decide +kernel)⟩

private def data113_17_s2 : {v : ℕ // Piece 263505041412702261046875 18193419398981898166135 2147483648 74817101248928042960185 v} :=
  ⟨0, certify 263505041412702261046875 18193419398981898166135 2147483648 74817101248928042960185 0 (by decide +kernel)⟩

private def data113_17_s3 : {v : ℕ // Piece 263505041412702261046875 74817101248928042960185 477352409 155079038773789368400970 v} :=
  ⟨1, certify 263505041412702261046875 74817101248928042960185 477352409 155079038773789368400970 1 (by decide +kernel)⟩

private def data113_17 : Record := (263505041412702261046875, 259028637799405731846910, 6919803353, 155079038773789368400970, 0)

private def data113_17_cert : {o : Record // Valid o} :=
  ⟨data113_17, finish data113_17 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_17_s0.property data113_17_s1.property) data113_17_s2.property) data113_17_s3.property) (by decide +kernel)⟩

private def data113_18_s0 : {v : ℕ // Piece 263505041412702261046875 105153724351568152205350 2147483648 158113683214390611606475 v} :=
  ⟨1, certify 263505041412702261046875 105153724351568152205350 2147483648 158113683214390611606475 1 (by decide +kernel)⟩

private def data113_18_s1 : {v : ℕ // Piece 263505041412702261046875 158113683214390611606475 2147483648 14958685727756745510100 v} :=
  ⟨1, certify 263505041412702261046875 158113683214390611606475 2147483648 14958685727756745510100 1 (by decide +kernel)⟩

private def data113_18_s2 : {v : ℕ // Piece 263505041412702261046875 14958685727756745510100 2147483648 80072531228581997584975 v} :=
  ⟨0, certify 263505041412702261046875 14958685727756745510100 2147483648 80072531228581997584975 0 (by decide +kernel)⟩

private def data113_18_s3 : {v : ℕ // Piece 263505041412702261046875 80072531228581997584975 477352409 88658871232224317447825 v} :=
  ⟨1, certify 263505041412702261046875 80072531228581997584975 477352409 88658871232224317447825 1 (by decide +kernel)⟩

private def data113_18 : Record := (263505041412702261046875, 105153724351568152205350, 6919803353, 88658871232224317447825, 1)

private def data113_18_cert : {o : Record // Valid o} :=
  ⟨data113_18, finish data113_18 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_18_s0.property data113_18_s1.property) data113_18_s2.property) data113_18_s3.property) (by decide +kernel)⟩

private def data113_19_s0 : {v : ℕ // Piece 263505041412702261046875 224446530759092934840495 2147483648 211821621072959945822220 v} :=
  ⟨0, certify 263505041412702261046875 224446530759092934840495 2147483648 211821621072959945822220 0 (by decide +kernel)⟩

private def data113_19_s1 : {v : ℕ // Piece 263505041412702261046875 211821621072959945822220 2147483648 241639633986602996652570 v} :=
  ⟨0, certify 263505041412702261046875 211821621072959945822220 2147483648 241639633986602996652570 0 (by decide +kernel)⟩

private def data113_19_s2 : {v : ℕ // Piece 263505041412702261046875 241639633986602996652570 2147483648 113111581709235460790295 v} :=
  ⟨1, certify 263505041412702261046875 241639633986602996652570 2147483648 113111581709235460790295 1 (by decide +kernel)⟩

private def data113_19_s3 : {v : ℕ // Piece 263505041412702261046875 113111581709235460790295 477352409 80931522724040371822290 v} :=
  ⟨1, certify 263505041412702261046875 113111581709235460790295 477352409 80931522724040371822290 1 (by decide +kernel)⟩

private def data113_19 : Record := (263505041412702261046875, 224446530759092934840495, 6919803353, 80931522724040371822290, 0)

private def data113_19_cert : {o : Record // Valid o} :=
  ⟨data113_19, finish data113_19 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_19_s0.property data113_19_s1.property) data113_19_s2.property) data113_19_s3.property) (by decide +kernel)⟩

private def data113_20_s0 : {v : ℕ // Piece 263505041412702261046875 227036188441254647049264 2147483648 122218526791876290611184 v} :=
  ⟨1, certify 263505041412702261046875 227036188441254647049264 2147483648 122218526791876290611184 1 (by decide +kernel)⟩

private def data113_20_s1 : {v : ℕ // Piece 263505041412702261046875 122218526791876290611184 2147483648 208479198568854486597579 v} :=
  ⟨1, certify 263505041412702261046875 122218526791876290611184 2147483648 208479198568854486597579 1 (by decide +kernel)⟩

private def data113_20_s2 : {v : ℕ // Piece 263505041412702261046875 208479198568854486597579 2147483648 92185753546991337717699 v} :=
  ⟨1, certify 263505041412702261046875 208479198568854486597579 2147483648 92185753546991337717699 1 (by decide +kernel)⟩

private def data113_20_s3 : {v : ℕ // Piece 263505041412702261046875 92185753546991337717699 477352409 173481832040585787335763 v} :=
  ⟨1, certify 263505041412702261046875 92185753546991337717699 477352409 173481832040585787335763 1 (by decide +kernel)⟩

private def data113_20 : Record := (263505041412702261046875, 227036188441254647049264, 6919803353, 173481832040585787335763, 0)

private def data113_20_cert : {o : Record // Valid o} :=
  ⟨data113_20, finish data113_20 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_20_s0.property data113_20_s1.property) data113_20_s2.property) data113_20_s3.property) (by decide +kernel)⟩

private def data113_21_s0 : {v : ℕ // Piece 263505041412702261046875 127945032065331775265754 2147483648 5372259960003400715499 v} :=
  ⟨1, certify 263505041412702261046875 127945032065331775265754 2147483648 5372259960003400715499 1 (by decide +kernel)⟩

private def data113_21_s1 : {v : ℕ // Piece 263505041412702261046875 5372259960003400715499 2147483648 244766312267945989190094 v} :=
  ⟨1, certify 263505041412702261046875 5372259960003400715499 2147483648 244766312267945989190094 1 (by decide +kernel)⟩

private def data113_21_s2 : {v : ℕ // Piece 263505041412702261046875 244766312267945989190094 2147483648 232087043200307701503789 v} :=
  ⟨0, certify 263505041412702261046875 244766312267945989190094 2147483648 232087043200307701503789 0 (by decide +kernel)⟩

private def data113_21_s3 : {v : ℕ // Piece 263505041412702261046875 232087043200307701503789 477352409 157924705232306848852593 v} :=
  ⟨1, certify 263505041412702261046875 232087043200307701503789 477352409 157924705232306848852593 1 (by decide +kernel)⟩

private def data113_21 : Record := (263505041412702261046875, 127945032065331775265754, 6919803353, 157924705232306848852593, 1)

private def data113_21_cert : {o : Record // Valid o} :=
  ⟨data113_21, finish data113_21 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_21_s0.property data113_21_s1.property) data113_21_s2.property) data113_21_s3.property) (by decide +kernel)⟩

private def data113_22_s0 : {v : ℕ // Piece 263505041412702261046875 257907849864931605113442 2147483648 204921017949383680434327 v} :=
  ⟨1, certify 263505041412702261046875 257907849864931605113442 2147483648 204921017949383680434327 1 (by decide +kernel)⟩

private def data113_22_s1 : {v : ℕ // Piece 263505041412702261046875 204921017949383680434327 2147483648 62141374725331504426137 v} :=
  ⟨1, certify 263505041412702261046875 204921017949383680434327 2147483648 62141374725331504426137 1 (by decide +kernel)⟩

private def data113_22_s2 : {v : ℕ // Piece 263505041412702261046875 62141374725331504426137 2147483648 38852645714106844813497 v} :=
  ⟨0, certify 263505041412702261046875 62141374725331504426137 2147483648 38852645714106844813497 0 (by decide +kernel)⟩

private def data113_22_s3 : {v : ℕ // Piece 263505041412702261046875 38852645714106844813497 477352409 34700107070765509675839 v} :=
  ⟨0, certify 263505041412702261046875 38852645714106844813497 477352409 34700107070765509675839 0 (by decide +kernel)⟩

private def data113_22 : Record := (263505041412702261046875, 257907849864931605113442, 6919803353, 34700107070765509675839, 0)

private def data113_22_cert : {o : Record // Valid o} :=
  ⟨data113_22, finish data113_22 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_22_s0.property data113_22_s1.property) data113_22_s2.property) data113_22_s3.property) (by decide +kernel)⟩

private def data113_23_s0 : {v : ℕ // Piece 263505041412702261046875 181589950623452778049725 2147483648 228996553643302785969600 v} :=
  ⟨0, certify 263505041412702261046875 181589950623452778049725 2147483648 228996553643302785969600 0 (by decide +kernel)⟩

private def data113_23_s1 : {v : ℕ // Piece 263505041412702261046875 228996553643302785969600 2147483648 113115042617476040157600 v} :=
  ⟨0, certify 263505041412702261046875 228996553643302785969600 2147483648 113115042617476040157600 0 (by decide +kernel)⟩

private def data113_23_s2 : {v : ℕ // Piece 263505041412702261046875 113115042617476040157600 2147483648 56365887116296466704350 v} :=
  ⟨0, certify 263505041412702261046875 113115042617476040157600 2147483648 56365887116296466704350 0 (by decide +kernel)⟩

private def data113_23_s3 : {v : ℕ // Piece 263505041412702261046875 56365887116296466704350 477352409 47534586560966467177200 v} :=
  ⟨0, certify 263505041412702261046875 56365887116296466704350 477352409 47534586560966467177200 0 (by decide +kernel)⟩

private def data113_23 : Record := (263505041412702261046875, 181589950623452778049725, 6919803353, 47534586560966467177200, 0)

private def data113_23_cert : {o : Record // Valid o} :=
  ⟨data113_23, finish data113_23 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_23_s0.property data113_23_s1.property) data113_23_s2.property) data113_23_s3.property) (by decide +kernel)⟩

private def data113_24_s0 : {v : ℕ // Piece 263505041412702261046875 168193252260637910877375 2147483648 253440306944837710448625 v} :=
  ⟨1, certify 263505041412702261046875 168193252260637910877375 2147483648 253440306944837710448625 1 (by decide +kernel)⟩

private def data113_24_s1 : {v : ℕ // Piece 263505041412702261046875 253440306944837710448625 2147483648 191519759605278725719875 v} :=
  ⟨1, certify 263505041412702261046875 253440306944837710448625 2147483648 191519759605278725719875 1 (by decide +kernel)⟩

private def data113_24_s2 : {v : ℕ // Piece 263505041412702261046875 191519759605278725719875 2147483648 52778713960989123644250 v} :=
  ⟨1, certify 263505041412702261046875 191519759605278725719875 2147483648 52778713960989123644250 1 (by decide +kernel)⟩

private def data113_24_s3 : {v : ℕ // Piece 263505041412702261046875 52778713960989123644250 477352409 163428905195954518215375 v} :=
  ⟨0, certify 263505041412702261046875 52778713960989123644250 477352409 163428905195954518215375 0 (by decide +kernel)⟩

private def data113_24 : Record := (263505041412702261046875, 168193252260637910877375, 6919803353, 163428905195954518215375, 1)

private def data113_24_cert : {o : Record // Valid o} :=
  ⟨data113_24, finish data113_24 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_24_s0.property data113_24_s1.property) data113_24_s2.property) data113_24_s3.property) (by decide +kernel)⟩

private def data113_25_s0 : {v : ℕ // Piece 263505041412702261046875 203184015850544352238125 2147483648 234044937937293096678750 v} :=
  ⟨1, certify 263505041412702261046875 203184015850544352238125 2147483648 234044937937293096678750 1 (by decide +kernel)⟩

private def data113_25_s1 : {v : ℕ // Piece 263505041412702261046875 234044937937293096678750 2147483648 252154860884614450822500 v} :=
  ⟨1, certify 263505041412702261046875 234044937937293096678750 2147483648 252154860884614450822500 1 (by decide +kernel)⟩

private def data113_25_s2 : {v : ℕ // Piece 263505041412702261046875 252154860884614450822500 2147483648 243209570229670340638125 v} :=
  ⟨1, certify 263505041412702261046875 252154860884614450822500 2147483648 243209570229670340638125 1 (by decide +kernel)⟩

private def data113_25_s3 : {v : ℕ // Piece 263505041412702261046875 243209570229670340638125 477352409 136951775627986519751250 v} :=
  ⟨0, certify 263505041412702261046875 243209570229670340638125 477352409 136951775627986519751250 0 (by decide +kernel)⟩

private def data113_25 : Record := (263505041412702261046875, 203184015850544352238125, 6919803353, 136951775627986519751250, 1)

private def data113_25_cert : {o : Record // Valid o} :=
  ⟨data113_25, finish data113_25 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_25_s0.property data113_25_s1.property) data113_25_s2.property) data113_25_s3.property) (by decide +kernel)⟩

private def data113_26_s0 : {v : ℕ // Piece 263505041412702261046875 57122145611597164848750 2147483648 255379485159091792248750 v} :=
  ⟨0, certify 263505041412702261046875 57122145611597164848750 2147483648 255379485159091792248750 0 (by decide +kernel)⟩

private def data113_26_s1 : {v : ℕ // Piece 263505041412702261046875 255379485159091792248750 2147483648 54956077137515609055000 v} :=
  ⟨1, certify 263505041412702261046875 255379485159091792248750 2147483648 54956077137515609055000 1 (by decide +kernel)⟩

private def data113_26_s2 : {v : ℕ // Piece 263505041412702261046875 54956077137515609055000 2147483648 256653043063331432017500 v} :=
  ⟨1, certify 263505041412702261046875 54956077137515609055000 2147483648 256653043063331432017500 1 (by decide +kernel)⟩

private def data113_26_s3 : {v : ℕ // Piece 263505041412702261046875 256653043063331432017500 477352409 133637052898316724631875 v} :=
  ⟨0, certify 263505041412702261046875 256653043063331432017500 477352409 133637052898316724631875 0 (by decide +kernel)⟩

private def data113_26 : Record := (263505041412702261046875, 57122145611597164848750, 6919803353, 133637052898316724631875, 0)

private def data113_26_cert : {o : Record // Valid o} :=
  ⟨data113_26, finish data113_26 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_26_s0.property data113_26_s1.property) data113_26_s2.property) data113_26_s3.property) (by decide +kernel)⟩

private def data113_27_s0 : {v : ℕ // Piece 263505041412702261046875 254418660674333217562500 2147483648 36345522953476173937500 v} :=
  ⟨0, certify 263505041412702261046875 254418660674333217562500 2147483648 36345522953476173937500 0 (by decide +kernel)⟩

private def data113_27_s1 : {v : ℕ // Piece 263505041412702261046875 36345522953476173937500 2147483648 118122949598797565296875 v} :=
  ⟨0, certify 263505041412702261046875 36345522953476173937500 2147483648 118122949598797565296875 0 (by decide +kernel)⟩

private def data113_27_s2 : {v : ℕ // Piece 263505041412702261046875 118122949598797565296875 2147483648 54518284430214260906250 v} :=
  ⟨1, certify 263505041412702261046875 118122949598797565296875 2147483648 54518284430214260906250 1 (by decide +kernel)⟩

private def data113_27_s3 : {v : ℕ // Piece 263505041412702261046875 54518284430214260906250 477352409 245332279935964174078125 v} :=
  ⟨0, certify 263505041412702261046875 54518284430214260906250 477352409 245332279935964174078125 0 (by decide +kernel)⟩

private def data113_27 : Record := (263505041412702261046875, 254418660674333217562500, 6919803353, 245332279935964174078125, 1)

private def data113_27_cert : {o : Record // Valid o} :=
  ⟨data113_27, finish data113_27 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data113_27_s0.property data113_27_s1.property) data113_27_s2.property) data113_27_s3.property) (by decide +kernel)⟩


private def runs113 : List Record := [data113_0, data113_1, data113_2, data113_3, data113_4, data113_5, data113_6, data113_7, data113_8, data113_9, data113_10, data113_11, data113_12, data113_13, data113_14, data113_15, data113_16, data113_17, data113_18, data113_19, data113_20, data113_21, data113_22, data113_23, data113_24, data113_25, data113_26, data113_27]

private lemma cert113 : ∀ o ∈ runs113, Valid o :=
  valid_cons (o := data113_0) data113_0_cert.property (
    valid_cons (o := data113_1) data113_1_cert.property (
    valid_cons (o := data113_2) data113_2_cert.property (
    valid_cons (o := data113_3) data113_3_cert.property (
    valid_cons (o := data113_4) data113_4_cert.property (
    valid_cons (o := data113_5) data113_5_cert.property (
    valid_cons (o := data113_6) data113_6_cert.property (
    valid_cons (o := data113_7) data113_7_cert.property (
    valid_cons (o := data113_8) data113_8_cert.property (
    valid_cons (o := data113_9) data113_9_cert.property (
    valid_cons (o := data113_10) data113_10_cert.property (
    valid_cons (o := data113_11) data113_11_cert.property (
    valid_cons (o := data113_12) data113_12_cert.property (
    valid_cons (o := data113_13) data113_13_cert.property (
    valid_cons (o := data113_14) data113_14_cert.property (
    valid_cons (o := data113_15) data113_15_cert.property (
    valid_cons (o := data113_16) data113_16_cert.property (
    valid_cons (o := data113_17) data113_17_cert.property (
    valid_cons (o := data113_18) data113_18_cert.property (
    valid_cons (o := data113_19) data113_19_cert.property (
    valid_cons (o := data113_20) data113_20_cert.property (
    valid_cons (o := data113_21) data113_21_cert.property (
    valid_cons (o := data113_22) data113_22_cert.property (
    valid_cons (o := data113_23) data113_23_cert.property (
    valid_cons (o := data113_24) data113_24_cert.property (
    valid_cons (o := data113_25) data113_25_cert.property (
    valid_cons (o := data113_26) data113_26_cert.property (
    valid_cons (o := data113_27) data113_27_cert.property (
    valid_empty))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row113 : Covered 113 :=
  col29 113 (by decide) runs113 [0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert113 (by decide +kernel)

private def data124_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data124_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 0 (by decide +kernel)⟩

private def data124_0_s2 : {v : ℕ // Piece 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 v} :=
  ⟨0, certify 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 0 (by decide +kernel)⟩

private def data124_0_s3 : {v : ℕ // Piece 48076088562799171875 22305564006608843416 1150948409 44817693155008210742 v} :=
  ⟨0, certify 48076088562799171875 22305564006608843416 1150948409 44817693155008210742 0 (by decide +kernel)⟩

private def data124_0 : Record := (48076088562799171875, 1, 7593399353, 44817693155008210742, 1)

private def data124_0_cert : {o : Record // Valid o} :=
  ⟨data124_0, finish data124_0 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_0_s0.property data124_0_s1.property) data124_0_s2.property) data124_0_s3.property) (by decide +kernel)⟩

private def data124_1_s0 : {v : ℕ // Piece 48076088562799171875 2132098588845900382 2147483648 35935548790351235092 v} :=
  ⟨1, certify 48076088562799171875 2132098588845900382 2147483648 35935548790351235092 1 (by decide +kernel)⟩

private def data124_1_s1 : {v : ℕ // Piece 48076088562799171875 35935548790351235092 2147483648 15103713993991339852 v} :=
  ⟨1, certify 48076088562799171875 35935548790351235092 2147483648 15103713993991339852 1 (by decide +kernel)⟩

private def data124_1_s2 : {v : ℕ // Piece 48076088562799171875 15103713993991339852 2147483648 14121256267738881787 v} :=
  ⟨0, certify 48076088562799171875 15103713993991339852 2147483648 14121256267738881787 0 (by decide +kernel)⟩

private def data124_1_s3 : {v : ℕ // Piece 48076088562799171875 14121256267738881787 1150948409 602829239627584694 v} :=
  ⟨0, certify 48076088562799171875 14121256267738881787 1150948409 602829239627584694 0 (by decide +kernel)⟩

private def data124_1 : Record := (48076088562799171875, 2132098588845900382, 7593399353, 602829239627584694, 0)

private def data124_1_cert : {o : Record // Valid o} :=
  ⟨data124_1, finish data124_1 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_1_s0.property data124_1_s1.property) data124_1_s2.property) data124_1_s3.property) (by decide +kernel)⟩

private def data124_2_s0 : {v : ℕ // Piece 48076088562799171875 5559984628549716999 2147483648 6786165321376142844 v} :=
  ⟨0, certify 48076088562799171875 5559984628549716999 2147483648 6786165321376142844 0 (by decide +kernel)⟩

private def data124_2_s1 : {v : ℕ // Piece 48076088562799171875 6786165321376142844 2147483648 46825389213981601539 v} :=
  ⟨1, certify 48076088562799171875 6786165321376142844 2147483648 46825389213981601539 1 (by decide +kernel)⟩

private def data124_2_s2 : {v : ℕ // Piece 48076088562799171875 46825389213981601539 2147483648 39986224956368709834 v} :=
  ⟨1, certify 48076088562799171875 46825389213981601539 2147483648 39986224956368709834 1 (by decide +kernel)⟩

private def data124_2_s3 : {v : ℕ // Piece 48076088562799171875 39986224956368709834 1150948409 4354084649558600133 v} :=
  ⟨0, certify 48076088562799171875 39986224956368709834 1150948409 4354084649558600133 0 (by decide +kernel)⟩

private def data124_2 : Record := (48076088562799171875, 5559984628549716999, 7593399353, 4354084649558600133, 0)

private def data124_2_cert : {o : Record // Valid o} :=
  ⟨data124_2, finish data124_2 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_2_s0.property data124_2_s1.property) data124_2_s2.property) data124_2_s3.property) (by decide +kernel)⟩

private def data124_3_s0 : {v : ℕ // Piece 48076088562799171875 31782366122495159543 2147483648 13451931981182891333 v} :=
  ⟨0, certify 48076088562799171875 31782366122495159543 2147483648 13451931981182891333 0 (by decide +kernel)⟩

private def data124_3_s1 : {v : ℕ // Piece 48076088562799171875 13451931981182891333 2147483648 7079118899539723073 v} :=
  ⟨0, certify 48076088562799171875 13451931981182891333 2147483648 7079118899539723073 0 (by decide +kernel)⟩

private def data124_3_s2 : {v : ℕ // Piece 48076088562799171875 7079118899539723073 2147483648 32072890514811697013 v} :=
  ⟨0, certify 48076088562799171875 7079118899539723073 2147483648 32072890514811697013 0 (by decide +kernel)⟩

private def data124_3_s3 : {v : ℕ // Piece 48076088562799171875 32072890514811697013 1150948409 22924180974515129656 v} :=
  ⟨0, certify 48076088562799171875 32072890514811697013 1150948409 22924180974515129656 0 (by decide +kernel)⟩

private def data124_3 : Record := (48076088562799171875, 31782366122495159543, 7593399353, 22924180974515129656, 0)

private def data124_3_cert : {o : Record // Valid o} :=
  ⟨data124_3, finish data124_3 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_3_s0.property data124_3_s1.property) data124_3_s2.property) data124_3_s3.property) (by decide +kernel)⟩

private def data124_4_s0 : {v : ℕ // Piece 48076088562799171875 24114954794157838646 2147483648 36055585154200186526 v} :=
  ⟨0, certify 48076088562799171875 24114954794157838646 2147483648 36055585154200186526 0 (by decide +kernel)⟩

private def data124_4_s1 : {v : ℕ // Piece 48076088562799171875 36055585154200186526 2147483648 21813966919845938306 v} :=
  ⟨0, certify 48076088562799171875 36055585154200186526 2147483648 21813966919845938306 0 (by decide +kernel)⟩

private def data124_4_s2 : {v : ℕ // Piece 48076088562799171875 21813966919845938306 2147483648 43363960380466017236 v} :=
  ⟨1, certify 48076088562799171875 21813966919845938306 2147483648 43363960380466017236 1 (by decide +kernel)⟩

private def data124_4_s3 : {v : ℕ // Piece 48076088562799171875 43363960380466017236 1150948409 42335705353005607207 v} :=
  ⟨0, certify 48076088562799171875 43363960380466017236 1150948409 42335705353005607207 0 (by decide +kernel)⟩

private def data124_4 : Record := (48076088562799171875, 24114954794157838646, 7593399353, 42335705353005607207, 1)

private def data124_4_cert : {o : Record // Valid o} :=
  ⟨data124_4, finish data124_4 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_4_s0.property data124_4_s1.property) data124_4_s2.property) data124_4_s3.property) (by decide +kernel)⟩

private def data124_5_s0 : {v : ℕ // Piece 48076088562799171875 21577676794741920972 2147483648 22650814335645694632 v} :=
  ⟨1, certify 48076088562799171875 21577676794741920972 2147483648 22650814335645694632 1 (by decide +kernel)⟩

private def data124_5_s1 : {v : ℕ // Piece 48076088562799171875 22650814335645694632 2147483648 16984477114816184967 v} :=
  ⟨0, certify 48076088562799171875 22650814335645694632 2147483648 16984477114816184967 0 (by decide +kernel)⟩

private def data124_5_s2 : {v : ℕ // Piece 48076088562799171875 16984477114816184967 2147483648 11411484215181067227 v} :=
  ⟨1, certify 48076088562799171875 16984477114816184967 2147483648 11411484215181067227 1 (by decide +kernel)⟩

private def data124_5_s3 : {v : ℕ // Piece 48076088562799171875 11411484215181067227 1150948409 45683922665647231224 v} :=
  ⟨1, certify 48076088562799171875 11411484215181067227 1150948409 45683922665647231224 1 (by decide +kernel)⟩

private def data124_5 : Record := (48076088562799171875, 21577676794741920972, 7593399353, 45683922665647231224, 1)

private def data124_5_cert : {o : Record // Valid o} :=
  ⟨data124_5, finish data124_5 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_5_s0.property data124_5_s1.property) data124_5_s2.property) data124_5_s3.property) (by decide +kernel)⟩

private def data124_6_s0 : {v : ℕ // Piece 48076088562799171875 27305049518016487879 2147483648 7473941557800288874 v} :=
  ⟨0, certify 48076088562799171875 27305049518016487879 2147483648 7473941557800288874 0 (by decide +kernel)⟩

private def data124_6_s1 : {v : ℕ // Piece 48076088562799171875 7473941557800288874 2147483648 32144348625594183469 v} :=
  ⟨1, certify 48076088562799171875 7473941557800288874 2147483648 32144348625594183469 1 (by decide +kernel)⟩

private def data124_6_s2 : {v : ℕ // Piece 48076088562799171875 32144348625594183469 2147483648 26462079509195173414 v} :=
  ⟨0, certify 48076088562799171875 32144348625594183469 2147483648 26462079509195173414 0 (by decide +kernel)⟩

private def data124_6_s3 : {v : ℕ // Piece 48076088562799171875 26462079509195173414 1150948409 37342690457487049343 v} :=
  ⟨0, certify 48076088562799171875 26462079509195173414 1150948409 37342690457487049343 0 (by decide +kernel)⟩

private def data124_6 : Record := (48076088562799171875, 27305049518016487879, 7593399353, 37342690457487049343, 1)

private def data124_6_cert : {o : Record // Valid o} :=
  ⟨data124_6, finish data124_6 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_6_s0.property data124_6_s1.property) data124_6_s2.property) data124_6_s3.property) (by decide +kernel)⟩

private def data124_7_s0 : {v : ℕ // Piece 48076088562799171875 27423275475627392953 2147483648 253705816480633918 v} :=
  ⟨0, certify 48076088562799171875 27423275475627392953 2147483648 253705816480633918 0 (by decide +kernel)⟩

private def data124_7_s1 : {v : ℕ // Piece 48076088562799171875 253705816480633918 2147483648 17862577347135050083 v} :=
  ⟨1, certify 48076088562799171875 253705816480633918 2147483648 17862577347135050083 1 (by decide +kernel)⟩

private def data124_7_s2 : {v : ℕ // Piece 48076088562799171875 17862577347135050083 2147483648 42124432836442722448 v} :=
  ⟨0, certify 48076088562799171875 17862577347135050083 2147483648 42124432836442722448 0 (by decide +kernel)⟩

private def data124_7_s3 : {v : ℕ // Piece 48076088562799171875 42124432836442722448 1150948409 30049511488732732376 v} :=
  ⟨1, certify 48076088562799171875 42124432836442722448 1150948409 30049511488732732376 1 (by decide +kernel)⟩

private def data124_7 : Record := (48076088562799171875, 27423275475627392953, 7593399353, 30049511488732732376, 0)

private def data124_7_cert : {o : Record // Valid o} :=
  ⟨data124_7, finish data124_7 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_7_s0.property data124_7_s1.property) data124_7_s2.property) data124_7_s3.property) (by decide +kernel)⟩

private def data124_8_s0 : {v : ℕ // Piece 48076088562799171875 6478410449055150531 2147483648 30411924946347961836 v} :=
  ⟨1, certify 48076088562799171875 6478410449055150531 2147483648 30411924946347961836 1 (by decide +kernel)⟩

private def data124_8_s1 : {v : ℕ // Piece 48076088562799171875 30411924946347961836 2147483648 18798784839149020416 v} :=
  ⟨0, certify 48076088562799171875 30411924946347961836 2147483648 18798784839149020416 0 (by decide +kernel)⟩

private def data124_8_s2 : {v : ℕ // Piece 48076088562799171875 18798784839149020416 2147483648 26420376175510378896 v} :=
  ⟨0, certify 48076088562799171875 18798784839149020416 2147483648 26420376175510378896 0 (by decide +kernel)⟩

private def data124_8_s3 : {v : ℕ // Piece 48076088562799171875 26420376175510378896 1150948409 14264250430780204002 v} :=
  ⟨1, certify 48076088562799171875 26420376175510378896 1150948409 14264250430780204002 1 (by decide +kernel)⟩

private def data124_8 : Record := (48076088562799171875, 6478410449055150531, 7593399353, 14264250430780204002, 0)

private def data124_8_cert : {o : Record // Valid o} :=
  ⟨data124_8, finish data124_8 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_8_s0.property data124_8_s1.property) data124_8_s2.property) data124_8_s3.property) (by decide +kernel)⟩

private def data124_9_s0 : {v : ℕ // Piece 48076088562799171875 15979453652538798167 2147483648 3469654064917932677 v} :=
  ⟨0, certify 48076088562799171875 15979453652538798167 2147483648 3469654064917932677 0 (by decide +kernel)⟩

private def data124_9_s1 : {v : ℕ // Piece 48076088562799171875 3469654064917932677 2147483648 20627007978579974987 v} :=
  ⟨1, certify 48076088562799171875 3469654064917932677 2147483648 20627007978579974987 1 (by decide +kernel)⟩

private def data124_9_s2 : {v : ℕ // Piece 48076088562799171875 20627007978579974987 2147483648 43427566752377443472 v} :=
  ⟨1, certify 48076088562799171875 20627007978579974987 2147483648 43427566752377443472 1 (by decide +kernel)⟩

private def data124_9_s3 : {v : ℕ // Piece 48076088562799171875 43427566752377443472 1150948409 46310430681322794289 v} :=
  ⟨0, certify 48076088562799171875 43427566752377443472 1150948409 46310430681322794289 0 (by decide +kernel)⟩

private def data124_9 : Record := (48076088562799171875, 15979453652538798167, 7593399353, 46310430681322794289, 0)

private def data124_9_cert : {o : Record // Valid o} :=
  ⟨data124_9, finish data124_9 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_9_s0.property data124_9_s1.property) data124_9_s2.property) data124_9_s3.property) (by decide +kernel)⟩

private def data124_10_s0 : {v : ℕ // Piece 48076088562799171875 29572187845147749494 2147483648 29303002091149745189 v} :=
  ⟨1, certify 48076088562799171875 29572187845147749494 2147483648 29303002091149745189 1 (by decide +kernel)⟩

private def data124_10_s1 : {v : ℕ // Piece 48076088562799171875 29303002091149745189 2147483648 22812276901726469234 v} :=
  ⟨0, certify 48076088562799171875 29303002091149745189 2147483648 22812276901726469234 0 (by decide +kernel)⟩

private def data124_10_s2 : {v : ℕ // Piece 48076088562799171875 22812276901726469234 2147483648 18858137496258497129 v} :=
  ⟨0, certify 48076088562799171875 22812276901726469234 2147483648 18858137496258497129 0 (by decide +kernel)⟩

private def data124_10_s3 : {v : ℕ // Piece 48076088562799171875 18858137496258497129 1150948409 39650206188579005173 v} :=
  ⟨0, certify 48076088562799171875 18858137496258497129 1150948409 39650206188579005173 0 (by decide +kernel)⟩

private def data124_10 : Record := (48076088562799171875, 29572187845147749494, 7593399353, 39650206188579005173, 1)

private def data124_10_cert : {o : Record // Valid o} :=
  ⟨data124_10, finish data124_10 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_10_s0.property data124_10_s1.property) data124_10_s2.property) data124_10_s3.property) (by decide +kernel)⟩

private def data124_11_s0 : {v : ℕ // Piece 48076088562799171875 33247894919875126008 2147483648 3001406265523813623 v} :=
  ⟨0, certify 48076088562799171875 33247894919875126008 2147483648 3001406265523813623 0 (by decide +kernel)⟩

private def data124_11_s1 : {v : ℕ // Piece 48076088562799171875 3001406265523813623 2147483648 5138527900622069688 v} :=
  ⟨0, certify 48076088562799171875 3001406265523813623 2147483648 5138527900622069688 0 (by decide +kernel)⟩

private def data124_11_s2 : {v : ℕ // Piece 48076088562799171875 5138527900622069688 2147483648 4017859188134522703 v} :=
  ⟨1, certify 48076088562799171875 5138527900622069688 2147483648 4017859188134522703 1 (by decide +kernel)⟩

private def data124_11_s3 : {v : ℕ // Piece 48076088562799171875 4017859188134522703 1150948409 24197886612723927936 v} :=
  ⟨0, certify 48076088562799171875 4017859188134522703 1150948409 24197886612723927936 0 (by decide +kernel)⟩

private def data124_11 : Record := (48076088562799171875, 33247894919875126008, 7593399353, 24197886612723927936, 1)

private def data124_11_cert : {o : Record // Valid o} :=
  ⟨data124_11, finish data124_11 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_11_s0.property data124_11_s1.property) data124_11_s2.property) data124_11_s3.property) (by decide +kernel)⟩

private def data124_12_s0 : {v : ℕ // Piece 48076088562799171875 2061559682318050771 2147483648 8547111974685512401 v} :=
  ⟨1, certify 48076088562799171875 2061559682318050771 2147483648 8547111974685512401 1 (by decide +kernel)⟩

private def data124_12_s1 : {v : ℕ // Piece 48076088562799171875 8547111974685512401 2147483648 18429221447521321681 v} :=
  ⟨0, certify 48076088562799171875 8547111974685512401 2147483648 18429221447521321681 0 (by decide +kernel)⟩

private def data124_12_s2 : {v : ℕ // Piece 48076088562799171875 18429221447521321681 2147483648 22736049668900026861 v} :=
  ⟨1, certify 48076088562799171875 18429221447521321681 2147483648 22736049668900026861 1 (by decide +kernel)⟩

private def data124_12_s3 : {v : ℕ // Piece 48076088562799171875 22736049668900026861 1150948409 12061435318337613332 v} :=
  ⟨0, certify 48076088562799171875 22736049668900026861 1150948409 12061435318337613332 0 (by decide +kernel)⟩

private def data124_12 : Record := (48076088562799171875, 2061559682318050771, 7593399353, 12061435318337613332, 0)

private def data124_12_cert : {o : Record // Valid o} :=
  ⟨data124_12, finish data124_12 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_12_s0.property data124_12_s1.property) data124_12_s2.property) data124_12_s3.property) (by decide +kernel)⟩

private def data124_13_s0 : {v : ℕ // Piece 48076088562799171875 28619490138176703097 2147483648 44530464068853237382 v} :=
  ⟨1, certify 48076088562799171875 28619490138176703097 2147483648 44530464068853237382 1 (by decide +kernel)⟩

private def data124_13_s1 : {v : ℕ // Piece 48076088562799171875 44530464068853237382 2147483648 25499446041046728967 v} :=
  ⟨0, certify 48076088562799171875 44530464068853237382 2147483648 25499446041046728967 0 (by decide +kernel)⟩

private def data124_13_s2 : {v : ℕ // Piece 48076088562799171875 25499446041046728967 2147483648 30059796108803071852 v} :=
  ⟨0, certify 48076088562799171875 25499446041046728967 2147483648 30059796108803071852 0 (by decide +kernel)⟩

private def data124_13_s3 : {v : ℕ // Piece 48076088562799171875 30059796108803071852 1150948409 35847262598040333599 v} :=
  ⟨0, certify 48076088562799171875 30059796108803071852 1150948409 35847262598040333599 0 (by decide +kernel)⟩

private def data124_13 : Record := (48076088562799171875, 28619490138176703097, 7593399353, 35847262598040333599, 1)

private def data124_13_cert : {o : Record // Valid o} :=
  ⟨data124_13, finish data124_13 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_13_s0.property data124_13_s1.property) data124_13_s2.property) data124_13_s3.property) (by decide +kernel)⟩

private def data124_14_s0 : {v : ℕ // Piece 48076088562799171875 16147521965924114379 2147483648 43931241382485554124 v} :=
  ⟨0, certify 48076088562799171875 16147521965924114379 2147483648 43931241382485554124 0 (by decide +kernel)⟩

private def data124_14_s1 : {v : ℕ // Piece 48076088562799171875 43931241382485554124 2147483648 35967410704379968719 v} :=
  ⟨1, certify 48076088562799171875 43931241382485554124 2147483648 35967410704379968719 1 (by decide +kernel)⟩

private def data124_14_s2 : {v : ℕ // Piece 48076088562799171875 35967410704379968719 2147483648 5434662470575047414 v} :=
  ⟨1, certify 48076088562799171875 35967410704379968719 2147483648 5434662470575047414 1 (by decide +kernel)⟩

private def data124_14_s3 : {v : ℕ // Piece 48076088562799171875 5434662470575047414 1150948409 15666092803607256093 v} :=
  ⟨0, certify 48076088562799171875 5434662470575047414 1150948409 15666092803607256093 0 (by decide +kernel)⟩

private def data124_14 : Record := (48076088562799171875, 16147521965924114379, 7593399353, 15666092803607256093, 0)

private def data124_14_cert : {o : Record // Valid o} :=
  ⟨data124_14, finish data124_14 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_14_s0.property data124_14_s1.property) data124_14_s2.property) data124_14_s3.property) (by decide +kernel)⟩

private def data124_15_s0 : {v : ℕ // Piece 48076088562799171875 29116624625789042828 2147483648 27466179541376201918 v} :=
  ⟨1, certify 48076088562799171875 29116624625789042828 2147483648 27466179541376201918 1 (by decide +kernel)⟩

private def data124_15_s1 : {v : ℕ // Piece 48076088562799171875 27466179541376201918 2147483648 3407852393088173708 v} :=
  ⟨0, certify 48076088562799171875 27466179541376201918 2147483648 3407852393088173708 0 (by decide +kernel)⟩

private def data124_15_s2 : {v : ℕ // Piece 48076088562799171875 3407852393088173708 2147483648 7135702683407601698 v} :=
  ⟨0, certify 48076088562799171875 3407852393088173708 2147483648 7135702683407601698 0 (by decide +kernel)⟩

private def data124_15_s3 : {v : ℕ // Piece 48076088562799171875 7135702683407601698 1150948409 13687865028123455251 v} :=
  ⟨0, certify 48076088562799171875 7135702683407601698 1150948409 13687865028123455251 0 (by decide +kernel)⟩

private def data124_15 : Record := (48076088562799171875, 29116624625789042828, 7593399353, 13687865028123455251, 1)

private def data124_15_cert : {o : Record // Valid o} :=
  ⟨data124_15, finish data124_15 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_15_s0.property data124_15_s1.property) data124_15_s2.property) data124_15_s3.property) (by decide +kernel)⟩

private def data124_16_s0 : {v : ℕ // Piece 48076088562799171875 39783929962688222276 2147483648 40882894177008140306 v} :=
  ⟨1, certify 48076088562799171875 39783929962688222276 2147483648 40882894177008140306 1 (by decide +kernel)⟩

private def data124_16_s1 : {v : ℕ // Piece 48076088562799171875 40882894177008140306 2147483648 8397845482257185486 v} :=
  ⟨0, certify 48076088562799171875 40882894177008140306 2147483648 8397845482257185486 0 (by decide +kernel)⟩

private def data124_16_s2 : {v : ℕ // Piece 48076088562799171875 8397845482257185486 2147483648 46331422217893072316 v} :=
  ⟨0, certify 48076088562799171875 8397845482257185486 2147483648 46331422217893072316 0 (by decide +kernel)⟩

private def data124_16_s3 : {v : ℕ // Piece 48076088562799171875 46331422217893072316 1150948409 42515209888364920042 v} :=
  ⟨1, certify 48076088562799171875 46331422217893072316 1150948409 42515209888364920042 1 (by decide +kernel)⟩

private def data124_16 : Record := (48076088562799171875, 39783929962688222276, 7593399353, 42515209888364920042, 0)

private def data124_16_cert : {o : Record // Valid o} :=
  ⟨data124_16, finish data124_16 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_16_s0.property data124_16_s1.property) data124_16_s2.property) data124_16_s3.property) (by decide +kernel)⟩

private def data124_17_s0 : {v : ℕ // Piece 48076088562799171875 35850797597177814132 2147483648 44941739380042030092 v} :=
  ⟨1, certify 48076088562799171875 35850797597177814132 2147483648 44941739380042030092 1 (by decide +kernel)⟩

private def data124_17_s1 : {v : ℕ // Piece 48076088562799171875 44941739380042030092 2147483648 29950850795145750477 v} :=
  ⟨0, certify 48076088562799171875 44941739380042030092 2147483648 29950850795145750477 0 (by decide +kernel)⟩

private def data124_17_s2 : {v : ℕ // Piece 48076088562799171875 29950850795145750477 2147483648 9673550547368829912 v} :=
  ⟨0, certify 48076088562799171875 29950850795145750477 2147483648 9673550547368829912 0 (by decide +kernel)⟩

private def data124_17_s3 : {v : ℕ // Piece 48076088562799171875 9673550547368829912 1150948409 14962822061180821569 v} :=
  ⟨1, certify 48076088562799171875 9673550547368829912 1150948409 14962822061180821569 1 (by decide +kernel)⟩

private def data124_17 : Record := (48076088562799171875, 35850797597177814132, 7593399353, 14962822061180821569, 0)

private def data124_17_cert : {o : Record // Valid o} :=
  ⟨data124_17, finish data124_17 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_17_s0.property data124_17_s1.property) data124_17_s2.property) data124_17_s3.property) (by decide +kernel)⟩

private def data124_18_s0 : {v : ℕ // Piece 48076088562799171875 44055226824410068749 2147483648 41594970317700750219 v} :=
  ⟨0, certify 48076088562799171875 44055226824410068749 2147483648 41594970317700750219 0 (by decide +kernel)⟩

private def data124_18_s1 : {v : ℕ // Piece 48076088562799171875 41594970317700750219 2147483648 13066344098697383289 v} :=
  ⟨0, certify 48076088562799171875 41594970317700750219 2147483648 13066344098697383289 0 (by decide +kernel)⟩

private def data124_18_s2 : {v : ℕ // Piece 48076088562799171875 13066344098697383289 2147483648 31772884760721490959 v} :=
  ⟨1, certify 48076088562799171875 13066344098697383289 2147483648 31772884760721490959 1 (by decide +kernel)⟩

private def data124_18_s3 : {v : ℕ // Piece 48076088562799171875 31772884760721490959 1150948409 15995657341946176758 v} :=
  ⟨0, certify 48076088562799171875 31772884760721490959 1150948409 15995657341946176758 0 (by decide +kernel)⟩

private def data124_18 : Record := (48076088562799171875, 44055226824410068749, 7593399353, 15995657341946176758, 1)

private def data124_18_cert : {o : Record // Valid o} :=
  ⟨data124_18, finish data124_18 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_18_s0.property data124_18_s1.property) data124_18_s2.property) data124_18_s3.property) (by decide +kernel)⟩

private def data124_19_s0 : {v : ℕ // Piece 48076088562799171875 20890569567432806793 2147483648 12121958702241049833 v} :=
  ⟨0, certify 48076088562799171875 20890569567432806793 2147483648 12121958702241049833 0 (by decide +kernel)⟩

private def data124_19_s1 : {v : ℕ // Piece 48076088562799171875 12121958702241049833 2147483648 21312405448802183448 v} :=
  ⟨1, certify 48076088562799171875 12121958702241049833 2147483648 21312405448802183448 1 (by decide +kernel)⟩

private def data124_19_s2 : {v : ℕ // Piece 48076088562799171875 21312405448802183448 2147483648 26780477519743374888 v} :=
  ⟨1, certify 48076088562799171875 21312405448802183448 2147483648 26780477519743374888 1 (by decide +kernel)⟩

private def data124_19_s3 : {v : ℕ // Piece 48076088562799171875 26780477519743374888 1150948409 4573365780251982906 v} :=
  ⟨0, certify 48076088562799171875 26780477519743374888 1150948409 4573365780251982906 0 (by decide +kernel)⟩

private def data124_19 : Record := (48076088562799171875, 20890569567432806793, 7593399353, 4573365780251982906, 0)

private def data124_19_cert : {o : Record // Valid o} :=
  ⟨data124_19, finish data124_19 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_19_s0.property data124_19_s1.property) data124_19_s2.property) data124_19_s3.property) (by decide +kernel)⟩

private def data124_20_s0 : {v : ℕ // Piece 48076088562799171875 9361163490347684025 2147483648 28914469856143464150 v} :=
  ⟨1, certify 48076088562799171875 9361163490347684025 2147483648 28914469856143464150 1 (by decide +kernel)⟩

private def data124_20_s1 : {v : ℕ // Piece 48076088562799171875 28914469856143464150 2147483648 9732228666160194900 v} :=
  ⟨0, certify 48076088562799171875 28914469856143464150 2147483648 9732228666160194900 0 (by decide +kernel)⟩

private def data124_20_s2 : {v : ℕ // Piece 48076088562799171875 9732228666160194900 2147483648 40211338450755816900 v} :=
  ⟨0, certify 48076088562799171875 9732228666160194900 2147483648 40211338450755816900 0 (by decide +kernel)⟩

private def data124_20_s3 : {v : ℕ // Piece 48076088562799171875 40211338450755816900 1150948409 43299550846173249675 v} :=
  ⟨0, certify 48076088562799171875 40211338450755816900 1150948409 43299550846173249675 0 (by decide +kernel)⟩

private def data124_20 : Record := (48076088562799171875, 9361163490347684025, 7593399353, 43299550846173249675, 1)

private def data124_20_cert : {o : Record // Valid o} :=
  ⟨data124_20, finish data124_20 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_20_s0.property data124_20_s1.property) data124_20_s2.property) data124_20_s3.property) (by decide +kernel)⟩

private def data124_21_s0 : {v : ℕ // Piece 48076088562799171875 33682546706710549500 2147483648 11583554026181612625 v} :=
  ⟨0, certify 48076088562799171875 33682546706710549500 2147483648 11583554026181612625 0 (by decide +kernel)⟩

private def data124_21_s1 : {v : ℕ // Piece 48076088562799171875 11583554026181612625 2147483648 44791784398307710125 v} :=
  ⟨0, certify 48076088562799171875 11583554026181612625 2147483648 44791784398307710125 0 (by decide +kernel)⟩

private def data124_21_s2 : {v : ℕ // Piece 48076088562799171875 44791784398307710125 2147483648 19171442218365482625 v} :=
  ⟨1, certify 48076088562799171875 44791784398307710125 2147483648 19171442218365482625 1 (by decide +kernel)⟩

private def data124_21_s3 : {v : ℕ // Piece 48076088562799171875 19171442218365482625 1150948409 36834045067140916500 v} :=
  ⟨1, certify 48076088562799171875 19171442218365482625 1150948409 36834045067140916500 1 (by decide +kernel)⟩

private def data124_21 : Record := (48076088562799171875, 33682546706710549500, 7593399353, 36834045067140916500, 0)

private def data124_21_cert : {o : Record // Valid o} :=
  ⟨data124_21, finish data124_21 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_21_s0.property data124_21_s1.property) data124_21_s2.property) data124_21_s3.property) (by decide +kernel)⟩

private def data124_22_s0 : {v : ℕ // Piece 48076088562799171875 2096680352762244375 2147483648 42921500292548403750 v} :=
  ⟨1, certify 48076088562799171875 2096680352762244375 2147483648 42921500292548403750 1 (by decide +kernel)⟩

private def data124_22_s1 : {v : ℕ // Piece 48076088562799171875 42921500292548403750 2147483648 38498261919373344375 v} :=
  ⟨1, certify 48076088562799171875 42921500292548403750 2147483648 38498261919373344375 1 (by decide +kernel)⟩

private def data124_22_s2 : {v : ℕ // Piece 48076088562799171875 38498261919373344375 2147483648 44364449131357831875 v} :=
  ⟨0, certify 48076088562799171875 38498261919373344375 2147483648 44364449131357831875 0 (by decide +kernel)⟩

private def data124_22_s3 : {v : ℕ // Piece 48076088562799171875 44364449131357831875 1150948409 38238227819916232500 v} :=
  ⟨1, certify 48076088562799171875 44364449131357831875 1150948409 38238227819916232500 1 (by decide +kernel)⟩

private def data124_22 : Record := (48076088562799171875, 2096680352762244375, 7593399353, 38238227819916232500, 1)

private def data124_22_cert : {o : Record // Valid o} :=
  ⟨data124_22, finish data124_22 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_22_s0.property data124_22_s1.property) data124_22_s2.property) data124_22_s3.property) (by decide +kernel)⟩

private def data124_23_s0 : {v : ℕ // Piece 48076088562799171875 19808546535941191875 2147483648 23887188178338870000 v} :=
  ⟨0, certify 48076088562799171875 19808546535941191875 2147483648 23887188178338870000 0 (by decide +kernel)⟩

private def data124_23_s1 : {v : ℕ // Piece 48076088562799171875 23887188178338870000 2147483648 9313061805806220000 v} :=
  ⟨1, certify 48076088562799171875 23887188178338870000 2147483648 9313061805806220000 1 (by decide +kernel)⟩

private def data124_23_s2 : {v : ℕ // Piece 48076088562799171875 9313061805806220000 2147483648 42632667850141648125 v} :=
  ⟨0, certify 48076088562799171875 9313061805806220000 2147483648 42632667850141648125 0 (by decide +kernel)⟩

private def data124_23_s3 : {v : ℕ // Piece 48076088562799171875 42632667850141648125 1150948409 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 42632667850141648125 1150948409 9868706842348777500 1 (by decide +kernel)⟩

private def data124_23 : Record := (48076088562799171875, 19808546535941191875, 7593399353, 9868706842348777500, 0)

private def data124_23_cert : {o : Record // Valid o} :=
  ⟨data124_23, finish data124_23 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_23_s0.property data124_23_s1.property) data124_23_s2.property) data124_23_s3.property) (by decide +kernel)⟩

private def data124_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data124_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data124_24_s2 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data124_24_s3 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 1150948409 36981606586768593750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 1150948409 36981606586768593750 1 (by decide +kernel)⟩

private def data124_24 : Record := (48076088562799171875, 22188963952061156250, 7593399353, 36981606586768593750, 1)

private def data124_24_cert : {o : Record // Valid o} :=
  ⟨data124_24, finish data124_24 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data124_24_s0.property data124_24_s1.property) data124_24_s2.property) data124_24_s3.property) (by decide +kernel)⟩


private def runs124 : List Record := [data124_0, data124_1, data124_2, data124_3, data124_4, data124_5, data124_6, data124_7, data124_8, data124_9, data124_10, data124_11, data124_12, data124_13, data124_14, data124_15, data124_16, data124_17, data124_18, data124_19, data124_20, data124_21, data124_22, data124_23, data124_24]

private lemma cert124 : ∀ o ∈ runs124, Valid o :=
  valid_cons (o := data124_0) data124_0_cert.property (
    valid_cons (o := data124_1) data124_1_cert.property (
    valid_cons (o := data124_2) data124_2_cert.property (
    valid_cons (o := data124_3) data124_3_cert.property (
    valid_cons (o := data124_4) data124_4_cert.property (
    valid_cons (o := data124_5) data124_5_cert.property (
    valid_cons (o := data124_6) data124_6_cert.property (
    valid_cons (o := data124_7) data124_7_cert.property (
    valid_cons (o := data124_8) data124_8_cert.property (
    valid_cons (o := data124_9) data124_9_cert.property (
    valid_cons (o := data124_10) data124_10_cert.property (
    valid_cons (o := data124_11) data124_11_cert.property (
    valid_cons (o := data124_12) data124_12_cert.property (
    valid_cons (o := data124_13) data124_13_cert.property (
    valid_cons (o := data124_14) data124_14_cert.property (
    valid_cons (o := data124_15) data124_15_cert.property (
    valid_cons (o := data124_16) data124_16_cert.property (
    valid_cons (o := data124_17) data124_17_cert.property (
    valid_cons (o := data124_18) data124_18_cert.property (
    valid_cons (o := data124_19) data124_19_cert.property (
    valid_cons (o := data124_20) data124_20_cert.property (
    valid_cons (o := data124_21) data124_21_cert.property (
    valid_cons (o := data124_22) data124_22_cert.property (
    valid_cons (o := data124_23) data124_23_cert.property (
    valid_cons (o := data124_24) data124_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row124 : Covered 124 :=
  col26 124 (by decide) runs124 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert124 (by decide +kernel)

private def data140_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data140_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data140_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data140_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2130724409 1333708988799374492 v} :=
  ⟨1, certify 3698160658676859375 116600054547687166 2130724409 1333708988799374492 1 (by decide +kernel)⟩

private def data140_0 : Record := (3698160658676859375, 1, 8573175353, 1333708988799374492, 1)

private def data140_0_cert : {o : Record // Valid o} :=
  ⟨data140_0, finish data140_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_0_s0.property data140_0_s1.property) data140_0_s2.property) data140_0_s3.property) (by decide +kernel)⟩

private def data140_1_s0 : {v : ℕ // Piece 3698160658676859375 938701053798682907 2147483648 1919747964840362117 v} :=
  ⟨1, certify 3698160658676859375 938701053798682907 2147483648 1919747964840362117 1 (by decide +kernel)⟩

private def data140_1_s1 : {v : ℕ // Piece 3698160658676859375 1919747964840362117 2147483648 2896183874908052627 v} :=
  ⟨0, certify 3698160658676859375 1919747964840362117 2147483648 2896183874908052627 0 (by decide +kernel)⟩

private def data140_1_s2 : {v : ℕ // Piece 3698160658676859375 2896183874908052627 2147483648 851423054727768437 v} :=
  ⟨1, certify 3698160658676859375 2896183874908052627 2147483648 851423054727768437 1 (by decide +kernel)⟩

private def data140_1_s3 : {v : ℕ // Piece 3698160658676859375 851423054727768437 2130724409 2738757840577786369 v} :=
  ⟨0, certify 3698160658676859375 851423054727768437 2130724409 2738757840577786369 0 (by decide +kernel)⟩

private def data140_1 : Record := (3698160658676859375, 938701053798682907, 8573175353, 2738757840577786369, 0)

private def data140_1_cert : {o : Record // Valid o} :=
  ⟨data140_1, finish data140_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_1_s0.property data140_1_s1.property) data140_1_s2.property) data140_1_s3.property) (by decide +kernel)⟩

private def data140_2_s0 : {v : ℕ // Piece 3698160658676859375 3489278899679807174 2147483648 3244669671617988269 v} :=
  ⟨0, certify 3698160658676859375 3489278899679807174 2147483648 3244669671617988269 0 (by decide +kernel)⟩

private def data140_2_s1 : {v : ℕ // Piece 3698160658676859375 3244669671617988269 2147483648 1629897100808422214 v} :=
  ⟨0, certify 3698160658676859375 3244669671617988269 2147483648 1629897100808422214 0 (by decide +kernel)⟩

private def data140_2_s2 : {v : ℕ // Piece 3698160658676859375 1629897100808422214 2147483648 1757266345474982009 v} :=
  ⟨0, certify 3698160658676859375 1629897100808422214 2147483648 1757266345474982009 0 (by decide +kernel)⟩

private def data140_2_s3 : {v : ℕ // Piece 3698160658676859375 1757266345474982009 2130724409 144825650676221233 v} :=
  ⟨1, certify 3698160658676859375 1757266345474982009 2130724409 144825650676221233 1 (by decide +kernel)⟩

private def data140_2 : Record := (3698160658676859375, 3489278899679807174, 8573175353, 144825650676221233, 1)

private def data140_2_cert : {o : Record // Valid o} :=
  ⟨data140_2, finish data140_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_2_s0.property data140_2_s1.property) data140_2_s2.property) data140_2_s3.property) (by decide +kernel)⟩

private def data140_3_s0 : {v : ℕ // Piece 3698160658676859375 780056491154210143 2147483648 1493160280634434933 v} :=
  ⟨1, certify 3698160658676859375 780056491154210143 2147483648 1493160280634434933 1 (by decide +kernel)⟩

private def data140_3_s1 : {v : ℕ // Piece 3698160658676859375 1493160280634434933 2147483648 2401551111970065298 v} :=
  ⟨1, certify 3698160658676859375 1493160280634434933 2147483648 2401551111970065298 1 (by decide +kernel)⟩

private def data140_3_s2 : {v : ℕ // Piece 3698160658676859375 2401551111970065298 2147483648 98858472604859113 v} :=
  ⟨0, certify 3698160658676859375 2401551111970065298 2147483648 98858472604859113 0 (by decide +kernel)⟩

private def data140_3_s3 : {v : ℕ // Piece 3698160658676859375 98858472604859113 2130724409 2172869249918294231 v} :=
  ⟨1, certify 3698160658676859375 98858472604859113 2130724409 2172869249918294231 1 (by decide +kernel)⟩

private def data140_3 : Record := (3698160658676859375, 780056491154210143, 8573175353, 2172869249918294231, 1)

private def data140_3_cert : {o : Record // Valid o} :=
  ⟨data140_3, finish data140_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_3_s0.property data140_3_s1.property) data140_3_s2.property) data140_3_s3.property) (by decide +kernel)⟩

private def data140_4_s0 : {v : ℕ // Piece 3698160658676859375 189385486051619721 2147483648 1840035000280990476 v} :=
  ⟨1, certify 3698160658676859375 189385486051619721 2147483648 1840035000280990476 1 (by decide +kernel)⟩

private def data140_4_s1 : {v : ℕ // Piece 3698160658676859375 1840035000280990476 2147483648 3201844347981998256 v} :=
  ⟨1, certify 3698160658676859375 1840035000280990476 2147483648 3201844347981998256 1 (by decide +kernel)⟩

private def data140_4_s2 : {v : ℕ // Piece 3698160658676859375 3201844347981998256 2147483648 417573091978638186 v} :=
  ⟨1, certify 3698160658676859375 3201844347981998256 2147483648 417573091978638186 1 (by decide +kernel)⟩

private def data140_4_s3 : {v : ℕ // Piece 3698160658676859375 417573091978638186 2130724409 3061187564704244232 v} :=
  ⟨1, certify 3698160658676859375 417573091978638186 2130724409 3061187564704244232 1 (by decide +kernel)⟩

private def data140_4 : Record := (3698160658676859375, 189385486051619721, 8573175353, 3061187564704244232, 0)

private def data140_4_cert : {o : Record // Valid o} :=
  ⟨data140_4, finish data140_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_4_s0.property data140_4_s1.property) data140_4_s2.property) data140_4_s3.property) (by decide +kernel)⟩

private def data140_5_s0 : {v : ℕ // Piece 3698160658676859375 2104083276331210872 2147483648 2412641203828753407 v} :=
  ⟨0, certify 3698160658676859375 2104083276331210872 2147483648 2412641203828753407 0 (by decide +kernel)⟩

private def data140_5_s1 : {v : ℕ // Piece 3698160658676859375 2412641203828753407 2147483648 1517390711102703867 v} :=
  ⟨1, certify 3698160658676859375 2412641203828753407 2147483648 1517390711102703867 1 (by decide +kernel)⟩

private def data140_5_s2 : {v : ℕ // Piece 3698160658676859375 1517390711102703867 2147483648 200597110829021877 v} :=
  ⟨1, certify 3698160658676859375 1517390711102703867 2147483648 200597110829021877 1 (by decide +kernel)⟩

private def data140_5_s3 : {v : ℕ // Piece 3698160658676859375 200597110829021877 2130724409 225205869872455149 v} :=
  ⟨1, certify 3698160658676859375 200597110829021877 2130724409 225205869872455149 1 (by decide +kernel)⟩

private def data140_5 : Record := (3698160658676859375, 2104083276331210872, 8573175353, 225205869872455149, 1)

private def data140_5_cert : {o : Record // Valid o} :=
  ⟨data140_5, finish data140_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_5_s0.property data140_5_s1.property) data140_5_s2.property) data140_5_s3.property) (by decide +kernel)⟩

private def data140_6_s0 : {v : ℕ // Piece 3698160658676859375 563049250559630929 2147483648 1848224169775117174 v} :=
  ⟨1, certify 3698160658676859375 563049250559630929 2147483648 1848224169775117174 1 (by decide +kernel)⟩

private def data140_6_s1 : {v : ℕ // Piece 3698160658676859375 1848224169775117174 2147483648 3081169223675957644 v} :=
  ⟨1, certify 3698160658676859375 1848224169775117174 2147483648 3081169223675957644 1 (by decide +kernel)⟩

private def data140_6_s2 : {v : ℕ // Piece 3698160658676859375 3081169223675957644 2147483648 396114285287363464 v} :=
  ⟨1, certify 3698160658676859375 3081169223675957644 2147483648 396114285287363464 1 (by decide +kernel)⟩

private def data140_6_s3 : {v : ℕ // Piece 3698160658676859375 396114285287363464 2130724409 1942961639164347443 v} :=
  ⟨0, certify 3698160658676859375 396114285287363464 2130724409 1942961639164347443 0 (by decide +kernel)⟩

private def data140_6 : Record := (3698160658676859375, 563049250559630929, 8573175353, 1942961639164347443, 1)

private def data140_6_cert : {o : Record // Valid o} :=
  ⟨data140_6, finish data140_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_6_s0.property data140_6_s1.property) data140_6_s2.property) data140_6_s3.property) (by decide +kernel)⟩

private def data140_7_s0 : {v : ℕ // Piece 3698160658676859375 2144766397742457428 2147483648 92751309186654518 v} :=
  ⟨0, certify 3698160658676859375 2144766397742457428 2147483648 92751309186654518 0 (by decide +kernel)⟩

private def data140_7_s1 : {v : ℕ // Piece 3698160658676859375 92751309186654518 2147483648 3533675802966944933 v} :=
  ⟨0, certify 3698160658676859375 92751309186654518 2147483648 3533675802966944933 0 (by decide +kernel)⟩

private def data140_7_s2 : {v : ℕ // Piece 3698160658676859375 3533675802966944933 2147483648 2794221669700422173 v} :=
  ⟨0, certify 3698160658676859375 3533675802966944933 2147483648 2794221669700422173 0 (by decide +kernel)⟩

private def data140_7_s3 : {v : ℕ // Piece 3698160658676859375 2794221669700422173 2130724409 2853816002923923451 v} :=
  ⟨1, certify 3698160658676859375 2794221669700422173 2130724409 2853816002923923451 1 (by decide +kernel)⟩

private def data140_7 : Record := (3698160658676859375, 2144766397742457428, 8573175353, 2853816002923923451, 1)

private def data140_7_cert : {o : Record // Valid o} :=
  ⟨data140_7, finish data140_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_7_s0.property data140_7_s1.property) data140_7_s2.property) data140_7_s3.property) (by decide +kernel)⟩

private def data140_8_s0 : {v : ℕ // Piece 3698160658676859375 2713393123287050606 2147483648 3015704879712376661 v} :=
  ⟨0, certify 3698160658676859375 2713393123287050606 2147483648 3015704879712376661 0 (by decide +kernel)⟩

private def data140_8_s1 : {v : ℕ // Piece 3698160658676859375 3015704879712376661 2147483648 773727825972314366 v} :=
  ⟨0, certify 3698160658676859375 3015704879712376661 2147483648 773727825972314366 0 (by decide +kernel)⟩

private def data140_8_s2 : {v : ℕ // Piece 3698160658676859375 773727825972314366 2147483648 2956728145564160096 v} :=
  ⟨0, certify 3698160658676859375 773727825972314366 2147483648 2956728145564160096 0 (by decide +kernel)⟩

private def data140_8_s3 : {v : ℕ // Piece 3698160658676859375 2956728145564160096 2130724409 1696443154314823402 v} :=
  ⟨1, certify 3698160658676859375 2956728145564160096 2130724409 1696443154314823402 1 (by decide +kernel)⟩

private def data140_8 : Record := (3698160658676859375, 2713393123287050606, 8573175353, 1696443154314823402, 1)

private def data140_8_cert : {o : Record // Valid o} :=
  ⟨data140_8, finish data140_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_8_s0.property data140_8_s1.property) data140_8_s2.property) data140_8_s3.property) (by decide +kernel)⟩

private def data140_9_s0 : {v : ℕ // Piece 3698160658676859375 1973798422307243317 2147483648 1885991185930413577 v} :=
  ⟨0, certify 3698160658676859375 1973798422307243317 2147483648 1885991185930413577 0 (by decide +kernel)⟩

private def data140_9_s1 : {v : ℕ // Piece 3698160658676859375 1885991185930413577 2147483648 538080103699439137 v} :=
  ⟨1, certify 3698160658676859375 1885991185930413577 2147483648 538080103699439137 1 (by decide +kernel)⟩

private def data140_9_s2 : {v : ℕ // Piece 3698160658676859375 538080103699439137 2147483648 2771449217251653997 v} :=
  ⟨0, certify 3698160658676859375 538080103699439137 2147483648 2771449217251653997 0 (by decide +kernel)⟩

private def data140_9_s3 : {v : ℕ // Piece 3698160658676859375 2771449217251653997 2130724409 3076108702416348089 v} :=
  ⟨0, certify 3698160658676859375 2771449217251653997 2130724409 3076108702416348089 0 (by decide +kernel)⟩

private def data140_9 : Record := (3698160658676859375, 1973798422307243317, 8573175353, 3076108702416348089, 1)

private def data140_9_cert : {o : Record // Valid o} :=
  ⟨data140_9, finish data140_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_9_s0.property data140_9_s1.property) data140_9_s2.property) data140_9_s3.property) (by decide +kernel)⟩

private def data140_10_s0 : {v : ℕ // Piece 3698160658676859375 390341403109629294 2147483648 1381210860464818989 v} :=
  ⟨1, certify 3698160658676859375 390341403109629294 2147483648 1381210860464818989 1 (by decide +kernel)⟩

private def data140_10_s1 : {v : ℕ // Piece 3698160658676859375 1381210860464818989 2147483648 1909366979649182034 v} :=
  ⟨0, certify 3698160658676859375 1381210860464818989 2147483648 1909366979649182034 0 (by decide +kernel)⟩

private def data140_10_s2 : {v : ℕ // Piece 3698160658676859375 1909366979649182034 2147483648 1490377820224581429 v} :=
  ⟨0, certify 3698160658676859375 1909366979649182034 2147483648 1490377820224581429 0 (by decide +kernel)⟩

private def data140_10_s3 : {v : ℕ // Piece 3698160658676859375 1490377820224581429 2130724409 1511268664305131148 v} :=
  ⟨0, certify 3698160658676859375 1490377820224581429 2130724409 1511268664305131148 0 (by decide +kernel)⟩

private def data140_10 : Record := (3698160658676859375, 390341403109629294, 8573175353, 1511268664305131148, 1)

private def data140_10_cert : {o : Record // Valid o} :=
  ⟨data140_10, finish data140_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_10_s0.property data140_10_s1.property) data140_10_s2.property) data140_10_s3.property) (by decide +kernel)⟩

private def data140_11_s0 : {v : ℕ // Piece 3698160658676859375 2173557647995257108 2147483648 1874142173127712098 v} :=
  ⟨0, certify 3698160658676859375 2173557647995257108 2147483648 1874142173127712098 0 (by decide +kernel)⟩

private def data140_11_s1 : {v : ℕ // Piece 3698160658676859375 1874142173127712098 2147483648 2884846439875803663 v} :=
  ⟨1, certify 3698160658676859375 1874142173127712098 2147483648 2884846439875803663 1 (by decide +kernel)⟩

private def data140_11_s2 : {v : ℕ // Piece 3698160658676859375 2884846439875803663 2147483648 467819921416532178 v} :=
  ⟨1, certify 3698160658676859375 2884846439875803663 2147483648 467819921416532178 1 (by decide +kernel)⟩

private def data140_11_s3 : {v : ℕ // Piece 3698160658676859375 467819921416532178 2130724409 2092342649412529761 v} :=
  ⟨1, certify 3698160658676859375 467819921416532178 2130724409 2092342649412529761 1 (by decide +kernel)⟩

private def data140_11 : Record := (3698160658676859375, 2173557647995257108, 8573175353, 2092342649412529761, 1)

private def data140_11_cert : {o : Record // Valid o} :=
  ⟨data140_11, finish data140_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_11_s0.property data140_11_s1.property) data140_11_s2.property) data140_11_s3.property) (by decide +kernel)⟩

private def data140_12_s0 : {v : ℕ // Piece 3698160658676859375 3152388813912092221 2147483648 635702793335778601 v} :=
  ⟨1, certify 3698160658676859375 3152388813912092221 2147483648 635702793335778601 1 (by decide +kernel)⟩

private def data140_12_s1 : {v : ℕ // Piece 3698160658676859375 635702793335778601 2147483648 1208556455689852006 v} :=
  ⟨0, certify 3698160658676859375 635702793335778601 2147483648 1208556455689852006 0 (by decide +kernel)⟩

private def data140_12_s2 : {v : ℕ // Piece 3698160658676859375 1208556455689852006 2147483648 834847452330963811 v} :=
  ⟨0, certify 3698160658676859375 1208556455689852006 2147483648 834847452330963811 0 (by decide +kernel)⟩

private def data140_12_s3 : {v : ℕ // Piece 3698160658676859375 834847452330963811 2130724409 2850241684080354857 v} :=
  ⟨0, certify 3698160658676859375 834847452330963811 2130724409 2850241684080354857 0 (by decide +kernel)⟩

private def data140_12 : Record := (3698160658676859375, 3152388813912092221, 8573175353, 2850241684080354857, 1)

private def data140_12_cert : {o : Record // Valid o} :=
  ⟨data140_12, finish data140_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_12_s0.property data140_12_s1.property) data140_12_s2.property) data140_12_s3.property) (by decide +kernel)⟩

private def data140_13_s0 : {v : ℕ // Piece 3698160658676859375 677876141271456122 2147483648 1996559552564262407 v} :=
  ⟨0, certify 3698160658676859375 677876141271456122 2147483648 1996559552564262407 0 (by decide +kernel)⟩

private def data140_13_s1 : {v : ℕ // Piece 3698160658676859375 1996559552564262407 2147483648 837061631231545367 v} :=
  ⟨0, certify 3698160658676859375 1996559552564262407 2147483648 837061631231545367 0 (by decide +kernel)⟩

private def data140_13_s2 : {v : ℕ // Piece 3698160658676859375 837061631231545367 2147483648 2388404495227280252 v} :=
  ⟨0, certify 3698160658676859375 837061631231545367 2147483648 2388404495227280252 0 (by decide +kernel)⟩

private def data140_13_s3 : {v : ℕ // Piece 3698160658676859375 2388404495227280252 2130724409 1111556174048993149 v} :=
  ⟨1, certify 3698160658676859375 2388404495227280252 2130724409 1111556174048993149 1 (by decide +kernel)⟩

private def data140_13 : Record := (3698160658676859375, 677876141271456122, 8573175353, 1111556174048993149, 1)

private def data140_13_cert : {o : Record // Valid o} :=
  ⟨data140_13, finish data140_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_13_s0.property data140_13_s1.property) data140_13_s2.property) data140_13_s3.property) (by decide +kernel)⟩

private def data140_14_s0 : {v : ℕ // Piece 3698160658676859375 2375594473379693054 2147483648 1267927786537777424 v} :=
  ⟨1, certify 3698160658676859375 2375594473379693054 2147483648 1267927786537777424 1 (by decide +kernel)⟩

private def data140_14_s1 : {v : ℕ // Piece 3698160658676859375 1267927786537777424 2147483648 2179048527964112894 v} :=
  ⟨0, certify 3698160658676859375 1267927786537777424 2147483648 2179048527964112894 0 (by decide +kernel)⟩

private def data140_14_s2 : {v : ℕ // Piece 3698160658676859375 2179048527964112894 2147483648 34511424811941839 v} :=
  ⟨1, certify 3698160658676859375 2179048527964112894 2147483648 34511424811941839 1 (by decide +kernel)⟩

private def data140_14_s3 : {v : ℕ // Piece 3698160658676859375 34511424811941839 2130724409 1012112847758834818 v} :=
  ⟨1, certify 3698160658676859375 34511424811941839 2130724409 1012112847758834818 1 (by decide +kernel)⟩

private def data140_14 : Record := (3698160658676859375, 2375594473379693054, 8573175353, 1012112847758834818, 1)

private def data140_14_cert : {o : Record // Valid o} :=
  ⟨data140_14, finish data140_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_14_s0.property data140_14_s1.property) data140_14_s2.property) data140_14_s3.property) (by decide +kernel)⟩

private def data140_15_s0 : {v : ℕ // Piece 3698160658676859375 852491808198134803 2147483648 366891208443512518 v} :=
  ⟨1, certify 3698160658676859375 852491808198134803 2147483648 366891208443512518 1 (by decide +kernel)⟩

private def data140_15_s1 : {v : ℕ // Piece 3698160658676859375 366891208443512518 2147483648 2895416611300371058 v} :=
  ⟨0, certify 3698160658676859375 366891208443512518 2147483648 2895416611300371058 0 (by decide +kernel)⟩

private def data140_15_s2 : {v : ℕ // Piece 3698160658676859375 2895416611300371058 2147483648 3209603430433647673 v} :=
  ⟨0, certify 3698160658676859375 2895416611300371058 2147483648 3209603430433647673 0 (by decide +kernel)⟩

private def data140_15_s3 : {v : ℕ // Piece 3698160658676859375 3209603430433647673 2130724409 1841709965161785701 v} :=
  ⟨1, certify 3698160658676859375 3209603430433647673 2130724409 1841709965161785701 1 (by decide +kernel)⟩

private def data140_15 : Record := (3698160658676859375, 852491808198134803, 8573175353, 1841709965161785701, 0)

private def data140_15_cert : {o : Record // Valid o} :=
  ⟨data140_15, finish data140_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_15_s0.property data140_15_s1.property) data140_15_s2.property) data140_15_s3.property) (by decide +kernel)⟩

private def data140_16_s0 : {v : ℕ // Piece 3698160658676859375 2629472212628689851 2147483648 464146225677085131 v} :=
  ⟨1, certify 3698160658676859375 2629472212628689851 2147483648 464146225677085131 1 (by decide +kernel)⟩

private def data140_16_s1 : {v : ℕ // Piece 3698160658676859375 464146225677085131 2147483648 1674743464714221936 v} :=
  ⟨1, certify 3698160658676859375 464146225677085131 2147483648 1674743464714221936 1 (by decide +kernel)⟩

private def data140_16_s2 : {v : ℕ // Piece 3698160658676859375 1674743464714221936 2147483648 3557965155795371016 v} :=
  ⟨0, certify 3698160658676859375 1674743464714221936 2147483648 3557965155795371016 0 (by decide +kernel)⟩

private def data140_16_s3 : {v : ℕ // Piece 3698160658676859375 3557965155795371016 2130724409 3567169044298040067 v} :=
  ⟨0, certify 3698160658676859375 3557965155795371016 2130724409 3567169044298040067 0 (by decide +kernel)⟩

private def data140_16 : Record := (3698160658676859375, 2629472212628689851, 8573175353, 3567169044298040067, 0)

private def data140_16_cert : {o : Record // Valid o} :=
  ⟨data140_16, finish data140_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_16_s0.property data140_16_s1.property) data140_16_s2.property) data140_16_s3.property) (by decide +kernel)⟩

private def data140_17_s0 : {v : ℕ // Piece 3698160658676859375 2760137526726166032 2147483648 2770756198807026492 v} :=
  ⟨1, certify 3698160658676859375 2760137526726166032 2147483648 2770756198807026492 1 (by decide +kernel)⟩

private def data140_17_s1 : {v : ℕ // Piece 3698160658676859375 2770756198807026492 2147483648 2051872077883023252 v} :=
  ⟨1, certify 3698160658676859375 2770756198807026492 2147483648 2051872077883023252 1 (by decide +kernel)⟩

private def data140_17_s2 : {v : ℕ // Piece 3698160658676859375 2051872077883023252 2147483648 1999493215485279687 v} :=
  ⟨0, certify 3698160658676859375 2051872077883023252 2147483648 1999493215485279687 0 (by decide +kernel)⟩

private def data140_17_s3 : {v : ℕ // Piece 3698160658676859375 1999493215485279687 2130724409 1394407193672843244 v} :=
  ⟨1, certify 3698160658676859375 1999493215485279687 2130724409 1394407193672843244 1 (by decide +kernel)⟩

private def data140_17 : Record := (3698160658676859375, 2760137526726166032, 8573175353, 1394407193672843244, 1)

private def data140_17_cert : {o : Record // Valid o} :=
  ⟨data140_17, finish data140_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_17_s0.property data140_17_s1.property) data140_17_s2.property) data140_17_s3.property) (by decide +kernel)⟩

private def data140_18_s0 : {v : ℕ // Piece 3698160658676859375 2639898667116639549 2147483648 490213575770120019 v} :=
  ⟨0, certify 3698160658676859375 2639898667116639549 2147483648 490213575770120019 0 (by decide +kernel)⟩

private def data140_18_s1 : {v : ℕ // Piece 3698160658676859375 490213575770120019 2147483648 3321819905082443964 v} :=
  ⟨0, certify 3698160658676859375 490213575770120019 2147483648 3321819905082443964 0 (by decide +kernel)⟩

private def data140_18_s2 : {v : ℕ // Piece 3698160658676859375 3321819905082443964 2147483648 1604973833174953134 v} :=
  ⟨1, certify 3698160658676859375 3321819905082443964 2147483648 1604973833174953134 1 (by decide +kernel)⟩

private def data140_18_s3 : {v : ℕ // Piece 3698160658676859375 1604973833174953134 2130724409 2475543062099624733 v} :=
  ⟨0, certify 3698160658676859375 1604973833174953134 2130724409 2475543062099624733 0 (by decide +kernel)⟩

private def data140_18 : Record := (3698160658676859375, 2639898667116639549, 8573175353, 2475543062099624733, 1)

private def data140_18_cert : {o : Record // Valid o} :=
  ⟨data140_18, finish data140_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_18_s0.property data140_18_s1.property) data140_18_s2.property) data140_18_s3.property) (by decide +kernel)⟩

private def data140_19_s0 : {v : ℕ // Piece 3698160658676859375 3370830695509484268 2147483648 1976008353481870308 v} :=
  ⟨1, certify 3698160658676859375 3370830695509484268 2147483648 1976008353481870308 1 (by decide +kernel)⟩

private def data140_19_s1 : {v : ℕ // Piece 3698160658676859375 1976008353481870308 2147483648 2730359998879608798 v} :=
  ⟨0, certify 3698160658676859375 1976008353481870308 2147483648 2730359998879608798 0 (by decide +kernel)⟩

private def data140_19_s2 : {v : ℕ // Piece 3698160658676859375 2730359998879608798 2147483648 3462929453929270113 v} :=
  ⟨1, certify 3698160658676859375 2730359998879608798 2147483648 3462929453929270113 1 (by decide +kernel)⟩

private def data140_19_s3 : {v : ℕ // Piece 3698160658676859375 3462929453929270113 2130724409 1713852246015679356 v} :=
  ⟨1, certify 3698160658676859375 3462929453929270113 2130724409 1713852246015679356 1 (by decide +kernel)⟩

private def data140_19 : Record := (3698160658676859375, 3370830695509484268, 8573175353, 1713852246015679356, 1)

private def data140_19_cert : {o : Record // Valid o} :=
  ⟨data140_19, finish data140_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_19_s0.property data140_19_s1.property) data140_19_s2.property) data140_19_s3.property) (by decide +kernel)⟩

private def data140_20_s0 : {v : ℕ // Piece 3698160658676859375 160972434440759475 2147483648 956090459795003100 v} :=
  ⟨0, certify 3698160658676859375 160972434440759475 2147483648 956090459795003100 0 (by decide +kernel)⟩

private def data140_20_s1 : {v : ℕ // Piece 3698160658676859375 956090459795003100 2147483648 3558175742308149225 v} :=
  ⟨1, certify 3698160658676859375 956090459795003100 2147483648 3558175742308149225 1 (by decide +kernel)⟩

private def data140_20_s2 : {v : ℕ // Piece 3698160658676859375 3558175742308149225 2147483648 1521128479366585350 v} :=
  ⟨0, certify 3698160658676859375 3558175742308149225 2147483648 1521128479366585350 0 (by decide +kernel)⟩

private def data140_20_s3 : {v : ℕ // Piece 3698160658676859375 1521128479366585350 2130724409 351035527114389825 v} :=
  ⟨1, certify 3698160658676859375 1521128479366585350 2130724409 351035527114389825 1 (by decide +kernel)⟩

private def data140_20 : Record := (3698160658676859375, 160972434440759475, 8573175353, 351035527114389825, 0)

private def data140_20_cert : {o : Record // Valid o} :=
  ⟨data140_20, finish data140_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_20_s0.property data140_20_s1.property) data140_20_s2.property) data140_20_s3.property) (by decide +kernel)⟩

private def data140_21_s0 : {v : ℕ // Piece 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 v} :=
  ⟨0, certify 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 0 (by decide +kernel)⟩

private def data140_21_s1 : {v : ℕ // Piece 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 v} :=
  ⟨1, certify 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 1 (by decide +kernel)⟩

private def data140_21_s2 : {v : ℕ // Piece 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 v} :=
  ⟨1, certify 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 1 (by decide +kernel)⟩

private def data140_21_s3 : {v : ℕ // Piece 3698160658676859375 1662510849526303875 2130724409 3380739004220240250 v} :=
  ⟨1, certify 3698160658676859375 1662510849526303875 2130724409 3380739004220240250 1 (by decide +kernel)⟩

private def data140_21 : Record := (3698160658676859375, 1727575721878442625, 8573175353, 3380739004220240250, 1)

private def data140_21_cert : {o : Record // Valid o} :=
  ⟨data140_21, finish data140_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_21_s0.property data140_21_s1.property) data140_21_s2.property) data140_21_s3.property) (by decide +kernel)⟩

private def data140_22_s0 : {v : ℕ // Piece 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 v} :=
  ⟨0, certify 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 0 (by decide +kernel)⟩

private def data140_22_s1 : {v : ℕ // Piece 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 v} :=
  ⟨1, certify 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 1 (by decide +kernel)⟩

private def data140_22_s2 : {v : ℕ // Piece 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 v} :=
  ⟨1, certify 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 1 (by decide +kernel)⟩

private def data140_22_s3 : {v : ℕ // Piece 3698160658676859375 2682062459773475625 2130724409 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 2682062459773475625 2130724409 1682138752218973125 1 (by decide +kernel)⟩

private def data140_22 : Record := (3698160658676859375, 2428338019325872500, 8573175353, 1682138752218973125, 1)

private def data140_22_cert : {o : Record // Valid o} :=
  ⟨data140_22, finish data140_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_22_s0.property data140_22_s1.property) data140_22_s2.property) data140_22_s3.property) (by decide +kernel)⟩

private def data140_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data140_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data140_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data140_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2130724409 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 2130724409 147926426347074375 1 (by decide +kernel)⟩

private def data140_23 : Record := (3698160658676859375, 443779279041223125, 8573175353, 147926426347074375, 0)

private def data140_23_cert : {o : Record // Valid o} :=
  ⟨data140_23, finish data140_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data140_23_s0.property data140_23_s1.property) data140_23_s2.property) data140_23_s3.property) (by decide +kernel)⟩


private def runs140 : List Record := [data140_0, data140_1, data140_2, data140_3, data140_4, data140_5, data140_6, data140_7, data140_8, data140_9, data140_10, data140_11, data140_12, data140_13, data140_14, data140_15, data140_16, data140_17, data140_18, data140_19, data140_20, data140_21, data140_22, data140_23]

private lemma cert140 : ∀ o ∈ runs140, Valid o :=
  valid_cons (o := data140_0) data140_0_cert.property (
    valid_cons (o := data140_1) data140_1_cert.property (
    valid_cons (o := data140_2) data140_2_cert.property (
    valid_cons (o := data140_3) data140_3_cert.property (
    valid_cons (o := data140_4) data140_4_cert.property (
    valid_cons (o := data140_5) data140_5_cert.property (
    valid_cons (o := data140_6) data140_6_cert.property (
    valid_cons (o := data140_7) data140_7_cert.property (
    valid_cons (o := data140_8) data140_8_cert.property (
    valid_cons (o := data140_9) data140_9_cert.property (
    valid_cons (o := data140_10) data140_10_cert.property (
    valid_cons (o := data140_11) data140_11_cert.property (
    valid_cons (o := data140_12) data140_12_cert.property (
    valid_cons (o := data140_13) data140_13_cert.property (
    valid_cons (o := data140_14) data140_14_cert.property (
    valid_cons (o := data140_15) data140_15_cert.property (
    valid_cons (o := data140_16) data140_16_cert.property (
    valid_cons (o := data140_17) data140_17_cert.property (
    valid_cons (o := data140_18) data140_18_cert.property (
    valid_cons (o := data140_19) data140_19_cert.property (
    valid_cons (o := data140_20) data140_20_cert.property (
    valid_cons (o := data140_21) data140_21_cert.property (
    valid_cons (o := data140_22) data140_22_cert.property (
    valid_cons (o := data140_23) data140_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row140 : Covered 140 :=
  col25 140 (by decide) runs140 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert140 (by decide +kernel)

private def data184_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data184_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data184_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data184_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data184_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 2147483648 560503442965931026 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 2147483648 560503442965931026 0 (by decide +kernel)⟩

private def data184_0_s5 : {v : ℕ // Piece 3698160658676859375 560503442965931026 530141113 1782184344867488867 v} :=
  ⟨0, certify 3698160658676859375 560503442965931026 530141113 1782184344867488867 0 (by decide +kernel)⟩

private def data184_0 : Record := (3698160658676859375, 1, 11267559353, 1782184344867488867, 0)

private def data184_0_cert : {o : Record // Valid o} :=
  ⟨data184_0, finish data184_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_0_s0.property data184_0_s1.property) data184_0_s2.property) data184_0_s3.property) data184_0_s4.property) data184_0_s5.property) (by decide +kernel)⟩

private def data184_1_s0 : {v : ℕ // Piece 3698160658676859375 3606072805072912907 2147483648 607194435824257742 v} :=
  ⟨1, certify 3698160658676859375 3606072805072912907 2147483648 607194435824257742 1 (by decide +kernel)⟩

private def data184_1_s1 : {v : ℕ // Piece 3698160658676859375 607194435824257742 2147483648 3415100386379535752 v} :=
  ⟨1, certify 3698160658676859375 607194435824257742 2147483648 3415100386379535752 1 (by decide +kernel)⟩

private def data184_1_s2 : {v : ℕ // Piece 3698160658676859375 3415100386379535752 2147483648 560266279060510937 v} :=
  ⟨1, certify 3698160658676859375 3415100386379535752 2147483648 560266279060510937 1 (by decide +kernel)⟩

private def data184_1_s3 : {v : ℕ // Piece 3698160658676859375 560266279060510937 2147483648 1846295736032914172 v} :=
  ⟨0, certify 3698160658676859375 560266279060510937 2147483648 1846295736032914172 0 (by decide +kernel)⟩

private def data184_1_s4 : {v : ℕ // Piece 3698160658676859375 1846295736032914172 2147483648 1553140821915855707 v} :=
  ⟨1, certify 3698160658676859375 1846295736032914172 2147483648 1553140821915855707 1 (by decide +kernel)⟩

private def data184_1_s5 : {v : ℕ // Piece 3698160658676859375 1553140821915855707 530141113 447072251454856369 v} :=
  ⟨1, certify 3698160658676859375 1553140821915855707 530141113 447072251454856369 1 (by decide +kernel)⟩

private def data184_1 : Record := (3698160658676859375, 3606072805072912907, 11267559353, 447072251454856369, 1)

private def data184_1_cert : {o : Record // Valid o} :=
  ⟨data184_1, finish data184_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_1_s0.property data184_1_s1.property) data184_1_s2.property) data184_1_s3.property) data184_1_s4.property) data184_1_s5.property) (by decide +kernel)⟩

private def data184_2_s0 : {v : ℕ // Piece 3698160658676859375 2676857574027620924 2147483648 2361807190562433269 v} :=
  ⟨1, certify 3698160658676859375 2676857574027620924 2147483648 2361807190562433269 1 (by decide +kernel)⟩

private def data184_2_s1 : {v : ℕ // Piece 3698160658676859375 2361807190562433269 2147483648 1204902129874764089 v} :=
  ⟨1, certify 3698160658676859375 2361807190562433269 2147483648 1204902129874764089 1 (by decide +kernel)⟩

private def data184_2_s2 : {v : ℕ // Piece 3698160658676859375 1204902129874764089 2147483648 205212888087423884 v} :=
  ⟨1, certify 3698160658676859375 1204902129874764089 2147483648 205212888087423884 1 (by decide +kernel)⟩

private def data184_2_s3 : {v : ℕ // Piece 3698160658676859375 205212888087423884 2147483648 3280589367088850654 v} :=
  ⟨1, certify 3698160658676859375 205212888087423884 2147483648 3280589367088850654 1 (by decide +kernel)⟩

private def data184_2_s4 : {v : ℕ // Piece 3698160658676859375 3280589367088850654 2147483648 2497491097012997399 v} :=
  ⟨1, certify 3698160658676859375 3280589367088850654 2147483648 2497491097012997399 1 (by decide +kernel)⟩

private def data184_2_s5 : {v : ℕ // Piece 3698160658676859375 2497491097012997399 530141113 853933281736799983 v} :=
  ⟨1, certify 3698160658676859375 2497491097012997399 530141113 853933281736799983 1 (by decide +kernel)⟩

private def data184_2 : Record := (3698160658676859375, 2676857574027620924, 11267559353, 853933281736799983, 0)

private def data184_2_cert : {o : Record // Valid o} :=
  ⟨data184_2, finish data184_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_2_s0.property data184_2_s1.property) data184_2_s2.property) data184_2_s3.property) data184_2_s4.property) data184_2_s5.property) (by decide +kernel)⟩

private def data184_3_s0 : {v : ℕ // Piece 3698160658676859375 2228796253950160768 2147483648 2554473688711857433 v} :=
  ⟨1, certify 3698160658676859375 2228796253950160768 2147483648 2554473688711857433 1 (by decide +kernel)⟩

private def data184_3_s1 : {v : ℕ // Piece 3698160658676859375 2554473688711857433 2147483648 433894837702631548 v} :=
  ⟨0, certify 3698160658676859375 2554473688711857433 2147483648 433894837702631548 0 (by decide +kernel)⟩

private def data184_3_s2 : {v : ℕ // Piece 3698160658676859375 433894837702631548 2147483648 3026862498871553488 v} :=
  ⟨1, certify 3698160658676859375 433894837702631548 2147483648 3026862498871553488 1 (by decide +kernel)⟩

private def data184_3_s3 : {v : ℕ // Piece 3698160658676859375 3026862498871553488 2147483648 910310989290742378 v} :=
  ⟨1, certify 3698160658676859375 3026862498871553488 2147483648 910310989290742378 1 (by decide +kernel)⟩

private def data184_3_s4 : {v : ℕ // Piece 3698160658676859375 910310989290742378 2147483648 815439350111406718 v} :=
  ⟨0, certify 3698160658676859375 910310989290742378 2147483648 815439350111406718 0 (by decide +kernel)⟩

private def data184_3_s5 : {v : ℕ // Piece 3698160658676859375 815439350111406718 530141113 1355751847239216731 v} :=
  ⟨0, certify 3698160658676859375 815439350111406718 530141113 1355751847239216731 0 (by decide +kernel)⟩

private def data184_3 : Record := (3698160658676859375, 2228796253950160768, 11267559353, 1355751847239216731, 1)

private def data184_3_cert : {o : Record // Valid o} :=
  ⟨data184_3, finish data184_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_3_s0.property data184_3_s1.property) data184_3_s2.property) data184_3_s3.property) data184_3_s4.property) data184_3_s5.property) (by decide +kernel)⟩

private def data184_4_s0 : {v : ℕ // Piece 3698160658676859375 111900215107914096 2147483648 494608932076647351 v} :=
  ⟨0, certify 3698160658676859375 111900215107914096 2147483648 494608932076647351 0 (by decide +kernel)⟩

private def data184_4_s1 : {v : ℕ // Piece 3698160658676859375 494608932076647351 2147483648 2701712144618080131 v} :=
  ⟨1, certify 3698160658676859375 494608932076647351 2147483648 2701712144618080131 1 (by decide +kernel)⟩

private def data184_4_s2 : {v : ℕ // Piece 3698160658676859375 2701712144618080131 2147483648 1819352084505676311 v} :=
  ⟨1, certify 3698160658676859375 2701712144618080131 2147483648 1819352084505676311 1 (by decide +kernel)⟩

private def data184_4_s3 : {v : ℕ // Piece 3698160658676859375 1819352084505676311 2147483648 221541397428472266 v} :=
  ⟨0, certify 3698160658676859375 1819352084505676311 2147483648 221541397428472266 0 (by decide +kernel)⟩

private def data184_4_s4 : {v : ℕ // Piece 3698160658676859375 221541397428472266 2147483648 3638409865225798746 v} :=
  ⟨0, certify 3698160658676859375 221541397428472266 2147483648 3638409865225798746 0 (by decide +kernel)⟩

private def data184_4_s5 : {v : ℕ // Piece 3698160658676859375 3638409865225798746 530141113 595747125586337982 v} :=
  ⟨0, certify 3698160658676859375 3638409865225798746 530141113 595747125586337982 0 (by decide +kernel)⟩

private def data184_4 : Record := (3698160658676859375, 111900215107914096, 11267559353, 595747125586337982, 0)

private def data184_4_cert : {o : Record // Valid o} :=
  ⟨data184_4, finish data184_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_4_s0.property data184_4_s1.property) data184_4_s2.property) data184_4_s3.property) data184_4_s4.property) data184_4_s5.property) (by decide +kernel)⟩

private def data184_5_s0 : {v : ℕ // Piece 3698160658676859375 3336803495890163997 2147483648 3645361423387706532 v} :=
  ⟨1, certify 3698160658676859375 3336803495890163997 2147483648 3645361423387706532 1 (by decide +kernel)⟩

private def data184_5_s1 : {v : ℕ // Piece 3698160658676859375 3645361423387706532 2147483648 2750110930661656992 v} :=
  ⟨0, certify 3698160658676859375 3645361423387706532 2147483648 2750110930661656992 0 (by decide +kernel)⟩

private def data184_5_s2 : {v : ℕ // Piece 3698160658676859375 2750110930661656992 2147483648 1433317330387975002 v} :=
  ⟨0, certify 3698160658676859375 2750110930661656992 2147483648 1433317330387975002 0 (by decide +kernel)⟩

private def data184_5_s3 : {v : ℕ // Piece 3698160658676859375 1433317330387975002 2147483648 145755599085580812 v} :=
  ⟨1, certify 3698160658676859375 1433317330387975002 2147483648 145755599085580812 1 (by decide +kernel)⟩

private def data184_5_s4 : {v : ℕ // Piece 3698160658676859375 145755599085580812 2147483648 2077837454047267797 v} :=
  ⟨1, certify 3698160658676859375 145755599085580812 2147483648 2077837454047267797 1 (by decide +kernel)⟩

private def data184_5_s5 : {v : ℕ // Piece 3698160658676859375 2077837454047267797 530141113 2401837571836549524 v} :=
  ⟨0, certify 3698160658676859375 2077837454047267797 530141113 2401837571836549524 0 (by decide +kernel)⟩

private def data184_5 : Record := (3698160658676859375, 3336803495890163997, 11267559353, 2401837571836549524, 1)

private def data184_5_cert : {o : Record // Valid o} :=
  ⟨data184_5, finish data184_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_5_s0.property data184_5_s1.property) data184_5_s2.property) data184_5_s3.property) data184_5_s4.property) data184_5_s5.property) (by decide +kernel)⟩

private def data184_6_s0 : {v : ℕ // Piece 3698160658676859375 3479313084259097179 2147483648 1383312544112883424 v} :=
  ⟨0, certify 3698160658676859375 3479313084259097179 2147483648 1383312544112883424 0 (by decide +kernel)⟩

private def data184_6_s1 : {v : ℕ // Piece 3698160658676859375 1383312544112883424 2147483648 2404934131803617644 v} :=
  ⟨1, certify 3698160658676859375 1383312544112883424 2147483648 2404934131803617644 1 (by decide +kernel)⟩

private def data184_6_s2 : {v : ℕ // Piece 3698160658676859375 2404934131803617644 2147483648 1093481723780714089 v} :=
  ⟨1, certify 3698160658676859375 2404934131803617644 2147483648 1093481723780714089 1 (by decide +kernel)⟩

private def data184_6_s3 : {v : ℕ // Piece 3698160658676859375 1093481723780714089 2147483648 3088899296710514509 v} :=
  ⟨0, certify 3698160658676859375 1093481723780714089 2147483648 3088899296710514509 0 (by decide +kernel)⟩

private def data184_6_s4 : {v : ℕ // Piece 3698160658676859375 3088899296710514509 2147483648 3658002190592753779 v} :=
  ⟨0, certify 3698160658676859375 3088899296710514509 2147483648 3658002190592753779 0 (by decide +kernel)⟩

private def data184_6_s5 : {v : ℕ // Piece 3698160658676859375 3658002190592753779 530141113 3300127899935918693 v} :=
  ⟨0, certify 3698160658676859375 3658002190592753779 530141113 3300127899935918693 0 (by decide +kernel)⟩

private def data184_6 : Record := (3698160658676859375, 3479313084259097179, 11267559353, 3300127899935918693, 0)

private def data184_6_cert : {o : Record // Valid o} :=
  ⟨data184_6, finish data184_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_6_s0.property data184_6_s1.property) data184_6_s2.property) data184_6_s3.property) data184_6_s4.property) data184_6_s5.property) (by decide +kernel)⟩

private def data184_7_s0 : {v : ℕ // Piece 3698160658676859375 2762300526778656803 2147483648 2858740678025600768 v} :=
  ⟨1, certify 3698160658676859375 2762300526778656803 2147483648 2858740678025600768 1 (by decide +kernel)⟩

private def data184_7_s1 : {v : ℕ // Piece 3698160658676859375 2858740678025600768 2147483648 1580107759780184933 v} :=
  ⟨0, certify 3698160658676859375 2858740678025600768 2147483648 1580107759780184933 0 (by decide +kernel)⟩

private def data184_7_s2 : {v : ℕ // Piece 3698160658676859375 1580107759780184933 2147483648 1932491535265877798 v} :=
  ⟨1, certify 3698160658676859375 1580107759780184933 2147483648 1932491535265877798 1 (by decide +kernel)⟩

private def data184_7_s3 : {v : ℕ // Piece 3698160658676859375 1932491535265877798 2147483648 546262739595843488 v} :=
  ⟨0, certify 3698160658676859375 1932491535265877798 2147483648 546262739595843488 0 (by decide +kernel)⟩

private def data184_7_s4 : {v : ℕ // Piece 3698160658676859375 546262739595843488 2147483648 2325225109172966753 v} :=
  ⟨0, certify 3698160658676859375 546262739595843488 2147483648 2325225109172966753 0 (by decide +kernel)⟩

private def data184_7_s5 : {v : ℕ // Piece 3698160658676859375 2325225109172966753 530141113 139483481380780951 v} :=
  ⟨0, certify 3698160658676859375 2325225109172966753 530141113 139483481380780951 0 (by decide +kernel)⟩

private def data184_7 : Record := (3698160658676859375, 2762300526778656803, 11267559353, 139483481380780951, 0)

private def data184_7_cert : {o : Record // Valid o} :=
  ⟨data184_7, finish data184_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_7_s0.property data184_7_s1.property) data184_7_s2.property) data184_7_s3.property) data184_7_s4.property) data184_7_s5.property) (by decide +kernel)⟩

private def data184_8_s0 : {v : ℕ // Piece 3698160658676859375 1478324865214651856 2147483648 1181886800711343536 v} :=
  ⟨0, certify 3698160658676859375 1478324865214651856 2147483648 1181886800711343536 0 (by decide +kernel)⟩

private def data184_8_s1 : {v : ℕ // Piece 3698160658676859375 1181886800711343536 2147483648 982703253668974991 v} :=
  ⟨0, certify 3698160658676859375 1181886800711343536 2147483648 982703253668974991 0 (by decide +kernel)⟩

private def data184_8_s2 : {v : ℕ // Piece 3698160658676859375 982703253668974991 2147483648 982027755756389471 v} :=
  ⟨1, certify 3698160658676859375 982703253668974991 2147483648 982027755756389471 1 (by decide +kernel)⟩

private def data184_8_s3 : {v : ℕ // Piece 3698160658676859375 982027755756389471 2147483648 3569259317178790226 v} :=
  ⟨0, certify 3698160658676859375 982027755756389471 2147483648 3569259317178790226 0 (by decide +kernel)⟩

private def data184_8_s4 : {v : ℕ // Piece 3698160658676859375 3569259317178790226 2147483648 844456270030806131 v} :=
  ⟨1, certify 3698160658676859375 3569259317178790226 2147483648 844456270030806131 1 (by decide +kernel)⟩

private def data184_8_s5 : {v : ℕ // Piece 3698160658676859375 844456270030806131 530141113 1060124717171059027 v} :=
  ⟨0, certify 3698160658676859375 844456270030806131 530141113 1060124717171059027 0 (by decide +kernel)⟩

private def data184_8 : Record := (3698160658676859375, 1478324865214651856, 11267559353, 1060124717171059027, 0)

private def data184_8_cert : {o : Record // Valid o} :=
  ⟨data184_8, finish data184_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_8_s0.property data184_8_s1.property) data184_8_s2.property) data184_8_s3.property) data184_8_s4.property) data184_8_s5.property) (by decide +kernel)⟩

private def data184_9_s0 : {v : ℕ // Piece 3698160658676859375 2816744248634222692 2147483648 3186804522379289827 v} :=
  ⟨0, certify 3698160658676859375 2816744248634222692 2147483648 3186804522379289827 0 (by decide +kernel)⟩

private def data184_9_s1 : {v : ℕ // Piece 3698160658676859375 3186804522379289827 2147483648 711834953694415387 v} :=
  ⟨1, certify 3698160658676859375 3186804522379289827 2147483648 711834953694415387 1 (by decide +kernel)⟩

private def data184_9_s2 : {v : ℕ // Piece 3698160658676859375 711834953694415387 2147483648 2874762911843261497 v} :=
  ⟨1, certify 3698160658676859375 711834953694415387 2147483648 2874762911843261497 1 (by decide +kernel)⟩

private def data184_9_s3 : {v : ℕ // Piece 3698160658676859375 2874762911843261497 2147483648 3129256267386197782 v} :=
  ⟨0, certify 3698160658676859375 2874762911843261497 2147483648 3129256267386197782 0 (by decide +kernel)⟩

private def data184_9_s4 : {v : ℕ // Piece 3698160658676859375 3129256267386197782 2147483648 2701185677468479492 v} :=
  ⟨1, certify 3698160658676859375 3129256267386197782 2147483648 2701185677468479492 1 (by decide +kernel)⟩

private def data184_9_s5 : {v : ℕ // Piece 3698160658676859375 2701185677468479492 530141113 786771151806863714 v} :=
  ⟨0, certify 3698160658676859375 2701185677468479492 530141113 786771151806863714 0 (by decide +kernel)⟩

private def data184_9 : Record := (3698160658676859375, 2816744248634222692, 11267559353, 786771151806863714, 1)

private def data184_9_cert : {o : Record // Valid o} :=
  ⟨data184_9, finish data184_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_9_s0.property data184_9_s1.property) data184_9_s2.property) data184_9_s3.property) data184_9_s4.property) data184_9_s5.property) (by decide +kernel)⟩

private def data184_10_s0 : {v : ℕ // Piece 3698160658676859375 1799164511177004294 2147483648 3318342634057459614 v} :=
  ⟨1, certify 3698160658676859375 1799164511177004294 2147483648 3318342634057459614 1 (by decide +kernel)⟩

private def data184_10_s1 : {v : ℕ // Piece 3698160658676859375 3318342634057459614 2147483648 2261572756666025784 v} :=
  ⟨0, certify 3698160658676859375 3318342634057459614 2147483648 2261572756666025784 0 (by decide +kernel)⟩

private def data184_10_s2 : {v : ℕ // Piece 3698160658676859375 2261572756666025784 2147483648 2899200928291956429 v} :=
  ⟨1, certify 3698160658676859375 2261572756666025784 2147483648 2899200928291956429 1 (by decide +kernel)⟩

private def data184_10_s3 : {v : ℕ // Piece 3698160658676859375 2899200928291956429 2147483648 3252609383664129549 v} :=
  ⟨0, certify 3698160658676859375 2899200928291956429 2147483648 3252609383664129549 0 (by decide +kernel)⟩

private def data184_10_s4 : {v : ℕ // Piece 3698160658676859375 3252609383664129549 2147483648 555009565589903769 v} :=
  ⟨1, certify 3698160658676859375 3252609383664129549 2147483648 555009565589903769 1 (by decide +kernel)⟩

private def data184_10_s5 : {v : ℕ // Piece 3698160658676859375 555009565589903769 530141113 1990268521048038648 v} :=
  ⟨1, certify 3698160658676859375 555009565589903769 530141113 1990268521048038648 1 (by decide +kernel)⟩

private def data184_10 : Record := (3698160658676859375, 1799164511177004294, 11267559353, 1990268521048038648, 0)

private def data184_10_cert : {o : Record // Valid o} :=
  ⟨data184_10, finish data184_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_10_s0.property data184_10_s1.property) data184_10_s2.property) data184_10_s3.property) data184_10_s4.property) data184_10_s5.property) (by decide +kernel)⟩

private def data184_11_s0 : {v : ℕ // Piece 3698160658676859375 433661109532048983 2147483648 239907367769557098 v} :=
  ⟨0, certify 3698160658676859375 433661109532048983 2147483648 239907367769557098 0 (by decide +kernel)⟩

private def data184_11_s1 : {v : ℕ // Piece 3698160658676859375 239907367769557098 2147483648 2412890698673233038 v} :=
  ⟨1, certify 3698160658676859375 239907367769557098 2147483648 2412890698673233038 1 (by decide +kernel)⟩

private def data184_11_s2 : {v : ℕ // Piece 3698160658676859375 2412890698673233038 2147483648 1686451909894811553 v} :=
  ⟨1, certify 3698160658676859375 2412890698673233038 2147483648 1686451909894811553 1 (by decide +kernel)⟩

private def data184_11_s3 : {v : ℕ // Piece 3698160658676859375 1686451909894811553 2147483648 3692318996693382393 v} :=
  ⟨0, certify 3698160658676859375 1686451909894811553 2147483648 3692318996693382393 0 (by decide +kernel)⟩

private def data184_11_s4 : {v : ℕ // Piece 3698160658676859375 3692318996693382393 2147483648 3278474968692790308 v} :=
  ⟨1, certify 3698160658676859375 3692318996693382393 2147483648 3278474968692790308 1 (by decide +kernel)⟩

private def data184_11_s5 : {v : ℕ // Piece 3698160658676859375 3278474968692790308 530141113 2810842434526891011 v} :=
  ⟨1, certify 3698160658676859375 3278474968692790308 530141113 2810842434526891011 1 (by decide +kernel)⟩

private def data184_11 : Record := (3698160658676859375, 433661109532048983, 11267559353, 2810842434526891011, 0)

private def data184_11_cert : {o : Record // Valid o} :=
  ⟨data184_11, finish data184_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_11_s0.property data184_11_s1.property) data184_11_s2.property) data184_11_s3.property) data184_11_s4.property) data184_11_s5.property) (by decide +kernel)⟩

private def data184_12_s0 : {v : ℕ // Piece 3698160658676859375 2391624335555709721 2147483648 1882511243975405476 v} :=
  ⟨0, certify 3698160658676859375 2391624335555709721 2147483648 1882511243975405476 0 (by decide +kernel)⟩

private def data184_12_s1 : {v : ℕ // Piece 3698160658676859375 1882511243975405476 2147483648 2349703173224425756 v} :=
  ⟨1, certify 3698160658676859375 1882511243975405476 2147483648 2349703173224425756 1 (by decide +kernel)⟩

private def data184_12_s2 : {v : ℕ // Piece 3698160658676859375 2349703173224425756 2147483648 813715105709953186 v} :=
  ⟨0, certify 3698160658676859375 2349703173224425756 2147483648 813715105709953186 0 (by decide +kernel)⟩

private def data184_12_s3 : {v : ℕ // Piece 3698160658676859375 813715105709953186 2147483648 2399611840024914766 v} :=
  ⟨0, certify 3698160658676859375 813715105709953186 2147483648 2399611840024914766 0 (by decide +kernel)⟩

private def data184_12_s4 : {v : ℕ // Piece 3698160658676859375 2399611840024914766 2147483648 3193803887486266246 v} :=
  ⟨0, certify 3698160658676859375 2399611840024914766 2147483648 3193803887486266246 0 (by decide +kernel)⟩

private def data184_12_s5 : {v : ℕ // Piece 3698160658676859375 3193803887486266246 530141113 685350174683488607 v} :=
  ⟨1, certify 3698160658676859375 3193803887486266246 530141113 685350174683488607 1 (by decide +kernel)⟩

private def data184_12 : Record := (3698160658676859375, 2391624335555709721, 11267559353, 685350174683488607, 0)

private def data184_12_cert : {o : Record // Valid o} :=
  ⟨data184_12, finish data184_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_12_s0.property data184_12_s1.property) data184_12_s2.property) data184_12_s3.property) data184_12_s4.property) data184_12_s5.property) (by decide +kernel)⟩

private def data184_13_s0 : {v : ℕ // Piece 3698160658676859375 1471513158816077372 2147483648 1768799816760036782 v} :=
  ⟨0, certify 3698160658676859375 1471513158816077372 2147483648 1768799816760036782 0 (by decide +kernel)⟩

private def data184_13_s1 : {v : ℕ // Piece 3698160658676859375 1768799816760036782 2147483648 1701139804179535367 v} :=
  ⟨1, certify 3698160658676859375 1768799816760036782 2147483648 1701139804179535367 1 (by decide +kernel)⟩

private def data184_13_s2 : {v : ℕ // Piece 3698160658676859375 1701139804179535367 2147483648 1702777249301157752 v} :=
  ⟨1, certify 3698160658676859375 1701139804179535367 2147483648 1702777249301157752 1 (by decide +kernel)⟩

private def data184_13_s3 : {v : ℕ // Piece 3698160658676859375 1702777249301157752 2147483648 2381893024817214812 v} :=
  ⟨0, certify 3698160658676859375 1702777249301157752 2147483648 2381893024817214812 0 (by decide +kernel)⟩

private def data184_13_s4 : {v : ℕ // Piece 3698160658676859375 2381893024817214812 2147483648 157378821104609297 v} :=
  ⟨0, certify 3698160658676859375 2381893024817214812 2147483648 157378821104609297 0 (by decide +kernel)⟩

private def data184_13_s5 : {v : ℕ // Piece 3698160658676859375 157378821104609297 530141113 285046617316133149 v} :=
  ⟨0, certify 3698160658676859375 157378821104609297 530141113 285046617316133149 0 (by decide +kernel)⟩

private def data184_13 : Record := (3698160658676859375, 1471513158816077372, 11267559353, 285046617316133149, 0)

private def data184_13_cert : {o : Record // Valid o} :=
  ⟨data184_13, finish data184_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_13_s0.property data184_13_s1.property) data184_13_s2.property) data184_13_s3.property) data184_13_s4.property) data184_13_s5.property) (by decide +kernel)⟩

private def data184_14_s0 : {v : ℕ // Piece 3698160658676859375 809452784911461179 2147483648 3435167334448089299 v} :=
  ⟨0, certify 3698160658676859375 809452784911461179 2147483648 3435167334448089299 0 (by decide +kernel)⟩

private def data184_14_s1 : {v : ℕ // Piece 3698160658676859375 3435167334448089299 2147483648 2268273991475046644 v} :=
  ⟨1, certify 3698160658676859375 3435167334448089299 2147483648 2268273991475046644 1 (by decide +kernel)⟩

private def data184_14_s2 : {v : ℕ // Piece 3698160658676859375 2268273991475046644 2147483648 687266131549825589 v} :=
  ⟨1, certify 3698160658676859375 2268273991475046644 2147483648 687266131549825589 1 (by decide +kernel)⟩

private def data184_14_s3 : {v : ℕ // Piece 3698160658676859375 687266131549825589 2147483648 2974970345201611634 v} :=
  ⟨1, certify 3698160658676859375 687266131549825589 2147483648 2974970345201611634 1 (by decide +kernel)⟩

private def data184_14_s4 : {v : ℕ // Piece 3698160658676859375 2974970345201611634 2147483648 2291501202582202154 v} :=
  ⟨0, certify 3698160658676859375 2974970345201611634 2147483648 2291501202582202154 0 (by decide +kernel)⟩

private def data184_14_s5 : {v : ℕ // Piece 3698160658676859375 2291501202582202154 530141113 2714440770006912943 v} :=
  ⟨1, certify 3698160658676859375 2291501202582202154 530141113 2714440770006912943 1 (by decide +kernel)⟩

private def data184_14 : Record := (3698160658676859375, 809452784911461179, 11267559353, 2714440770006912943, 0)

private def data184_14_cert : {o : Record // Valid o} :=
  ⟨data184_14, finish data184_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_14_s0.property data184_14_s1.property) data184_14_s2.property) data184_14_s3.property) data184_14_s4.property) data184_14_s5.property) (by decide +kernel)⟩

private def data184_15_s0 : {v : ℕ // Piece 3698160658676859375 2554819730446212928 2147483648 3478042238758965643 v} :=
  ⟨1, certify 3698160658676859375 2554819730446212928 2147483648 3478042238758965643 1 (by decide +kernel)⟩

private def data184_15_s1 : {v : ℕ // Piece 3698160658676859375 3478042238758965643 2147483648 547378097854746058 v} :=
  ⟨1, certify 3698160658676859375 3478042238758965643 2147483648 547378097854746058 1 (by decide +kernel)⟩

private def data184_15_s2 : {v : ℕ // Piece 3698160658676859375 547378097854746058 2147483648 1213770694004866423 v} :=
  ⟨1, certify 3698160658676859375 547378097854746058 2147483648 1213770694004866423 1 (by decide +kernel)⟩

private def data184_15_s3 : {v : ℕ // Piece 3698160658676859375 1213770694004866423 2147483648 3353725861248178363 v} :=
  ⟨1, certify 3698160658676859375 1213770694004866423 2147483648 3353725861248178363 1 (by decide +kernel)⟩

private def data184_15_s4 : {v : ℕ // Piece 3698160658676859375 3353725861248178363 2147483648 2966140493591082253 v} :=
  ⟨0, certify 3698160658676859375 3353725861248178363 2147483648 2966140493591082253 0 (by decide +kernel)⟩

private def data184_15_s5 : {v : ℕ // Piece 3698160658676859375 2966140493591082253 530141113 1250004259773488201 v} :=
  ⟨0, certify 3698160658676859375 2966140493591082253 530141113 1250004259773488201 0 (by decide +kernel)⟩

private def data184_15 : Record := (3698160658676859375, 2554819730446212928, 11267559353, 1250004259773488201, 0)

private def data184_15_cert : {o : Record // Valid o} :=
  ⟨data184_15, finish data184_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_15_s0.property data184_15_s1.property) data184_15_s2.property) data184_15_s3.property) data184_15_s4.property) data184_15_s5.property) (by decide +kernel)⟩

private def data184_16_s0 : {v : ℕ // Piece 3698160658676859375 1298134375505020476 2147483648 3570601178965647006 v} :=
  ⟨1, certify 3698160658676859375 1298134375505020476 2147483648 3570601178965647006 1 (by decide +kernel)⟩

private def data184_16_s1 : {v : ℕ // Piece 3698160658676859375 3570601178965647006 2147483648 1822669891061296311 v} :=
  ⟨0, certify 3698160658676859375 3570601178965647006 2147483648 1822669891061296311 0 (by decide +kernel)⟩

private def data184_16_s2 : {v : ℕ // Piece 3698160658676859375 1822669891061296311 2147483648 747363055200957891 v} :=
  ⟨1, certify 3698160658676859375 1822669891061296311 2147483648 747363055200957891 1 (by decide +kernel)⟩

private def data184_16_s3 : {v : ℕ // Piece 3698160658676859375 747363055200957891 2147483648 2295981308368746 v} :=
  ⟨0, certify 3698160658676859375 747363055200957891 2147483648 2295981308368746 0 (by decide +kernel)⟩

private def data184_16_s4 : {v : ℕ // Piece 3698160658676859375 2295981308368746 2147483648 3159776858601750876 v} :=
  ⟨0, certify 3698160658676859375 2295981308368746 2147483648 3159776858601750876 0 (by decide +kernel)⟩

private def data184_16_s5 : {v : ℕ // Piece 3698160658676859375 3159776858601750876 530141113 3630566084161071942 v} :=
  ⟨0, certify 3698160658676859375 3159776858601750876 530141113 3630566084161071942 0 (by decide +kernel)⟩

private def data184_16 : Record := (3698160658676859375, 1298134375505020476, 11267559353, 3630566084161071942, 0)

private def data184_16_cert : {o : Record // Valid o} :=
  ⟨data184_16, finish data184_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_16_s0.property data184_16_s1.property) data184_16_s2.property) data184_16_s3.property) data184_16_s4.property) data184_16_s5.property) (by decide +kernel)⟩

private def data184_17_s0 : {v : ℕ // Piece 3698160658676859375 3563166698324569782 2147483648 1249227242094261492 v} :=
  ⟨1, certify 3698160658676859375 3563166698324569782 2147483648 1249227242094261492 1 (by decide +kernel)⟩

private def data184_17_s1 : {v : ℕ // Piece 3698160658676859375 1249227242094261492 2147483648 847328320485417627 v} :=
  ⟨1, certify 3698160658676859375 1249227242094261492 2147483648 847328320485417627 1 (by decide +kernel)⟩

private def data184_17_s2 : {v : ℕ // Piece 3698160658676859375 847328320485417627 2147483648 583625991877567812 v} :=
  ⟨0, certify 3698160658676859375 847328320485417627 2147483648 583625991877567812 0 (by decide +kernel)⟩

private def data184_17_s3 : {v : ℕ // Piece 3698160658676859375 583625991877567812 2147483648 2790545738823646047 v} :=
  ⟨0, certify 3698160658676859375 583625991877567812 2147483648 2790545738823646047 0 (by decide +kernel)⟩

private def data184_17_s4 : {v : ℕ // Piece 3698160658676859375 2790545738823646047 2147483648 1699185049002996957 v} :=
  ⟨1, certify 3698160658676859375 2790545738823646047 2147483648 1699185049002996957 1 (by decide +kernel)⟩

private def data184_17_s5 : {v : ℕ // Piece 3698160658676859375 1699185049002996957 530141113 1161951380841726369 v} :=
  ⟨1, certify 3698160658676859375 1699185049002996957 530141113 1161951380841726369 1 (by decide +kernel)⟩

private def data184_17 : Record := (3698160658676859375, 3563166698324569782, 11267559353, 1161951380841726369, 0)

private def data184_17_cert : {o : Record // Valid o} :=
  ⟨data184_17, finish data184_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_17_s0.property data184_17_s1.property) data184_17_s2.property) data184_17_s3.property) data184_17_s4.property) data184_17_s5.property) (by decide +kernel)⟩

private def data184_18_s0 : {v : ℕ // Piece 3698160658676859375 928178590814778924 2147483648 2370992425040065644 v} :=
  ⟨1, certify 3698160658676859375 928178590814778924 2147483648 2370992425040065644 1 (by decide +kernel)⟩

private def data184_18_s1 : {v : ℕ // Piece 3698160658676859375 2370992425040065644 2147483648 342159031519945839 v} :=
  ⟨0, certify 3698160658676859375 2370992425040065644 2147483648 342159031519945839 0 (by decide +kernel)⟩

private def data184_18_s2 : {v : ℕ // Piece 3698160658676859375 342159031519945839 2147483648 632885888608464384 v} :=
  ⟨0, certify 3698160658676859375 342159031519945839 2147483648 632885888608464384 0 (by decide +kernel)⟩

private def data184_18_s3 : {v : ℕ // Piece 3698160658676859375 632885888608464384 2147483648 3480661600988465529 v} :=
  ⟨1, certify 3698160658676859375 632885888608464384 2147483648 3480661600988465529 1 (by decide +kernel)⟩

private def data184_18_s4 : {v : ℕ // Piece 3698160658676859375 3480661600988465529 2147483648 3163777394434277274 v} :=
  ⟨1, certify 3698160658676859375 3480661600988465529 2147483648 3163777394434277274 1 (by decide +kernel)⟩

private def data184_18_s5 : {v : ℕ // Piece 3698160658676859375 3163777394434277274 530141113 2982719381003879733 v} :=
  ⟨0, certify 3698160658676859375 3163777394434277274 530141113 2982719381003879733 0 (by decide +kernel)⟩

private def data184_18 : Record := (3698160658676859375, 928178590814778924, 11267559353, 2982719381003879733, 1)

private def data184_18_cert : {o : Record // Valid o} :=
  ⟨data184_18, finish data184_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_18_s0.property data184_18_s1.property) data184_18_s2.property) data184_18_s3.property) data184_18_s4.property) data184_18_s5.property) (by decide +kernel)⟩

private def data184_19_s0 : {v : ℕ // Piece 3698160658676859375 2398742750942995518 2147483648 898258675810328433 v} :=
  ⟨0, certify 3698160658676859375 2398742750942995518 2147483648 898258675810328433 0 (by decide +kernel)⟩

private def data184_19_s1 : {v : ℕ // Piece 3698160658676859375 898258675810328433 2147483648 490331257052482548 v} :=
  ⟨1, certify 3698160658676859375 898258675810328433 2147483648 490331257052482548 1 (by decide +kernel)⟩

private def data184_19_s2 : {v : ℕ // Piece 3698160658676859375 490331257052482548 2147483648 3230473641098153238 v} :=
  ⟨0, certify 3698160658676859375 490331257052482548 2147483648 3230473641098153238 0 (by decide +kernel)⟩

private def data184_19_s3 : {v : ℕ // Piece 3698160658676859375 3230473641098153238 2147483648 454324908197881503 v} :=
  ⟨0, certify 3698160658676859375 3230473641098153238 2147483648 454324908197881503 0 (by decide +kernel)⟩

private def data184_19_s4 : {v : ℕ // Piece 3698160658676859375 454324908197881503 2147483648 1706886169659891468 v} :=
  ⟨0, certify 3698160658676859375 454324908197881503 2147483648 1706886169659891468 0 (by decide +kernel)⟩

private def data184_19_s5 : {v : ℕ // Piece 3698160658676859375 1706886169659891468 530141113 1185543580490413731 v} :=
  ⟨1, certify 3698160658676859375 1706886169659891468 530141113 1185543580490413731 1 (by decide +kernel)⟩

private def data184_19 : Record := (3698160658676859375, 2398742750942995518, 11267559353, 1185543580490413731, 0)

private def data184_19_cert : {o : Record // Valid o} :=
  ⟨data184_19, finish data184_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_19_s0.property data184_19_s1.property) data184_19_s2.property) data184_19_s3.property) data184_19_s4.property) data184_19_s5.property) (by decide +kernel)⟩

private def data184_20_s0 : {v : ℕ // Piece 3698160658676859375 3330824427592353225 2147483648 2541016456370799975 v} :=
  ⟨0, certify 3698160658676859375 3330824427592353225 2147483648 2541016456370799975 0 (by decide +kernel)⟩

private def data184_20_s1 : {v : ℕ // Piece 3698160658676859375 2541016456370799975 2147483648 2501558411257617975 v} :=
  ⟨0, certify 3698160658676859375 2541016456370799975 2147483648 2501558411257617975 0 (by decide +kernel)⟩

private def data184_20_s2 : {v : ℕ // Piece 3698160658676859375 2501558411257617975 2147483648 992819813841319725 v} :=
  ⟨1, certify 3698160658676859375 2501558411257617975 2147483648 992819813841319725 1 (by decide +kernel)⟩

private def data184_20_s3 : {v : ℕ // Piece 3698160658676859375 992819813841319725 2147483648 1257956672242370850 v} :=
  ⟨0, certify 3698160658676859375 992819813841319725 2147483648 1257956672242370850 0 (by decide +kernel)⟩

private def data184_20_s4 : {v : ℕ // Piece 3698160658676859375 1257956672242370850 2147483648 2205902150068658850 v} :=
  ⟨0, certify 3698160658676859375 1257956672242370850 2147483648 2205902150068658850 0 (by decide +kernel)⟩

private def data184_20_s5 : {v : ℕ // Piece 3698160658676859375 2205902150068658850 530141113 351035527114389825 v} :=
  ⟨0, certify 3698160658676859375 2205902150068658850 530141113 351035527114389825 0 (by decide +kernel)⟩

private def data184_20 : Record := (3698160658676859375, 3330824427592353225, 11267559353, 351035527114389825, 1)

private def data184_20_cert : {o : Record // Valid o} :=
  ⟨data184_20, finish data184_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_20_s0.property data184_20_s1.property) data184_20_s2.property) data184_20_s3.property) data184_20_s4.property) data184_20_s5.property) (by decide +kernel)⟩

private def data184_21_s0 : {v : ℕ // Piece 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 v} :=
  ⟨0, certify 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 0 (by decide +kernel)⟩

private def data184_21_s1 : {v : ℕ // Piece 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 v} :=
  ⟨1, certify 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 1 (by decide +kernel)⟩

private def data184_21_s2 : {v : ℕ // Piece 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 v} :=
  ⟨1, certify 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 1 (by decide +kernel)⟩

private def data184_21_s3 : {v : ℕ // Piece 3698160658676859375 1662510849526303875 2147483648 3144474563979435750 v} :=
  ⟨0, certify 3698160658676859375 1662510849526303875 2147483648 3144474563979435750 0 (by decide +kernel)⟩

private def data184_21_s4 : {v : ℕ // Piece 3698160658676859375 3144474563979435750 2147483648 222981268145398875 v} :=
  ⟨1, certify 3698160658676859375 3144474563979435750 2147483648 222981268145398875 1 (by decide +kernel)⟩

private def data184_21_s5 : {v : ℕ // Piece 3698160658676859375 222981268145398875 530141113 3380739004220240250 v} :=
  ⟨0, certify 3698160658676859375 222981268145398875 530141113 3380739004220240250 0 (by decide +kernel)⟩

private def data184_21 : Record := (3698160658676859375, 1727575721878442625, 11267559353, 3380739004220240250, 1)

private def data184_21_cert : {o : Record // Valid o} :=
  ⟨data184_21, finish data184_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_21_s0.property data184_21_s1.property) data184_21_s2.property) data184_21_s3.property) data184_21_s4.property) data184_21_s5.property) (by decide +kernel)⟩

private def data184_22_s0 : {v : ℕ // Piece 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 v} :=
  ⟨0, certify 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 0 (by decide +kernel)⟩

private def data184_22_s1 : {v : ℕ // Piece 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 v} :=
  ⟨1, certify 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 1 (by decide +kernel)⟩

private def data184_22_s2 : {v : ℕ // Piece 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 v} :=
  ⟨1, certify 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 1 (by decide +kernel)⟩

private def data184_22_s3 : {v : ℕ // Piece 3698160658676859375 2682062459773475625 2147483648 1170413706149572500 v} :=
  ⟨1, certify 3698160658676859375 2682062459773475625 2147483648 1170413706149572500 1 (by decide +kernel)⟩

private def data184_22_s4 : {v : ℕ // Piece 3698160658676859375 1170413706149572500 2147483648 2359800176253856875 v} :=
  ⟨1, certify 3698160658676859375 1170413706149572500 2147483648 2359800176253856875 1 (by decide +kernel)⟩

private def data184_22_s5 : {v : ℕ // Piece 3698160658676859375 2359800176253856875 530141113 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 2359800176253856875 530141113 1682138752218973125 1 (by decide +kernel)⟩

private def data184_22 : Record := (3698160658676859375, 2428338019325872500, 11267559353, 1682138752218973125, 1)

private def data184_22_cert : {o : Record // Valid o} :=
  ⟨data184_22, finish data184_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_22_s0.property data184_22_s1.property) data184_22_s2.property) data184_22_s3.property) data184_22_s4.property) data184_22_s5.property) (by decide +kernel)⟩

private def data184_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data184_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data184_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data184_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data184_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 2147483648 443779279041223125 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 2147483648 443779279041223125 1 (by decide +kernel)⟩

private def data184_23_s5 : {v : ℕ // Piece 3698160658676859375 443779279041223125 530141113 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 530141113 147926426347074375 0 (by decide +kernel)⟩

private def data184_23 : Record := (3698160658676859375, 443779279041223125, 11267559353, 147926426347074375, 0)

private def data184_23_cert : {o : Record // Valid o} :=
  ⟨data184_23, finish data184_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data184_23_s0.property data184_23_s1.property) data184_23_s2.property) data184_23_s3.property) data184_23_s4.property) data184_23_s5.property) (by decide +kernel)⟩


private def runs184 : List Record := [data184_0, data184_1, data184_2, data184_3, data184_4, data184_5, data184_6, data184_7, data184_8, data184_9, data184_10, data184_11, data184_12, data184_13, data184_14, data184_15, data184_16, data184_17, data184_18, data184_19, data184_20, data184_21, data184_22, data184_23]

private lemma cert184 : ∀ o ∈ runs184, Valid o :=
  valid_cons (o := data184_0) data184_0_cert.property (
    valid_cons (o := data184_1) data184_1_cert.property (
    valid_cons (o := data184_2) data184_2_cert.property (
    valid_cons (o := data184_3) data184_3_cert.property (
    valid_cons (o := data184_4) data184_4_cert.property (
    valid_cons (o := data184_5) data184_5_cert.property (
    valid_cons (o := data184_6) data184_6_cert.property (
    valid_cons (o := data184_7) data184_7_cert.property (
    valid_cons (o := data184_8) data184_8_cert.property (
    valid_cons (o := data184_9) data184_9_cert.property (
    valid_cons (o := data184_10) data184_10_cert.property (
    valid_cons (o := data184_11) data184_11_cert.property (
    valid_cons (o := data184_12) data184_12_cert.property (
    valid_cons (o := data184_13) data184_13_cert.property (
    valid_cons (o := data184_14) data184_14_cert.property (
    valid_cons (o := data184_15) data184_15_cert.property (
    valid_cons (o := data184_16) data184_16_cert.property (
    valid_cons (o := data184_17) data184_17_cert.property (
    valid_cons (o := data184_18) data184_18_cert.property (
    valid_cons (o := data184_19) data184_19_cert.property (
    valid_cons (o := data184_20) data184_20_cert.property (
    valid_cons (o := data184_21) data184_21_cert.property (
    valid_cons (o := data184_22) data184_22_cert.property (
    valid_cons (o := data184_23) data184_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row184 : Covered 184 :=
  col25 184 (by decide) runs184 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert184 (by decide +kernel)

private def data193_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data193_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 0 (by decide +kernel)⟩

private def data193_0_s2 : {v : ℕ // Piece 1298054391195577640625 74865356524638044836 2147483648 1128055600950989796541 v} :=
  ⟨1, certify 1298054391195577640625 74865356524638044836 2147483648 1128055600950989796541 1 (by decide +kernel)⟩

private def data193_0_s3 : {v : ℕ // Piece 1298054391195577640625 1128055600950989796541 2147483648 653633508272954235646 v} :=
  ⟨1, certify 1298054391195577640625 1128055600950989796541 2147483648 653633508272954235646 1 (by decide +kernel)⟩

private def data193_0_s4 : {v : ℕ // Piece 1298054391195577640625 653633508272954235646 2147483648 747588956495691524776 v} :=
  ⟨0, certify 1298054391195577640625 653633508272954235646 2147483648 747588956495691524776 0 (by decide +kernel)⟩

private def data193_0_s5 : {v : ℕ // Piece 1298054391195577640625 747588956495691524776 1081265113 140463584917027559492 v} :=
  ⟨1, certify 1298054391195577640625 747588956495691524776 1081265113 140463584917027559492 1 (by decide +kernel)⟩

private def data193_0 : Record := (1298054391195577640625, 1, 11818683353, 140463584917027559492, 1)

private def data193_0_cert : {o : Record // Valid o} :=
  ⟨data193_0, finish data193_0 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_0_s0.property data193_0_s1.property) data193_0_s2.property) data193_0_s3.property) data193_0_s4.property) data193_0_s5.property) (by decide +kernel)⟩

private def data193_1_s0 : {v : ℕ // Piece 1298054391195577640625 376087236631796739731 2147483648 197533807080465348911 v} :=
  ⟨1, certify 1298054391195577640625 376087236631796739731 2147483648 197533807080465348911 1 (by decide +kernel)⟩

private def data193_1_s1 : {v : ℕ // Piece 1298054391195577640625 197533807080465348911 2147483648 1076413826353917766616 v} :=
  ⟨1, certify 1298054391195577640625 197533807080465348911 2147483648 1076413826353917766616 1 (by decide +kernel)⟩

private def data193_1_s2 : {v : ℕ // Piece 1298054391195577640625 1076413826353917766616 2147483648 830499207156931351721 v} :=
  ⟨1, certify 1298054391195577640625 1076413826353917766616 2147483648 830499207156931351721 1 (by decide +kernel)⟩

private def data193_1_s3 : {v : ℕ // Piece 1298054391195577640625 830499207156931351721 2147483648 1192755056706806401226 v} :=
  ⟨0, certify 1298054391195577640625 830499207156931351721 2147483648 1192755056706806401226 0 (by decide +kernel)⟩

private def data193_1_s4 : {v : ℕ // Piece 1298054391195577640625 1192755056706806401226 2147483648 680465232826333684631 v} :=
  ⟨0, certify 1298054391195577640625 1192755056706806401226 2147483648 680465232826333684631 0 (by decide +kernel)⟩

private def data193_1_s5 : {v : ℕ // Piece 1298054391195577640625 680465232826333684631 1081265113 1181695456844739061027 v} :=
  ⟨0, certify 1298054391195577640625 680465232826333684631 1081265113 1181695456844739061027 0 (by decide +kernel)⟩

private def data193_1 : Record := (1298054391195577640625, 376087236631796739731, 11818683353, 1181695456844739061027, 1)

private def data193_1_cert : {o : Record // Valid o} :=
  ⟨data193_1, finish data193_1 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_1_s0.property data193_1_s1.property) data193_1_s2.property) data193_1_s3.property) data193_1_s4.property) data193_1_s5.property) (by decide +kernel)⟩

private def data193_2_s0 : {v : ℕ // Piece 1298054391195577640625 173301182693534593942 2147483648 155008338703216173577 v} :=
  ⟨1, certify 1298054391195577640625 173301182693534593942 2147483648 155008338703216173577 1 (by decide +kernel)⟩

private def data193_2_s1 : {v : ℕ // Piece 1298054391195577640625 155008338703216173577 2147483648 950504962998887624137 v} :=
  ⟨1, certify 1298054391195577640625 155008338703216173577 2147483648 950504962998887624137 1 (by decide +kernel)⟩

private def data193_2_s2 : {v : ℕ // Piece 1298054391195577640625 950504962998887624137 2147483648 545435569505402670247 v} :=
  ⟨0, certify 1298054391195577640625 950504962998887624137 2147483648 545435569505402670247 0 (by decide +kernel)⟩

private def data193_2_s3 : {v : ℕ // Piece 1298054391195577640625 545435569505402670247 2147483648 108742286806619369032 v} :=
  ⟨1, certify 1298054391195577640625 545435569505402670247 2147483648 108742286806619369032 1 (by decide +kernel)⟩

private def data193_2_s4 : {v : ℕ // Piece 1298054391195577640625 108742286806619369032 2147483648 1038977302920797616367 v} :=
  ⟨0, certify 1298054391195577640625 108742286806619369032 2147483648 1038977302920797616367 0 (by decide +kernel)⟩

private def data193_2_s5 : {v : ℕ // Piece 1298054391195577640625 1038977302920797616367 1081265113 556411958437780188089 v} :=
  ⟨0, certify 1298054391195577640625 1038977302920797616367 1081265113 556411958437780188089 0 (by decide +kernel)⟩

private def data193_2 : Record := (1298054391195577640625, 173301182693534593942, 11818683353, 556411958437780188089, 1)

private def data193_2_cert : {o : Record // Valid o} :=
  ⟨data193_2, finish data193_2 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_2_s0.property data193_2_s1.property) data193_2_s2.property) data193_2_s3.property) data193_2_s4.property) data193_2_s5.property) (by decide +kernel)⟩

private def data193_3_s0 : {v : ℕ // Piece 1298054391195577640625 974251965903158607569 2147483648 201160471880879826764 v} :=
  ⟨0, certify 1298054391195577640625 974251965903158607569 2147483648 201160471880879826764 0 (by decide +kernel)⟩

private def data193_3_s1 : {v : ℕ // Piece 1298054391195577640625 201160471880879826764 2147483648 621167499576936291809 v} :=
  ⟨0, certify 1298054391195577640625 201160471880879826764 2147483648 621167499576936291809 0 (by decide +kernel)⟩

private def data193_3_s2 : {v : ℕ // Piece 1298054391195577640625 621167499576936291809 2147483648 1250692571676011275079 v} :=
  ⟨1, certify 1298054391195577640625 621167499576936291809 2147483648 1250692571676011275079 1 (by decide +kernel)⟩

private def data193_3_s3 : {v : ℕ // Piece 1298054391195577640625 1250692571676011275079 2147483648 185141144967808438949 v} :=
  ⟨1, certify 1298054391195577640625 1250692571676011275079 2147483648 185141144967808438949 1 (by decide +kernel)⟩

private def data193_3_s4 : {v : ℕ // Piece 1298054391195577640625 185141144967808438949 2147483648 839743468945709395169 v} :=
  ⟨1, certify 1298054391195577640625 185141144967808438949 2147483648 839743468945709395169 1 (by decide +kernel)⟩

private def data193_3_s5 : {v : ℕ // Piece 1298054391195577640625 839743468945709395169 1081265113 305941822582614291823 v} :=
  ⟨0, certify 1298054391195577640625 839743468945709395169 1081265113 305941822582614291823 0 (by decide +kernel)⟩

private def data193_3 : Record := (1298054391195577640625, 974251965903158607569, 11818683353, 305941822582614291823, 1)

private def data193_3_cert : {o : Record // Valid o} :=
  ⟨data193_3, finish data193_3 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_3_s0.property data193_3_s1.property) data193_3_s2.property) data193_3_s3.property) data193_3_s4.property) data193_3_s5.property) (by decide +kernel)⟩

private def data193_4_s0 : {v : ℕ // Piece 1298054391195577640625 208535105821687174903 2147483648 134739874259151636868 v} :=
  ⟨1, certify 1298054391195577640625 208535105821687174903 2147483648 134739874259151636868 1 (by decide +kernel)⟩

private def data193_4_s1 : {v : ℕ // Piece 1298054391195577640625 134739874259151636868 2147483648 96758284643742997783 v} :=
  ⟨0, certify 1298054391195577640625 134739874259151636868 2147483648 96758284643742997783 0 (by decide +kernel)⟩

private def data193_4_s2 : {v : ℕ // Piece 1298054391195577640625 96758284643742997783 2147483648 1144127483501558160523 v} :=
  ⟨1, certify 1298054391195577640625 96758284643742997783 2147483648 1144127483501558160523 1 (by decide +kernel)⟩

private def data193_4_s3 : {v : ℕ // Piece 1298054391195577640625 1144127483501558160523 2147483648 478351740822135364213 v} :=
  ⟨1, certify 1298054391195577640625 1144127483501558160523 2147483648 478351740822135364213 1 (by decide +kernel)⟩

private def data193_4_s4 : {v : ℕ // Piece 1298054391195577640625 478351740822135364213 2147483648 479463449645797177978 v} :=
  ⟨0, certify 1298054391195577640625 478351740822135364213 2147483648 479463449645797177978 0 (by decide +kernel)⟩

private def data193_4_s5 : {v : ℕ // Piece 1298054391195577640625 479463449645797177978 1081265113 361575605146632376151 v} :=
  ⟨1, certify 1298054391195577640625 479463449645797177978 1081265113 361575605146632376151 1 (by decide +kernel)⟩

private def data193_4 : Record := (1298054391195577640625, 208535105821687174903, 11818683353, 361575605146632376151, 0)

private def data193_4_cert : {o : Record // Valid o} :=
  ⟨data193_4, finish data193_4 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_4_s0.property data193_4_s1.property) data193_4_s2.property) data193_4_s3.property) data193_4_s4.property) data193_4_s5.property) (by decide +kernel)⟩

private def data193_5_s0 : {v : ℕ // Piece 1298054391195577640625 588394732437148478051 2147483648 1241149681588598906831 v} :=
  ⟨1, certify 1298054391195577640625 588394732437148478051 2147483648 1241149681588598906831 1 (by decide +kernel)⟩

private def data193_5_s1 : {v : ℕ // Piece 1298054391195577640625 1241149681588598906831 2147483648 699626683129084160261 v} :=
  ⟨1, certify 1298054391195577640625 1241149681588598906831 2147483648 699626683129084160261 1 (by decide +kernel)⟩

private def data193_5_s2 : {v : ℕ // Piece 1298054391195577640625 699626683129084160261 2147483648 1161955702534155830966 v} :=
  ⟨0, certify 1298054391195577640625 699626683129084160261 2147483648 1161955702534155830966 0 (by decide +kernel)⟩

private def data193_5_s3 : {v : ℕ // Piece 1298054391195577640625 1161955702534155830966 2147483648 28261338850487118446 v} :=
  ⟨0, certify 1298054391195577640625 1161955702534155830966 2147483648 28261338850487118446 0 (by decide +kernel)⟩

private def data193_5_s4 : {v : ℕ // Piece 1298054391195577640625 28261338850487118446 2147483648 1026163762958461175951 v} :=
  ⟨0, certify 1298054391195577640625 28261338850487118446 2147483648 1026163762958461175951 0 (by decide +kernel)⟩

private def data193_5_s5 : {v : ℕ // Piece 1298054391195577640625 1026163762958461175951 1081265113 512214270071639491342 v} :=
  ⟨0, certify 1298054391195577640625 1026163762958461175951 1081265113 512214270071639491342 0 (by decide +kernel)⟩

private def data193_5 : Record := (1298054391195577640625, 588394732437148478051, 11818683353, 512214270071639491342, 0)

private def data193_5_cert : {o : Record // Valid o} :=
  ⟨data193_5, finish data193_5 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_5_s0.property data193_5_s1.property) data193_5_s2.property) data193_5_s3.property) data193_5_s4.property) data193_5_s5.property) (by decide +kernel)⟩

private def data193_6_s0 : {v : ℕ // Piece 1298054391195577640625 827216009156305930732 2147483648 701144964464949541567 v} :=
  ⟨1, certify 1298054391195577640625 827216009156305930732 2147483648 701144964464949541567 1 (by decide +kernel)⟩

private def data193_6_s1 : {v : ℕ // Piece 1298054391195577640625 701144964464949541567 2147483648 222447205247709596827 v} :=
  ⟨0, certify 1298054391195577640625 701144964464949541567 2147483648 222447205247709596827 0 (by decide +kernel)⟩

private def data193_6_s2 : {v : ℕ // Piece 1298054391195577640625 222447205247709596827 2147483648 869582043640283744887 v} :=
  ⟨0, certify 1298054391195577640625 222447205247709596827 2147483648 869582043640283744887 0 (by decide +kernel)⟩

private def data193_6_s3 : {v : ℕ // Piece 1298054391195577640625 869582043640283744887 2147483648 744022255410876647872 v} :=
  ⟨1, certify 1298054391195577640625 869582043640283744887 2147483648 744022255410876647872 1 (by decide +kernel)⟩

private def data193_6_s4 : {v : ℕ // Piece 1298054391195577640625 744022255410876647872 2147483648 990869908261833425407 v} :=
  ⟨0, certify 1298054391195577640625 744022255410876647872 2147483648 990869908261833425407 0 (by decide +kernel)⟩

private def data193_6_s5 : {v : ℕ // Piece 1298054391195577640625 990869908261833425407 1081265113 1260981433046248826894 v} :=
  ⟨0, certify 1298054391195577640625 990869908261833425407 1081265113 1260981433046248826894 0 (by decide +kernel)⟩

private def data193_6 : Record := (1298054391195577640625, 827216009156305930732, 11818683353, 1260981433046248826894, 0)

private def data193_6_cert : {o : Record // Valid o} :=
  ⟨data193_6, finish data193_6 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_6_s0.property data193_6_s1.property) data193_6_s2.property) data193_6_s3.property) data193_6_s4.property) data193_6_s5.property) (by decide +kernel)⟩

private def data193_7_s0 : {v : ℕ // Piece 1298054391195577640625 44083345858509534974 2147483648 747551309834015225069 v} :=
  ⟨1, certify 1298054391195577640625 44083345858509534974 2147483648 747551309834015225069 1 (by decide +kernel)⟩

private def data193_7_s1 : {v : ℕ // Piece 1298054391195577640625 747551309834015225069 2147483648 1215080404372512016139 v} :=
  ⟨1, certify 1298054391195577640625 747551309834015225069 2147483648 1215080404372512016139 1 (by decide +kernel)⟩

private def data193_7_s2 : {v : ℕ // Piece 1298054391195577640625 1215080404372512016139 2147483648 1055753208165813865559 v} :=
  ⟨0, certify 1298054391195577640625 1215080404372512016139 2147483648 1055753208165813865559 0 (by decide +kernel)⟩

private def data193_7_s3 : {v : ℕ // Piece 1298054391195577640625 1055753208165813865559 2147483648 367735566414295639454 v} :=
  ⟨1, certify 1298054391195577640625 1055753208165813865559 2147483648 367735566414295639454 1 (by decide +kernel)⟩

private def data193_7_s4 : {v : ℕ // Piece 1298054391195577640625 367735566414295639454 2147483648 266230156522459937699 v} :=
  ⟨1, certify 1298054391195577640625 367735566414295639454 2147483648 266230156522459937699 1 (by decide +kernel)⟩

private def data193_7_s5 : {v : ℕ // Piece 1298054391195577640625 266230156522459937699 1081265113 1081541771762537579458 v} :=
  ⟨0, certify 1298054391195577640625 266230156522459937699 1081265113 1081541771762537579458 0 (by decide +kernel)⟩

private def data193_7 : Record := (1298054391195577640625, 44083345858509534974, 11818683353, 1081541771762537579458, 0)

private def data193_7_cert : {o : Record // Valid o} :=
  ⟨data193_7, finish data193_7 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_7_s0.property data193_7_s1.property) data193_7_s2.property) data193_7_s3.property) data193_7_s4.property) data193_7_s5.property) (by decide +kernel)⟩

private def data193_8_s0 : {v : ℕ // Piece 1298054391195577640625 945442547032552148128 2147483648 370491608666115125593 v} :=
  ⟨0, certify 1298054391195577640625 945442547032552148128 2147483648 370491608666115125593 0 (by decide +kernel)⟩

private def data193_8_s1 : {v : ℕ // Piece 1298054391195577640625 370491608666115125593 2147483648 305382268165551138883 v} :=
  ⟨0, certify 1298054391195577640625 370491608666115125593 2147483648 305382268165551138883 0 (by decide +kernel)⟩

private def data193_8_s2 : {v : ℕ // Piece 1298054391195577640625 305382268165551138883 2147483648 12170109466745759623 v} :=
  ⟨0, certify 1298054391195577640625 305382268165551138883 2147483648 12170109466745759623 0 (by decide +kernel)⟩

private def data193_8_s3 : {v : ℕ // Piece 1298054391195577640625 12170109466745759623 2147483648 1093772242896846786313 v} :=
  ⟨0, certify 1298054391195577640625 12170109466745759623 2147483648 1093772242896846786313 0 (by decide +kernel)⟩

private def data193_8_s4 : {v : ℕ // Piece 1298054391195577640625 1093772242896846786313 2147483648 16661157982562066203 v} :=
  ⟨1, certify 1298054391195577640625 1093772242896846786313 2147483648 16661157982562066203 1 (by decide +kernel)⟩

private def data193_8_s5 : {v : ℕ // Piece 1298054391195577640625 16661157982562066203 1081265113 673102104602879399726 v} :=
  ⟨1, certify 1298054391195577640625 16661157982562066203 1081265113 673102104602879399726 1 (by decide +kernel)⟩

private def data193_8 : Record := (1298054391195577640625, 945442547032552148128, 11818683353, 673102104602879399726, 0)

private def data193_8_cert : {o : Record // Valid o} :=
  ⟨data193_8, finish data193_8 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_8_s0.property data193_8_s1.property) data193_8_s2.property) data193_8_s3.property) data193_8_s4.property) data193_8_s5.property) (by decide +kernel)⟩

private def data193_9_s0 : {v : ℕ // Piece 1298054391195577640625 755218503421617653111 2147483648 25001394333232646816 v} :=
  ⟨1, certify 1298054391195577640625 755218503421617653111 2147483648 25001394333232646816 1 (by decide +kernel)⟩

private def data193_9_s1 : {v : ℕ // Piece 1298054391195577640625 25001394333232646816 2147483648 951782735157280900421 v} :=
  ⟨1, certify 1298054391195577640625 25001394333232646816 2147483648 951782735157280900421 1 (by decide +kernel)⟩

private def data193_9_s2 : {v : ℕ // Piece 1298054391195577640625 951782735157280900421 2147483648 254674304360339892176 v} :=
  ⟨0, certify 1298054391195577640625 951782735157280900421 2147483648 254674304360339892176 0 (by decide +kernel)⟩

private def data193_9_s3 : {v : ℕ // Piece 1298054391195577640625 254674304360339892176 2147483648 1069535259419938041581 v} :=
  ⟨0, certify 1298054391195577640625 254674304360339892176 2147483648 1069535259419938041581 0 (by decide +kernel)⟩

private def data193_9_s4 : {v : ℕ // Piece 1298054391195577640625 1069535259419938041581 2147483648 635821847098074384386 v} :=
  ⟨1, certify 1298054391195577640625 1069535259419938041581 2147483648 635821847098074384386 1 (by decide +kernel)⟩

private def data193_9_s5 : {v : ℕ // Piece 1298054391195577640625 635821847098074384386 1081265113 321685900582788520237 v} :=
  ⟨0, certify 1298054391195577640625 635821847098074384386 1081265113 321685900582788520237 0 (by decide +kernel)⟩

private def data193_9 : Record := (1298054391195577640625, 755218503421617653111, 11818683353, 321685900582788520237, 1)

private def data193_9_cert : {o : Record // Valid o} :=
  ⟨data193_9, finish data193_9 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_9_s0.property data193_9_s1.property) data193_9_s2.property) data193_9_s3.property) data193_9_s4.property) data193_9_s5.property) (by decide +kernel)⟩

private def data193_10_s0 : {v : ℕ // Piece 1298054391195577640625 1102463022498284533402 2147483648 348357086103983853712 v} :=
  ⟨0, certify 1298054391195577640625 1102463022498284533402 2147483648 348357086103983853712 0 (by decide +kernel)⟩

private def data193_10_s1 : {v : ℕ // Piece 1298054391195577640625 348357086103983853712 2147483648 1264759478281260721447 v} :=
  ⟨0, certify 1298054391195577640625 348357086103983853712 2147483648 1264759478281260721447 0 (by decide +kernel)⟩

private def data193_10_s2 : {v : ℕ // Piece 1298054391195577640625 1264759478281260721447 2147483648 801699678289526921857 v} :=
  ⟨1, certify 1298054391195577640625 1264759478281260721447 2147483648 801699678289526921857 1 (by decide +kernel)⟩

private def data193_10_s3 : {v : ℕ // Piece 1298054391195577640625 801699678289526921857 2147483648 835340464995522703942 v} :=
  ⟨0, certify 1298054391195577640625 801699678289526921857 2147483648 835340464995522703942 0 (by decide +kernel)⟩

private def data193_10_s4 : {v : ℕ // Piece 1298054391195577640625 835340464995522703942 2147483648 19230195011980364827 v} :=
  ⟨1, certify 1298054391195577640625 835340464995522703942 2147483648 19230195011980364827 1 (by decide +kernel)⟩

private def data193_10_s5 : {v : ℕ // Piece 1298054391195577640625 19230195011980364827 1081265113 634384510718844761159 v} :=
  ⟨0, certify 1298054391195577640625 19230195011980364827 1081265113 634384510718844761159 0 (by decide +kernel)⟩

private def data193_10 : Record := (1298054391195577640625, 1102463022498284533402, 11818683353, 634384510718844761159, 0)

private def data193_10_cert : {o : Record // Valid o} :=
  ⟨data193_10, finish data193_10 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_10_s0.property data193_10_s1.property) data193_10_s2.property) data193_10_s3.property) data193_10_s4.property) data193_10_s5.property) (by decide +kernel)⟩

private def data193_11_s0 : {v : ℕ // Piece 1298054391195577640625 991043377939946727914 2147483648 817028537172585471209 v} :=
  ⟨1, certify 1298054391195577640625 991043377939946727914 2147483648 817028537172585471209 1 (by decide +kernel)⟩

private def data193_11_s1 : {v : ℕ // Piece 1298054391195577640625 817028537172585471209 2147483648 867028697471615923979 v} :=
  ⟨1, certify 1298054391195577640625 817028537172585471209 2147483648 867028697471615923979 1 (by decide +kernel)⟩

private def data193_11_s2 : {v : ℕ // Piece 1298054391195577640625 867028697471615923979 2147483648 365849897193499220474 v} :=
  ⟨1, certify 1298054391195577640625 867028697471615923979 2147483648 365849897193499220474 1 (by decide +kernel)⟩

private def data193_11_s3 : {v : ℕ // Piece 1298054391195577640625 365849897193499220474 2147483648 830825370860308678694 v} :=
  ⟨1, certify 1298054391195577640625 365849897193499220474 2147483648 830825370860308678694 1 (by decide +kernel)⟩

private def data193_11_s4 : {v : ℕ // Piece 1298054391195577640625 830825370860308678694 2147483648 2834636650391484764 v} :=
  ⟨0, certify 1298054391195577640625 830825370860308678694 2147483648 2834636650391484764 0 (by decide +kernel)⟩

private def data193_11_s5 : {v : ℕ // Piece 1298054391195577640625 2834636650391484764 1081265113 837002816721572231563 v} :=
  ⟨0, certify 1298054391195577640625 2834636650391484764 1081265113 837002816721572231563 0 (by decide +kernel)⟩

private def data193_11 : Record := (1298054391195577640625, 991043377939946727914, 11818683353, 837002816721572231563, 0)

private def data193_11_cert : {o : Record // Valid o} :=
  ⟨data193_11, finish data193_11 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_11_s0.property data193_11_s1.property) data193_11_s2.property) data193_11_s3.property) data193_11_s4.property) data193_11_s5.property) (by decide +kernel)⟩

private def data193_12_s0 : {v : ℕ // Piece 1298054391195577640625 729772724914093522063 2147483648 157136924736068796328 v} :=
  ⟨1, certify 1298054391195577640625 729772724914093522063 2147483648 157136924736068796328 1 (by decide +kernel)⟩

private def data193_12_s1 : {v : ℕ // Piece 1298054391195577640625 157136924736068796328 2147483648 1296811045376251044793 v} :=
  ⟨0, certify 1298054391195577640625 157136924736068796328 2147483648 1296811045376251044793 0 (by decide +kernel)⟩

private def data193_12_s2 : {v : ℕ // Piece 1298054391195577640625 1296811045376251044793 2147483648 1172831389219729568458 v} :=
  ⟨1, certify 1298054391195577640625 1296811045376251044793 2147483648 1172831389219729568458 1 (by decide +kernel)⟩

private def data193_12_s3 : {v : ℕ // Piece 1298054391195577640625 1172831389219729568458 2147483648 334209719767602510823 v} :=
  ⟨0, certify 1298054391195577640625 1172831389219729568458 2147483648 334209719767602510823 0 (by decide +kernel)⟩

private def data193_12_s4 : {v : ℕ // Piece 1298054391195577640625 334209719767602510823 2147483648 454103362162580820388 v} :=
  ⟨1, certify 1298054391195577640625 334209719767602510823 2147483648 454103362162580820388 1 (by decide +kernel)⟩

private def data193_12_s5 : {v : ℕ // Piece 1298054391195577640625 454103362162580820388 1081265113 932066959832822321996 v} :=
  ⟨1, certify 1298054391195577640625 454103362162580820388 1081265113 932066959832822321996 1 (by decide +kernel)⟩

private def data193_12 : Record := (1298054391195577640625, 729772724914093522063, 11818683353, 932066959832822321996, 0)

private def data193_12_cert : {o : Record // Valid o} :=
  ⟨data193_12, finish data193_12 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_12_s0.property data193_12_s1.property) data193_12_s2.property) data193_12_s3.property) data193_12_s4.property) data193_12_s5.property) (by decide +kernel)⟩

private def data193_13_s0 : {v : ℕ // Piece 1298054391195577640625 533422042318620058676 2147483648 1126711397382262609331 v} :=
  ⟨1, certify 1298054391195577640625 533422042318620058676 2147483648 1126711397382262609331 1 (by decide +kernel)⟩

private def data193_13_s1 : {v : ℕ // Piece 1298054391195577640625 1126711397382262609331 2147483648 1017632184788180094011 v} :=
  ⟨0, certify 1298054391195577640625 1126711397382262609331 2147483648 1017632184788180094011 0 (by decide +kernel)⟩

private def data193_13_s2 : {v : ℕ // Piece 1298054391195577640625 1017632184788180094011 2147483648 814125051635490386591 v} :=
  ⟨1, certify 1298054391195577640625 1017632184788180094011 2147483648 814125051635490386591 1 (by decide +kernel)⟩

private def data193_13_s3 : {v : ℕ // Piece 1298054391195577640625 814125051635490386591 2147483648 527623727195682342821 v} :=
  ⟨1, certify 1298054391195577640625 814125051635490386591 2147483648 527623727195682342821 1 (by decide +kernel)⟩

private def data193_13_s4 : {v : ℕ // Piece 1298054391195577640625 527623727195682342821 2147483648 1187694070762678631576 v} :=
  ⟨0, certify 1298054391195577640625 527623727195682342821 2147483648 1187694070762678631576 0 (by decide +kernel)⟩

private def data193_13_s5 : {v : ℕ // Piece 1298054391195577640625 1187694070762678631576 1081265113 806669814720071080717 v} :=
  ⟨0, certify 1298054391195577640625 1187694070762678631576 1081265113 806669814720071080717 0 (by decide +kernel)⟩

private def data193_13 : Record := (1298054391195577640625, 533422042318620058676, 11818683353, 806669814720071080717, 1)

private def data193_13_cert : {o : Record // Valid o} :=
  ⟨data193_13, finish data193_13 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_13_s0.property data193_13_s1.property) data193_13_s2.property) data193_13_s3.property) data193_13_s4.property) data193_13_s5.property) (by decide +kernel)⟩

private def data193_14_s0 : {v : ℕ // Piece 1298054391195577640625 1078552097541454152607 2147483648 412041330834397263442 v} :=
  ⟨0, certify 1298054391195577640625 1078552097541454152607 2147483648 412041330834397263442 0 (by decide +kernel)⟩

private def data193_14_s1 : {v : ℕ // Piece 1298054391195577640625 412041330834397263442 2147483648 349326018846544271827 v} :=
  ⟨1, certify 1298054391195577640625 412041330834397263442 2147483648 349326018846544271827 1 (by decide +kernel)⟩

private def data193_14_s2 : {v : ℕ // Piece 1298054391195577640625 349326018846544271827 2147483648 1296044926330741404262 v} :=
  ⟨1, certify 1298054391195577640625 349326018846544271827 2147483648 1296044926330741404262 1 (by decide +kernel)⟩

private def data193_14_s3 : {v : ℕ // Piece 1298054391195577640625 1296044926330741404262 2147483648 1119309020925117713497 v} :=
  ⟨1, certify 1298054391195577640625 1296044926330741404262 2147483648 1119309020925117713497 1 (by decide +kernel)⟩

private def data193_14_s4 : {v : ℕ // Piece 1298054391195577640625 1119309020925117713497 2147483648 463169940454347022282 v} :=
  ⟨1, certify 1298054391195577640625 1119309020925117713497 2147483648 463169940454347022282 1 (by decide +kernel)⟩

private def data193_14_s5 : {v : ℕ // Piece 1298054391195577640625 463169940454347022282 1081265113 965928706085610458144 v} :=
  ⟨1, certify 1298054391195577640625 463169940454347022282 1081265113 965928706085610458144 1 (by decide +kernel)⟩

private def data193_14 : Record := (1298054391195577640625, 1078552097541454152607, 11818683353, 965928706085610458144, 1)

private def data193_14_cert : {o : Record // Valid o} :=
  ⟨data193_14, finish data193_14 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_14_s0.property data193_14_s1.property) data193_14_s2.property) data193_14_s3.property) data193_14_s4.property) data193_14_s5.property) (by decide +kernel)⟩

private def data193_15_s0 : {v : ℕ // Piece 1298054391195577640625 158591679914657300849 2147483648 863605641785484576569 v} :=
  ⟨1, certify 1298054391195577640625 158591679914657300849 2147483648 863605641785484576569 1 (by decide +kernel)⟩

private def data193_15_s1 : {v : ℕ // Piece 1298054391195577640625 863605641785484576569 2147483648 608225151956559381389 v} :=
  ⟨1, certify 1298054391195577640625 863605641785484576569 2147483648 608225151956559381389 1 (by decide +kernel)⟩

private def data193_15_s2 : {v : ℕ // Piece 1298054391195577640625 608225151956559381389 2147483648 743772723667576453934 v} :=
  ⟨0, certify 1298054391195577640625 608225151956559381389 2147483648 743772723667576453934 0 (by decide +kernel)⟩

private def data193_15_s3 : {v : ℕ // Piece 1298054391195577640625 743772723667576453934 2147483648 1041210870241537597829 v} :=
  ⟨0, certify 1298054391195577640625 743772723667576453934 2147483648 1041210870241537597829 0 (by decide +kernel)⟩

private def data193_15_s4 : {v : ℕ // Piece 1298054391195577640625 1041210870241537597829 2147483648 437679859398236850449 v} :=
  ⟨0, certify 1298054391195577640625 1041210870241537597829 2147483648 437679859398236850449 0 (by decide +kernel)⟩

private def data193_15_s5 : {v : ℕ // Piece 1298054391195577640625 437679859398236850449 1081265113 661591825569048030583 v} :=
  ⟨1, certify 1298054391195577640625 437679859398236850449 1081265113 661591825569048030583 1 (by decide +kernel)⟩

private def data193_15 : Record := (1298054391195577640625, 158591679914657300849, 11818683353, 661591825569048030583, 1)

private def data193_15_cert : {o : Record // Valid o} :=
  ⟨data193_15, finish data193_15 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_15_s0.property data193_15_s1.property) data193_15_s2.property) data193_15_s3.property) data193_15_s4.property) data193_15_s5.property) (by decide +kernel)⟩

private def data193_16_s0 : {v : ℕ // Piece 1298054391195577640625 1285206024659855954998 2147483648 86866784985130874188 v} :=
  ⟨0, certify 1298054391195577640625 1285206024659855954998 2147483648 86866784985130874188 0 (by decide +kernel)⟩

private def data193_16_s1 : {v : ℕ // Piece 1298054391195577640625 86866784985130874188 2147483648 415030170640640837203 v} :=
  ⟨0, certify 1298054391195577640625 86866784985130874188 2147483648 415030170640640837203 0 (by decide +kernel)⟩

private def data193_16_s2 : {v : ℕ // Piece 1298054391195577640625 415030170640640837203 2147483648 648547651334616905668 v} :=
  ⟨1, certify 1298054391195577640625 415030170640640837203 2147483648 648547651334616905668 1 (by decide +kernel)⟩

private def data193_16_s3 : {v : ℕ // Piece 1298054391195577640625 648547651334616905668 2147483648 705678165101332052458 v} :=
  ⟨0, certify 1298054391195577640625 648547651334616905668 2147483648 705678165101332052458 0 (by decide +kernel)⟩

private def data193_16_s4 : {v : ℕ // Piece 1298054391195577640625 705678165101332052458 2147483648 1262800681333144764823 v} :=
  ⟨1, certify 1298054391195577640625 705678165101332052458 2147483648 1262800681333144764823 1 (by decide +kernel)⟩

private def data193_16_s5 : {v : ℕ // Piece 1298054391195577640625 1262800681333144764823 1081265113 305862879112315084766 v} :=
  ⟨1, certify 1298054391195577640625 1262800681333144764823 1081265113 305862879112315084766 1 (by decide +kernel)⟩

private def data193_16 : Record := (1298054391195577640625, 1285206024659855954998, 11818683353, 305862879112315084766, 1)

private def data193_16_cert : {o : Record // Valid o} :=
  ⟨data193_16, finish data193_16 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_16_s0.property data193_16_s1.property) data193_16_s2.property) data193_16_s3.property) data193_16_s4.property) data193_16_s5.property) (by decide +kernel)⟩

private def data193_17_s0 : {v : ℕ // Piece 1298054391195577640625 447571496989496670581 2147483648 290225030345854195886 v} :=
  ⟨0, certify 1298054391195577640625 447571496989496670581 2147483648 290225030345854195886 0 (by decide +kernel)⟩

private def data193_17_s1 : {v : ℕ // Piece 1298054391195577640625 290225030345854195886 2147483648 1191763460891239513466 v} :=
  ⟨1, certify 1298054391195577640625 290225030345854195886 2147483648 1191763460891239513466 1 (by decide +kernel)⟩

private def data193_17_s2 : {v : ℕ // Piece 1298054391195577640625 1191763460891239513466 2147483648 252071566818596510321 v} :=
  ⟨0, certify 1298054391195577640625 1191763460891239513466 2147483648 252071566818596510321 0 (by decide +kernel)⟩

private def data193_17_s3 : {v : ℕ // Piece 1298054391195577640625 252071566818596510321 2147483648 973532104376071886576 v} :=
  ⟨1, certify 1298054391195577640625 252071566818596510321 2147483648 973532104376071886576 1 (by decide +kernel)⟩

private def data193_17_s4 : {v : ℕ // Piece 1298054391195577640625 973532104376071886576 2147483648 910851185331362783606 v} :=
  ⟨0, certify 1298054391195577640625 973532104376071886576 2147483648 910851185331362783606 0 (by decide +kernel)⟩

private def data193_17_s5 : {v : ℕ // Piece 1298054391195577640625 910851185331362783606 1081265113 129188425222426532977 v} :=
  ⟨1, certify 1298054391195577640625 910851185331362783606 1081265113 129188425222426532977 1 (by decide +kernel)⟩

private def data193_17 : Record := (1298054391195577640625, 447571496989496670581, 11818683353, 129188425222426532977, 1)

private def data193_17_cert : {o : Record // Valid o} :=
  ⟨data193_17, finish data193_17 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_17_s0.property data193_17_s1.property) data193_17_s2.property) data193_17_s3.property) data193_17_s4.property) data193_17_s5.property) (by decide +kernel)⟩

private def data193_18_s0 : {v : ℕ // Piece 1298054391195577640625 257712197716584730692 2147483648 589823321070657834702 v} :=
  ⟨0, certify 1298054391195577640625 257712197716584730692 2147483648 589823321070657834702 0 (by decide +kernel)⟩

private def data193_18_s1 : {v : ℕ // Piece 1298054391195577640625 589823321070657834702 2147483648 608165845273550712762 v} :=
  ⟨0, certify 1298054391195577640625 589823321070657834702 2147483648 608165845273550712762 0 (by decide +kernel)⟩

private def data193_18_s2 : {v : ℕ // Piece 1298054391195577640625 608165845273550712762 2147483648 140630811565473073872 v} :=
  ⟨0, certify 1298054391195577640625 608165845273550712762 2147483648 140630811565473073872 0 (by decide +kernel)⟩

private def data193_18_s3 : {v : ℕ // Piece 1298054391195577640625 140630811565473073872 2147483648 1001371965025764959532 v} :=
  ⟨0, certify 1298054391195577640625 140630811565473073872 2147483648 1001371965025764959532 0 (by decide +kernel)⟩

private def data193_18_s4 : {v : ℕ // Piece 1298054391195577640625 1001371965025764959532 2147483648 1207689147391626687492 v} :=
  ⟨1, certify 1298054391195577640625 1001371965025764959532 2147483648 1207689147391626687492 1 (by decide +kernel)⟩

private def data193_18_s5 : {v : ℕ // Piece 1298054391195577640625 1207689147391626687492 1081265113 388219989407220469089 v} :=
  ⟨1, certify 1298054391195577640625 1207689147391626687492 1081265113 388219989407220469089 1 (by decide +kernel)⟩

private def data193_18 : Record := (1298054391195577640625, 257712197716584730692, 11818683353, 388219989407220469089, 0)

private def data193_18_cert : {o : Record // Valid o} :=
  ⟨data193_18, finish data193_18 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_18_s0.property data193_18_s1.property) data193_18_s2.property) data193_18_s3.property) data193_18_s4.property) data193_18_s5.property) (by decide +kernel)⟩

private def data193_19_s0 : {v : ℕ // Piece 1298054391195577640625 1039850077186806297444 2147483648 220288011449200900389 v} :=
  ⟨0, certify 1298054391195577640625 1039850077186806297444 2147483648 220288011449200900389 0 (by decide +kernel)⟩

private def data193_19_s1 : {v : ℕ // Piece 1298054391195577640625 220288011449200900389 2147483648 7439473437171027309 v} :=
  ⟨1, certify 1298054391195577640625 220288011449200900389 2147483648 7439473437171027309 1 (by decide +kernel)⟩

private def data193_19_s2 : {v : ℕ // Piece 1298054391195577640625 7439473437171027309 2147483648 525744581633423278704 v} :=
  ⟨0, certify 1298054391195577640625 7439473437171027309 2147483648 525744581633423278704 0 (by decide +kernel)⟩

private def data193_19_s3 : {v : ℕ // Piece 1298054391195577640625 525744581633423278704 2147483648 498664340522817848199 v} :=
  ⟨1, certify 1298054391195577640625 525744581633423278704 2147483648 498664340522817848199 1 (by decide +kernel)⟩

private def data193_19_s4 : {v : ℕ // Piece 1298054391195577640625 498664340522817848199 2147483648 1243077106083488503794 v} :=
  ⟨1, certify 1298054391195577640625 498664340522817848199 2147483648 1243077106083488503794 1 (by decide +kernel)⟩

private def data193_19_s5 : {v : ℕ // Piece 1298054391195577640625 1243077106083488503794 1081265113 544536809234461866573 v} :=
  ⟨1, certify 1298054391195577640625 1243077106083488503794 1081265113 544536809234461866573 1 (by decide +kernel)⟩

private def data193_19 : Record := (1298054391195577640625, 1039850077186806297444, 11818683353, 544536809234461866573, 0)

private def data193_19_cert : {o : Record // Valid o} :=
  ⟨data193_19, finish data193_19 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_19_s0.property data193_19_s1.property) data193_19_s2.property) data193_19_s3.property) data193_19_s4.property) data193_19_s5.property) (by decide +kernel)⟩

private def data193_20_s0 : {v : ℕ // Piece 1298054391195577640625 740993280559383961782 2147483648 709492867160833882242 v} :=
  ⟨1, certify 1298054391195577640625 740993280559383961782 2147483648 709492867160833882242 1 (by decide +kernel)⟩

private def data193_20_s1 : {v : ℕ // Piece 1298054391195577640625 709492867160833882242 2147483648 498515466173268504627 v} :=
  ⟨1, certify 1298054391195577640625 709492867160833882242 2147483648 498515466173268504627 1 (by decide +kernel)⟩

private def data193_20_s2 : {v : ℕ // Piece 1298054391195577640625 498515466173268504627 2147483648 1271780556951923624187 v} :=
  ⟨1, certify 1298054391195577640625 498515466173268504627 2147483648 1271780556951923624187 1 (by decide +kernel)⟩

private def data193_20_s3 : {v : ℕ // Piece 1298054391195577640625 1271780556951923624187 2147483648 882273685690164721797 v} :=
  ⟨0, certify 1298054391195577640625 1271780556951923624187 2147483648 882273685690164721797 0 (by decide +kernel)⟩

private def data193_20_s4 : {v : ℕ // Piece 1298054391195577640625 882273685690164721797 2147483648 420305163142616735832 v} :=
  ⟨1, certify 1298054391195577640625 882273685690164721797 2147483648 420305163142616735832 1 (by decide +kernel)⟩

private def data193_20_s5 : {v : ℕ // Piece 1298054391195577640625 420305163142616735832 1081265113 272958821919856631619 v} :=
  ⟨1, certify 1298054391195577640625 420305163142616735832 1081265113 272958821919856631619 1 (by decide +kernel)⟩

private def data193_20 : Record := (1298054391195577640625, 740993280559383961782, 11818683353, 272958821919856631619, 1)

private def data193_20_cert : {o : Record // Valid o} :=
  ⟨data193_20, finish data193_20 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_20_s0.property data193_20_s1.property) data193_20_s2.property) data193_20_s3.property) data193_20_s4.property) data193_20_s5.property) (by decide +kernel)⟩

private def data193_21_s0 : {v : ℕ // Piece 1298054391195577640625 473111408471912592975 2147483648 659409754276233404100 v} :=
  ⟨0, certify 1298054391195577640625 473111408471912592975 2147483648 659409754276233404100 0 (by decide +kernel)⟩

private def data193_21_s1 : {v : ℕ // Piece 1298054391195577640625 659409754276233404100 2147483648 52709085376013767725 v} :=
  ⟨0, certify 1298054391195577640625 659409754276233404100 2147483648 52709085376013767725 0 (by decide +kernel)⟩

private def data193_21_s2 : {v : ℕ // Piece 1298054391195577640625 52709085376013767725 2147483648 336211837183440805725 v} :=
  ⟨1, certify 1298054391195577640625 52709085376013767725 2147483648 336211837183440805725 1 (by decide +kernel)⟩

private def data193_21_s3 : {v : ℕ // Piece 1298054391195577640625 336211837183440805725 2147483648 552586007910050046225 v} :=
  ⟨0, certify 1298054391195577640625 336211837183440805725 2147483648 552586007910050046225 0 (by decide +kernel)⟩

private def data193_21_s4 : {v : ℕ // Piece 1298054391195577640625 552586007910050046225 2147483648 775949412571840173600 v} :=
  ⟨0, certify 1298054391195577640625 552586007910050046225 2147483648 775949412571840173600 0 (by decide +kernel)⟩

private def data193_21_s5 : {v : ℕ // Piece 1298054391195577640625 775949412571840173600 1081265113 48346019407939268700 v} :=
  ⟨1, certify 1298054391195577640625 775949412571840173600 1081265113 48346019407939268700 1 (by decide +kernel)⟩

private def data193_21 : Record := (1298054391195577640625, 473111408471912592975, 11818683353, 48346019407939268700, 0)

private def data193_21_cert : {o : Record // Valid o} :=
  ⟨data193_21, finish data193_21 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_21_s0.property data193_21_s1.property) data193_21_s2.property) data193_21_s3.property) data193_21_s4.property) data193_21_s5.property) (by decide +kernel)⟩

private def data193_22_s0 : {v : ℕ // Piece 1298054391195577640625 896050852189138801125 2147483648 602261591101848850500 v} :=
  ⟨0, certify 1298054391195577640625 896050852189138801125 2147483648 602261591101848850500 0 (by decide +kernel)⟩

private def data193_22_s1 : {v : ℕ // Piece 1298054391195577640625 602261591101848850500 2147483648 69833544012544428000 v} :=
  ⟨1, certify 1298054391195577640625 602261591101848850500 2147483648 69833544012544428000 1 (by decide +kernel)⟩

private def data193_22_s2 : {v : ℕ // Piece 1298054391195577640625 69833544012544428000 2147483648 560831749635305689875 v} :=
  ⟨0, certify 1298054391195577640625 69833544012544428000 2147483648 560831749635305689875 0 (by decide +kernel)⟩

private def data193_22_s3 : {v : ℕ // Piece 1298054391195577640625 560831749635305689875 2147483648 819681277064970651750 v} :=
  ⟨0, certify 1298054391195577640625 560831749635305689875 2147483648 819681277064970651750 0 (by decide +kernel)⟩

private def data193_22_s4 : {v : ℕ // Piece 1298054391195577640625 819681277064970651750 2147483648 1006599978544552735500 v} :=
  ⟨0, certify 1298054391195577640625 819681277064970651750 2147483648 1006599978544552735500 0 (by decide +kernel)⟩

private def data193_22_s5 : {v : ℕ // Piece 1298054391195577640625 1006599978544552735500 1081265113 99915229410806325375 v} :=
  ⟨0, certify 1298054391195577640625 1006599978544552735500 1081265113 99915229410806325375 0 (by decide +kernel)⟩

private def data193_22 : Record := (1298054391195577640625, 896050852189138801125, 11818683353, 99915229410806325375, 1)

private def data193_22_cert : {o : Record // Valid o} :=
  ⟨data193_22, finish data193_22 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_22_s0.property data193_22_s1.property) data193_22_s2.property) data193_22_s3.property) data193_22_s4.property) data193_22_s5.property) (by decide +kernel)⟩

private def data193_23_s0 : {v : ℕ // Piece 1298054391195577640625 550071992980828119375 2147483648 1040275922576513450625 v} :=
  ⟨0, certify 1298054391195577640625 550071992980828119375 2147483648 1040275922576513450625 0 (by decide +kernel)⟩

private def data193_23_s1 : {v : ℕ // Piece 1298054391195577640625 1040275922576513450625 2147483648 760029321835696578750 v} :=
  ⟨0, certify 1298054391195577640625 1040275922576513450625 2147483648 760029321835696578750 0 (by decide +kernel)⟩

private def data193_23_s2 : {v : ℕ // Piece 1298054391195577640625 760029321835696578750 2147483648 481061673019272988125 v} :=
  ⟨1, certify 1298054391195577640625 760029321835696578750 2147483648 481061673019272988125 1 (by decide +kernel)⟩

private def data193_23_s3 : {v : ℕ // Piece 1298054391195577640625 481061673019272988125 2147483648 122735190688141381875 v} :=
  ⟨0, certify 1298054391195577640625 481061673019272988125 2147483648 122735190688141381875 0 (by decide +kernel)⟩

private def data193_23_s4 : {v : ℕ // Piece 1298054391195577640625 122735190688141381875 2147483648 79013246412641900625 v} :=
  ⟨1, certify 1298054391195577640625 122735190688141381875 2147483648 79013246412641900625 1 (by decide +kernel)⟩

private def data193_23_s5 : {v : ℕ // Piece 1298054391195577640625 79013246412641900625 1081265113 418242410726189529375 v} :=
  ⟨0, certify 1298054391195577640625 79013246412641900625 1081265113 418242410726189529375 0 (by decide +kernel)⟩

private def data193_23 : Record := (1298054391195577640625, 550071992980828119375, 11818683353, 418242410726189529375, 0)

private def data193_23_cert : {o : Record // Valid o} :=
  ⟨data193_23, finish data193_23 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_23_s0.property data193_23_s1.property) data193_23_s2.property) data193_23_s3.property) data193_23_s4.property) data193_23_s5.property) (by decide +kernel)⟩

private def data193_24_s0 : {v : ℕ // Piece 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 v} :=
  ⟨0, certify 1298054391195577640625 447785878072356573750 2147483648 889229762448047645625 0 (by decide +kernel)⟩

private def data193_24_s1 : {v : ℕ // Piece 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 v} :=
  ⟨1, certify 1298054391195577640625 889229762448047645625 2147483648 1124571940820921092500 1 (by decide +kernel)⟩

private def data193_24_s2 : {v : ℕ // Piece 1298054391195577640625 1124571940820921092500 2147483648 989372466929229508125 v} :=
  ⟨1, certify 1298054391195577640625 1124571940820921092500 2147483648 989372466929229508125 1 (by decide +kernel)⟩

private def data193_24_s3 : {v : ℕ // Piece 1298054391195577640625 989372466929229508125 2147483648 34649534729467783125 v} :=
  ⟨0, certify 1298054391195577640625 989372466929229508125 2147483648 34649534729467783125 0 (by decide +kernel)⟩

private def data193_24_s4 : {v : ℕ // Piece 1298054391195577640625 34649534729467783125 2147483648 585571679507701136250 v} :=
  ⟨0, certify 1298054391195577640625 34649534729467783125 2147483648 585571679507701136250 0 (by decide +kernel)⟩

private def data193_24_s5 : {v : ℕ // Piece 1298054391195577640625 585571679507701136250 1081265113 645764822816085472500 v} :=
  ⟨0, certify 1298054391195577640625 585571679507701136250 1081265113 645764822816085472500 0 (by decide +kernel)⟩

private def data193_24 : Record := (1298054391195577640625, 447785878072356573750, 11818683353, 645764822816085472500, 0)

private def data193_24_cert : {o : Record // Valid o} :=
  ⟨data193_24, finish data193_24 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_24_s0.property data193_24_s1.property) data193_24_s2.property) data193_24_s3.property) data193_24_s4.property) data193_24_s5.property) (by decide +kernel)⟩

private def data193_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data193_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 1 (by decide +kernel)⟩

private def data193_25_s2 : {v : ℕ // Piece 1298054391195577640625 528836974190790890625 2147483648 817293505567585921875 v} :=
  ⟨0, certify 1298054391195577640625 528836974190790890625 2147483648 817293505567585921875 0 (by decide +kernel)⟩

private def data193_25_s3 : {v : ℕ // Piece 1298054391195577640625 817293505567585921875 2147483648 673065239879188406250 v} :=
  ⟨0, certify 1298054391195577640625 817293505567585921875 2147483648 673065239879188406250 0 (by decide +kernel)⟩

private def data193_25_s4 : {v : ℕ // Piece 1298054391195577640625 673065239879188406250 2147483648 96152177125598343750 v} :=
  ⟨0, certify 1298054391195577640625 673065239879188406250 2147483648 96152177125598343750 0 (by decide +kernel)⟩

private def data193_25_s5 : {v : ℕ // Piece 1298054391195577640625 96152177125598343750 1081265113 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 96152177125598343750 1081265113 192304354251196687500 0 (by decide +kernel)⟩

private def data193_25 : Record := (1298054391195577640625, 1249978302632778468750, 11818683353, 192304354251196687500, 0)

private def data193_25_cert : {o : Record // Valid o} :=
  ⟨data193_25, finish data193_25 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data193_25_s0.property data193_25_s1.property) data193_25_s2.property) data193_25_s3.property) data193_25_s4.property) data193_25_s5.property) (by decide +kernel)⟩


private def runs193 : List Record := [data193_0, data193_1, data193_2, data193_3, data193_4, data193_5, data193_6, data193_7, data193_8, data193_9, data193_10, data193_11, data193_12, data193_13, data193_14, data193_15, data193_16, data193_17, data193_18, data193_19, data193_20, data193_21, data193_22, data193_23, data193_24, data193_25]

private lemma cert193 : ∀ o ∈ runs193, Valid o :=
  valid_cons (o := data193_0) data193_0_cert.property (
    valid_cons (o := data193_1) data193_1_cert.property (
    valid_cons (o := data193_2) data193_2_cert.property (
    valid_cons (o := data193_3) data193_3_cert.property (
    valid_cons (o := data193_4) data193_4_cert.property (
    valid_cons (o := data193_5) data193_5_cert.property (
    valid_cons (o := data193_6) data193_6_cert.property (
    valid_cons (o := data193_7) data193_7_cert.property (
    valid_cons (o := data193_8) data193_8_cert.property (
    valid_cons (o := data193_9) data193_9_cert.property (
    valid_cons (o := data193_10) data193_10_cert.property (
    valid_cons (o := data193_11) data193_11_cert.property (
    valid_cons (o := data193_12) data193_12_cert.property (
    valid_cons (o := data193_13) data193_13_cert.property (
    valid_cons (o := data193_14) data193_14_cert.property (
    valid_cons (o := data193_15) data193_15_cert.property (
    valid_cons (o := data193_16) data193_16_cert.property (
    valid_cons (o := data193_17) data193_17_cert.property (
    valid_cons (o := data193_18) data193_18_cert.property (
    valid_cons (o := data193_19) data193_19_cert.property (
    valid_cons (o := data193_20) data193_20_cert.property (
    valid_cons (o := data193_21) data193_21_cert.property (
    valid_cons (o := data193_22) data193_22_cert.property (
    valid_cons (o := data193_23) data193_23_cert.property (
    valid_cons (o := data193_24) data193_24_cert.property (
    valid_cons (o := data193_25) data193_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row193 : Covered 193 :=
  col27 193 (by decide) runs193 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert193 (by decide +kernel)

private def data199_0_s0 : {v : ℕ // Piece 9086380738369043484375 1 2147483648 7076584807945133256031 v} :=
  ⟨0, certify 9086380738369043484375 1 2147483648 7076584807945133256031 0 (by decide +kernel)⟩

private def data199_0_s1 : {v : ℕ // Piece 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 v} :=
  ⟨1, certify 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 1 (by decide +kernel)⟩

private def data199_0_s2 : {v : ℕ // Piece 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 v} :=
  ⟨0, certify 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 0 (by decide +kernel)⟩

private def data199_0_s3 : {v : ℕ // Piece 9086380738369043484375 7618327556928877999666 2147483648 4547796681859687157521 v} :=
  ⟨1, certify 9086380738369043484375 7618327556928877999666 2147483648 4547796681859687157521 1 (by decide +kernel)⟩

private def data199_0_s4 : {v : ℕ // Piece 9086380738369043484375 4547796681859687157521 2147483648 5939806521278002087276 v} :=
  ⟨0, certify 9086380738369043484375 4547796681859687157521 2147483648 5939806521278002087276 0 (by decide +kernel)⟩

private def data199_0_s5 : {v : ℕ // Piece 9086380738369043484375 5939806521278002087276 1448681113 1893606373836184820117 v} :=
  ⟨1, certify 9086380738369043484375 5939806521278002087276 1448681113 1893606373836184820117 1 (by decide +kernel)⟩

private def data199_0 : Record := (9086380738369043484375, 1, 12186099353, 1893606373836184820117, 1)

private def data199_0_cert : {o : Record // Valid o} :=
  ⟨data199_0, finish data199_0 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_0_s0.property data199_0_s1.property) data199_0_s2.property) data199_0_s3.property) data199_0_s4.property) data199_0_s5.property) (by decide +kernel)⟩

private def data199_1_s0 : {v : ℕ // Piece 9086380738369043484375 543745232932095619079 2147483648 8130257696925952899824 v} :=
  ⟨1, certify 9086380738369043484375 543745232932095619079 2147483648 8130257696925952899824 1 (by decide +kernel)⟩

private def data199_1_s1 : {v : ℕ // Piece 9086380738369043484375 8130257696925952899824 2147483648 7488351443805395385419 v} :=
  ⟨0, certify 9086380738369043484375 8130257696925952899824 2147483648 7488351443805395385419 0 (by decide +kernel)⟩

private def data199_1_s2 : {v : ℕ // Piece 9086380738369043484375 7488351443805395385419 2147483648 8101914897292555321364 v} :=
  ⟨0, certify 9086380738369043484375 7488351443805395385419 2147483648 8101914897292555321364 0 (by decide +kernel)⟩

private def data199_1_s3 : {v : ℕ // Piece 9086380738369043484375 8101914897292555321364 2147483648 4689251599368955708784 v} :=
  ⟨0, certify 9086380738369043484375 8101914897292555321364 2147483648 4689251599368955708784 0 (by decide +kernel)⟩

private def data199_1_s4 : {v : ℕ // Piece 9086380738369043484375 4689251599368955708784 2147483648 5076502657317362082554 v} :=
  ⟨0, certify 9086380738369043484375 4689251599368955708784 2147483648 5076502657317362082554 0 (by decide +kernel)⟩

private def data199_1_s5 : {v : ℕ // Piece 9086380738369043484375 5076502657317362082554 1448681113 2977556702166419165368 v} :=
  ⟨1, certify 9086380738369043484375 5076502657317362082554 1448681113 2977556702166419165368 1 (by decide +kernel)⟩

private def data199_1 : Record := (9086380738369043484375, 543745232932095619079, 12186099353, 2977556702166419165368, 0)

private def data199_1_cert : {o : Record // Valid o} :=
  ⟨data199_1, finish data199_1 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_1_s0.property data199_1_s1.property) data199_1_s2.property) data199_1_s3.property) data199_1_s4.property) data199_1_s5.property) (by decide +kernel)⟩

private def data199_2_s0 : {v : ℕ // Piece 9086380738369043484375 6848463458026221263080 2147483648 7495993956766628916730 v} :=
  ⟨0, certify 9086380738369043484375 6848463458026221263080 2147483648 7495993956766628916730 0 (by decide +kernel)⟩

private def data199_2_s1 : {v : ℕ // Piece 9086380738369043484375 7495993956766628916730 2147483648 8658405327798640189255 v} :=
  ⟨0, certify 9086380738369043484375 7495993956766628916730 2147483648 8658405327798640189255 0 (by decide +kernel)⟩

private def data199_2_s2 : {v : ℕ // Piece 9086380738369043484375 8658405327798640189255 2147483648 3755441612933509646905 v} :=
  ⟨1, certify 9086380738369043484375 8658405327798640189255 2147483648 3755441612933509646905 1 (by decide +kernel)⟩

private def data199_2_s3 : {v : ℕ // Piece 9086380738369043484375 3755441612933509646905 2147483648 7723083839711632968430 v} :=
  ⟨1, certify 9086380738369043484375 3755441612933509646905 2147483648 7723083839711632968430 1 (by decide +kernel)⟩

private def data199_2_s4 : {v : ℕ // Piece 9086380738369043484375 7723083839711632968430 2147483648 994285966256578163830 v} :=
  ⟨0, certify 9086380738369043484375 7723083839711632968430 2147483648 994285966256578163830 0 (by decide +kernel)⟩

private def data199_2_s5 : {v : ℕ // Piece 9086380738369043484375 994285966256578163830 1448681113 1418753745659472520985 v} :=
  ⟨1, certify 9086380738369043484375 994285966256578163830 1448681113 1418753745659472520985 1 (by decide +kernel)⟩

private def data199_2 : Record := (9086380738369043484375, 6848463458026221263080, 12186099353, 1418753745659472520985, 1)

private def data199_2_cert : {o : Record // Valid o} :=
  ⟨data199_2, finish data199_2 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_2_s0.property data199_2_s1.property) data199_2_s2.property) data199_2_s3.property) data199_2_s4.property) data199_2_s5.property) (by decide +kernel)⟩

private def data199_3_s0 : {v : ℕ // Piece 9086380738369043484375 5111997866912475976760 2147483648 3363839848800112511435 v} :=
  ⟨0, certify 9086380738369043484375 5111997866912475976760 2147483648 3363839848800112511435 0 (by decide +kernel)⟩

private def data199_3_s1 : {v : ℕ // Piece 9086380738369043484375 3363839848800112511435 2147483648 7911448546236789808235 v} :=
  ⟨1, certify 9086380738369043484375 3363839848800112511435 2147483648 7911448546236789808235 1 (by decide +kernel)⟩

private def data199_3_s2 : {v : ℕ // Piece 9086380738369043484375 7911448546236789808235 2147483648 2228536320070647355910 v} :=
  ⟨0, certify 9086380738369043484375 7911448546236789808235 2147483648 2228536320070647355910 0 (by decide +kernel)⟩

private def data199_3_s3 : {v : ℕ // Piece 9086380738369043484375 2228536320070647355910 2147483648 2670273913713155149460 v} :=
  ⟨0, certify 9086380738369043484375 2228536320070647355910 2147483648 2670273913713155149460 0 (by decide +kernel)⟩

private def data199_3_s4 : {v : ℕ // Piece 9086380738369043484375 2670273913713155149460 2147483648 6436303359561005971385 v} :=
  ⟨0, certify 9086380738369043484375 2670273913713155149460 2147483648 6436303359561005971385 0 (by decide +kernel)⟩

private def data199_3_s5 : {v : ℕ // Piece 9086380738369043484375 6436303359561005971385 1448681113 4972413932279865324670 v} :=
  ⟨0, certify 9086380738369043484375 6436303359561005971385 1448681113 4972413932279865324670 0 (by decide +kernel)⟩

private def data199_3 : Record := (9086380738369043484375, 5111997866912475976760, 12186099353, 4972413932279865324670, 1)

private def data199_3_cert : {o : Record // Valid o} :=
  ⟨data199_3, finish data199_3 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_3_s0.property data199_3_s1.property) data199_3_s2.property) data199_3_s3.property) data199_3_s4.property) data199_3_s5.property) (by decide +kernel)⟩

private def data199_4_s0 : {v : ℕ // Piece 9086380738369043484375 4822723153017720653665 2147483648 3898357209811125019240 v} :=
  ⟨1, certify 9086380738369043484375 4822723153017720653665 2147483648 3898357209811125019240 1 (by decide +kernel)⟩

private def data199_4_s1 : {v : ℕ // Piece 9086380738369043484375 3898357209811125019240 2147483648 7456842525884655723940 v} :=
  ⟨0, certify 9086380738369043484375 3898357209811125019240 2147483648 7456842525884655723940 0 (by decide +kernel)⟩

private def data199_4_s2 : {v : ℕ // Piece 9086380738369043484375 7456842525884655723940 2147483648 2303394888771623722765 v} :=
  ⟨1, certify 9086380738369043484375 7456842525884655723940 2147483648 2303394888771623722765 1 (by decide +kernel)⟩

private def data199_4_s3 : {v : ℕ // Piece 9086380738369043484375 2303394888771623722765 2147483648 3646878761802113839465 v} :=
  ⟨0, certify 9086380738369043484375 2303394888771623722765 2147483648 3646878761802113839465 0 (by decide +kernel)⟩

private def data199_4_s4 : {v : ℕ // Piece 9086380738369043484375 3646878761802113839465 2147483648 116843879320528985290 v} :=
  ⟨0, certify 9086380738369043484375 3646878761802113839465 2147483648 116843879320528985290 0 (by decide +kernel)⟩

private def data199_4_s5 : {v : ℕ // Piece 9086380738369043484375 116843879320528985290 1448681113 3811598047897159903805 v} :=
  ⟨0, certify 9086380738369043484375 116843879320528985290 1448681113 3811598047897159903805 0 (by decide +kernel)⟩

private def data199_4 : Record := (9086380738369043484375, 4822723153017720653665, 12186099353, 3811598047897159903805, 0)

private def data199_4_cert : {o : Record // Valid o} :=
  ⟨data199_4, finish data199_4 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_4_s0.property data199_4_s1.property) data199_4_s2.property) data199_4_s3.property) data199_4_s4.property) data199_4_s5.property) (by decide +kernel)⟩

private def data199_5_s0 : {v : ℕ // Piece 9086380738369043484375 3821686007805507237545 2147483648 5120852309754213321395 v} :=
  ⟨1, certify 9086380738369043484375 3821686007805507237545 2147483648 5120852309754213321395 1 (by decide +kernel)⟩

private def data199_5_s1 : {v : ℕ // Piece 9086380738369043484375 5120852309754213321395 2147483648 9023761504545015614495 v} :=
  ⟨1, certify 9086380738369043484375 5120852309754213321395 2147483648 9023761504545015614495 1 (by decide +kernel)⟩

private def data199_5_s2 : {v : ℕ // Piece 9086380738369043484375 9023761504545015614495 2147483648 8052191072728618909970 v} :=
  ⟨1, certify 9086380738369043484375 9023761504545015614495 2147483648 8052191072728618909970 1 (by decide +kernel)⟩

private def data199_5_s3 : {v : ℕ // Piece 9086380738369043484375 8052191072728618909970 2147483648 6670254343277271529070 v} :=
  ⟨0, certify 9086380738369043484375 8052191072728618909970 2147483648 6670254343277271529070 0 (by decide +kernel)⟩

private def data199_5_s4 : {v : ℕ // Piece 9086380738369043484375 6670254343277271529070 2147483648 6795210162517973336795 v} :=
  ⟨1, certify 9086380738369043484375 6670254343277271529070 2147483648 6795210162517973336795 1 (by decide +kernel)⟩

private def data199_5_s5 : {v : ℕ // Piece 9086380738369043484375 6795210162517973336795 1448681113 786259444993818911515 v} :=
  ⟨0, certify 9086380738369043484375 6795210162517973336795 1448681113 786259444993818911515 0 (by decide +kernel)⟩

private def data199_5 : Record := (9086380738369043484375, 3821686007805507237545, 12186099353, 786259444993818911515, 0)

private def data199_5_cert : {o : Record // Valid o} :=
  ⟨data199_5, finish data199_5 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_5_s0.property data199_5_s1.property) data199_5_s2.property) data199_5_s3.property) data199_5_s4.property) data199_5_s5.property) (by decide +kernel)⟩

private def data199_6_s0 : {v : ℕ // Piece 9086380738369043484375 2573242749783005999605 2147483648 7930221030250060086505 v} :=
  ⟨0, certify 9086380738369043484375 2573242749783005999605 2147483648 7930221030250060086505 0 (by decide +kernel)⟩

private def data199_6_s1 : {v : ℕ // Piece 9086380738369043484375 7930221030250060086505 2147483648 6369906600120921992905 v} :=
  ⟨0, certify 9086380738369043484375 7930221030250060086505 2147483648 6369906600120921992905 0 (by decide +kernel)⟩

private def data199_6_s2 : {v : ℕ // Piece 9086380738369043484375 6369906600120921992905 2147483648 4810023734016850850680 v} :=
  ⟨1, certify 9086380738369043484375 6369906600120921992905 2147483648 4810023734016850850680 1 (by decide +kernel)⟩

private def data199_6_s3 : {v : ℕ // Piece 9086380738369043484375 4810023734016850850680 2147483648 3775616642160809622955 v} :=
  ⟨0, certify 9086380738369043484375 4810023734016850850680 2147483648 3775616642160809622955 0 (by decide +kernel)⟩

private def data199_6_s4 : {v : ℕ // Piece 9086380738369043484375 3775616642160809622955 2147483648 8855394163883897760355 v} :=
  ⟨0, certify 9086380738369043484375 3775616642160809622955 2147483648 8855394163883897760355 0 (by decide +kernel)⟩

private def data199_6_s5 : {v : ℕ // Piece 9086380738369043484375 8855394163883897760355 1448681113 6452209816320958616285 v} :=
  ⟨0, certify 9086380738369043484375 8855394163883897760355 1448681113 6452209816320958616285 0 (by decide +kernel)⟩

private def data199_6 : Record := (9086380738369043484375, 2573242749783005999605, 12186099353, 6452209816320958616285, 1)

private def data199_6_cert : {o : Record // Valid o} :=
  ⟨data199_6, finish data199_6 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_6_s0.property data199_6_s1.property) data199_6_s2.property) data199_6_s3.property) data199_6_s4.property) data199_6_s5.property) (by decide +kernel)⟩

private def data199_7_s0 : {v : ℕ // Piece 9086380738369043484375 6342594120611982573335 2147483648 6458441686722551439635 v} :=
  ⟨1, certify 9086380738369043484375 6342594120611982573335 2147483648 6458441686722551439635 1 (by decide +kernel)⟩

private def data199_7_s1 : {v : ℕ // Piece 9086380738369043484375 6458441686722551439635 2147483648 3877394019252342126185 v} :=
  ⟨0, certify 9086380738369043484375 6458441686722551439635 2147483648 3877394019252342126185 0 (by decide +kernel)⟩

private def data199_7_s2 : {v : ℕ // Piece 9086380738369043484375 3877394019252342126185 2147483648 6164319218383022209235 v} :=
  ⟨0, certify 9086380738369043484375 3877394019252342126185 2147483648 6164319218383022209235 0 (by decide +kernel)⟩

private def data199_7_s3 : {v : ℕ // Piece 9086380738369043484375 6164319218383022209235 2147483648 8536450971750763318160 v} :=
  ⟨1, certify 9086380738369043484375 6164319218383022209235 2147483648 8536450971750763318160 1 (by decide +kernel)⟩

private def data199_7_s4 : {v : ℕ // Piece 9086380738369043484375 8536450971750763318160 2147483648 8821288614280401151085 v} :=
  ⟨0, certify 9086380738369043484375 8536450971750763318160 2147483648 8821288614280401151085 0 (by decide +kernel)⟩

private def data199_7_s5 : {v : ℕ // Piece 9086380738369043484375 8821288614280401151085 1448681113 8816281994431754811445 v} :=
  ⟨0, certify 9086380738369043484375 8821288614280401151085 1448681113 8816281994431754811445 0 (by decide +kernel)⟩

private def data199_7 : Record := (9086380738369043484375, 6342594120611982573335, 12186099353, 8816281994431754811445, 0)

private def data199_7_cert : {o : Record // Valid o} :=
  ⟨data199_7, finish data199_7 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_7_s0.property data199_7_s1.property) data199_7_s2.property) data199_7_s3.property) data199_7_s4.property) data199_7_s5.property) (by decide +kernel)⟩

private def data199_8_s0 : {v : ℕ // Piece 9086380738369043484375 5486319582467392658830 2147483648 3047090490711693950605 v} :=
  ⟨1, certify 9086380738369043484375 5486319582467392658830 2147483648 3047090490711693950605 1 (by decide +kernel)⟩

private def data199_8_s1 : {v : ℕ // Piece 9086380738369043484375 3047090490711693950605 2147483648 2309999008333888411255 v} :=
  ⟨1, certify 9086380738369043484375 3047090490711693950605 2147483648 2309999008333888411255 1 (by decide +kernel)⟩

private def data199_8_s2 : {v : ℕ // Piece 9086380738369043484375 2309999008333888411255 2147483648 1070627134048724669530 v} :=
  ⟨0, certify 9086380738369043484375 2309999008333888411255 2147483648 1070627134048724669530 0 (by decide +kernel)⟩

private def data199_8_s3 : {v : ℕ // Piece 9086380738369043484375 1070627134048724669530 2147483648 4850882297342861310430 v} :=
  ⟨0, certify 9086380738369043484375 1070627134048724669530 2147483648 4850882297342861310430 0 (by decide +kernel)⟩

private def data199_8_s4 : {v : ℕ // Piece 9086380738369043484375 4850882297342861310430 2147483648 8690122666357503656455 v} :=
  ⟨0, certify 9086380738369043484375 4850882297342861310430 2147483648 8690122666357503656455 0 (by decide +kernel)⟩

private def data199_8_s5 : {v : ℕ // Piece 9086380738369043484375 8690122666357503656455 1448681113 4272553418189034089360 v} :=
  ⟨0, certify 9086380738369043484375 8690122666357503656455 1448681113 4272553418189034089360 0 (by decide +kernel)⟩

private def data199_8 : Record := (9086380738369043484375, 5486319582467392658830, 12186099353, 4272553418189034089360, 0)

private def data199_8_cert : {o : Record // Valid o} :=
  ⟨data199_8, finish data199_8 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_8_s0.property data199_8_s1.property) data199_8_s2.property) data199_8_s3.property) data199_8_s4.property) data199_8_s5.property) (by decide +kernel)⟩

private def data199_9_s0 : {v : ℕ // Piece 9086380738369043484375 6626629238263343704280 2147483648 3034454765666464981430 v} :=
  ⟨1, certify 9086380738369043484375 6626629238263343704280 2147483648 3034454765666464981430 1 (by decide +kernel)⟩

private def data199_9_s1 : {v : ℕ // Piece 9086380738369043484375 3034454765666464981430 2147483648 663096458287435988705 v} :=
  ⟨0, certify 9086380738369043484375 3034454765666464981430 2147483648 663096458287435988705 0 (by decide +kernel)⟩

private def data199_9_s2 : {v : ℕ // Piece 9086380738369043484375 663096458287435988705 2147483648 5538821251618229317355 v} :=
  ⟨0, certify 9086380738369043484375 663096458287435988705 2147483648 5538821251618229317355 0 (by decide +kernel)⟩

private def data199_9_s3 : {v : ℕ // Piece 9086380738369043484375 5538821251618229317355 2147483648 1985385546684727546130 v} :=
  ⟨0, certify 9086380738369043484375 5538821251618229317355 2147483648 1985385546684727546130 0 (by decide +kernel)⟩

private def data199_9_s4 : {v : ℕ // Piece 9086380738369043484375 1985385546684727546130 2147483648 1391696580998416413155 v} :=
  ⟨0, certify 9086380738369043484375 1985385546684727546130 2147483648 1391696580998416413155 0 (by decide +kernel)⟩

private def data199_9_s5 : {v : ℕ // Piece 9086380738369043484375 1391696580998416413155 1448681113 5441209852300485563260 v} :=
  ⟨0, certify 9086380738369043484375 1391696580998416413155 1448681113 5441209852300485563260 0 (by decide +kernel)⟩

private def data199_9 : Record := (9086380738369043484375, 6626629238263343704280, 12186099353, 5441209852300485563260, 1)

private def data199_9_cert : {o : Record // Valid o} :=
  ⟨data199_9, finish data199_9 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_9_s0.property data199_9_s1.property) data199_9_s2.property) data199_9_s3.property) data199_9_s4.property) data199_9_s5.property) (by decide +kernel)⟩

private def data199_10_s0 : {v : ℕ // Piece 9086380738369043484375 6507347133852844838155 2147483648 2342141981197133365930 v} :=
  ⟨1, certify 9086380738369043484375 6507347133852844838155 2147483648 2342141981197133365930 1 (by decide +kernel)⟩

private def data199_10_s1 : {v : ℕ // Piece 9086380738369043484375 2342141981197133365930 2147483648 6679040873656917314455 v} :=
  ⟨1, certify 9086380738369043484375 2342141981197133365930 2147483648 6679040873656917314455 1 (by decide +kernel)⟩

private def data199_10_s2 : {v : ℕ // Piece 9086380738369043484375 6679040873656917314455 2147483648 8785354191939674118730 v} :=
  ⟨1, certify 9086380738369043484375 6679040873656917314455 2147483648 8785354191939674118730 1 (by decide +kernel)⟩

private def data199_10_s3 : {v : ℕ // Piece 9086380738369043484375 8785354191939674118730 2147483648 2700828429823662498130 v} :=
  ⟨0, certify 9086380738369043484375 8785354191939674118730 2147483648 2700828429823662498130 0 (by decide +kernel)⟩

private def data199_10_s4 : {v : ℕ // Piece 9086380738369043484375 2700828429823662498130 2147483648 7854763810322847143905 v} :=
  ⟨0, certify 9086380738369043484375 2700828429823662498130 2147483648 7854763810322847143905 0 (by decide +kernel)⟩

private def data199_10_s5 : {v : ℕ // Piece 9086380738369043484375 7854763810322847143905 1448681113 6836455490901546867260 v} :=
  ⟨0, certify 9086380738369043484375 7854763810322847143905 1448681113 6836455490901546867260 0 (by decide +kernel)⟩

private def data199_10 : Record := (9086380738369043484375, 6507347133852844838155, 12186099353, 6836455490901546867260, 1)

private def data199_10_cert : {o : Record // Valid o} :=
  ⟨data199_10, finish data199_10 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_10_s0.property data199_10_s1.property) data199_10_s2.property) data199_10_s3.property) data199_10_s4.property) data199_10_s5.property) (by decide +kernel)⟩

private def data199_11_s0 : {v : ℕ // Piece 9086380738369043484375 3171314514700779387935 2147483648 8923523078844615760985 v} :=
  ⟨1, certify 9086380738369043484375 3171314514700779387935 2147483648 8923523078844615760985 1 (by decide +kernel)⟩

private def data199_11_s1 : {v : ℕ // Piece 9086380738369043484375 8923523078844615760985 2147483648 4014097934441768781785 v} :=
  ⟨0, certify 9086380738369043484375 8923523078844615760985 2147483648 4014097934441768781785 0 (by decide +kernel)⟩

private def data199_11_s2 : {v : ℕ // Piece 9086380738369043484375 4014097934441768781785 2147483648 5258570414813358335960 v} :=
  ⟨1, certify 9086380738369043484375 4014097934441768781785 2147483648 5258570414813358335960 1 (by decide +kernel)⟩

private def data199_11_s3 : {v : ℕ // Piece 9086380738369043484375 5258570414813358335960 2147483648 4506996796396761893510 v} :=
  ⟨1, certify 9086380738369043484375 5258570414813358335960 2147483648 4506996796396761893510 1 (by decide +kernel)⟩

private def data199_11_s4 : {v : ℕ // Piece 9086380738369043484375 4506996796396761893510 2147483648 5120919181628940243185 v} :=
  ⟨1, certify 9086380738369043484375 4506996796396761893510 2147483648 5120919181628940243185 1 (by decide +kernel)⟩

private def data199_11_s5 : {v : ℕ // Piece 9086380738369043484375 5120919181628940243185 1448681113 5418897820107824775895 v} :=
  ⟨0, certify 9086380738369043484375 5120919181628940243185 1448681113 5418897820107824775895 0 (by decide +kernel)⟩

private def data199_11 : Record := (9086380738369043484375, 3171314514700779387935, 12186099353, 5418897820107824775895, 0)

private def data199_11_cert : {o : Record // Valid o} :=
  ⟨data199_11, finish data199_11 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_11_s0.property data199_11_s1.property) data199_11_s2.property) data199_11_s3.property) data199_11_s4.property) data199_11_s5.property) (by decide +kernel)⟩

private def data199_12_s0 : {v : ℕ // Piece 9086380738369043484375 3647041055826354892135 2147483648 3646747436533530669310 v} :=
  ⟨0, certify 9086380738369043484375 3647041055826354892135 2147483648 3646747436533530669310 0 (by decide +kernel)⟩

private def data199_12_s1 : {v : ℕ // Piece 9086380738369043484375 3646747436533530669310 2147483648 1749973276952117124235 v} :=
  ⟨1, certify 9086380738369043484375 3646747436533530669310 2147483648 1749973276952117124235 1 (by decide +kernel)⟩

private def data199_12_s2 : {v : ℕ // Piece 9086380738369043484375 1749973276952117124235 2147483648 6255278123573307980035 v} :=
  ⟨0, certify 9086380738369043484375 1749973276952117124235 2147483648 6255278123573307980035 0 (by decide +kernel)⟩

private def data199_12_s3 : {v : ℕ // Piece 9086380738369043484375 6255278123573307980035 2147483648 926683993033544747335 v} :=
  ⟨0, certify 9086380738369043484375 6255278123573307980035 2147483648 926683993033544747335 0 (by decide +kernel)⟩

private def data199_12_s4 : {v : ℕ // Piece 9086380738369043484375 926683993033544747335 2147483648 4276804946973144552385 v} :=
  ⟨1, certify 9086380738369043484375 926683993033544747335 2147483648 4276804946973144552385 1 (by decide +kernel)⟩

private def data199_12_s5 : {v : ℕ // Piece 9086380738369043484375 4276804946973144552385 1448681113 2812967323505439751670 v} :=
  ⟨1, certify 9086380738369043484375 4276804946973144552385 1448681113 2812967323505439751670 1 (by decide +kernel)⟩

private def data199_12 : Record := (9086380738369043484375, 3647041055826354892135, 12186099353, 2812967323505439751670, 1)

private def data199_12_cert : {o : Record // Valid o} :=
  ⟨data199_12, finish data199_12 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_12_s0.property data199_12_s1.property) data199_12_s2.property) data199_12_s3.property) data199_12_s4.property) data199_12_s5.property) (by decide +kernel)⟩

private def data199_13_s0 : {v : ℕ // Piece 9086380738369043484375 3332752536567521438600 2147483648 4511426783189065899725 v} :=
  ⟨1, certify 9086380738369043484375 3332752536567521438600 2147483648 4511426783189065899725 1 (by decide +kernel)⟩

private def data199_13_s1 : {v : ℕ // Piece 9086380738369043484375 4511426783189065899725 2147483648 1840187091396312007100 v} :=
  ⟨0, certify 9086380738369043484375 4511426783189065899725 2147483648 1840187091396312007100 0 (by decide +kernel)⟩

private def data199_13_s2 : {v : ℕ // Piece 9086380738369043484375 1840187091396312007100 2147483648 4161562017317729179475 v} :=
  ⟨1, certify 9086380738369043484375 1840187091396312007100 2147483648 4161562017317729179475 1 (by decide +kernel)⟩

private def data199_13_s3 : {v : ℕ // Piece 9086380738369043484375 4161562017317729179475 2147483648 414492146801056085600 v} :=
  ⟨1, certify 9086380738369043484375 4161562017317729179475 2147483648 414492146801056085600 1 (by decide +kernel)⟩

private def data199_13_s4 : {v : ℕ // Piece 9086380738369043484375 414492146801056085600 2147483648 8749344340717328378600 v} :=
  ⟨0, certify 9086380738369043484375 414492146801056085600 2147483648 8749344340717328378600 0 (by decide +kernel)⟩

private def data199_13_s5 : {v : ℕ // Piece 9086380738369043484375 8749344340717328378600 1448681113 5000425697328312050575 v} :=
  ⟨0, certify 9086380738369043484375 8749344340717328378600 1448681113 5000425697328312050575 0 (by decide +kernel)⟩

private def data199_13 : Record := (9086380738369043484375, 3332752536567521438600, 12186099353, 5000425697328312050575, 1)

private def data199_13_cert : {o : Record // Valid o} :=
  ⟨data199_13, finish data199_13 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_13_s0.property data199_13_s1.property) data199_13_s2.property) data199_13_s3.property) data199_13_s4.property) data199_13_s5.property) (by decide +kernel)⟩

private def data199_14_s0 : {v : ℕ // Piece 9086380738369043484375 2488981135616050132105 2147483648 1210020932314706115880 v} :=
  ⟨0, certify 9086380738369043484375 2488981135616050132105 2147483648 1210020932314706115880 0 (by decide +kernel)⟩

private def data199_14_s1 : {v : ℕ // Piece 9086380738369043484375 1210020932314706115880 2147483648 5177729431913778934780 v} :=
  ⟨1, certify 9086380738369043484375 1210020932314706115880 2147483648 5177729431913778934780 1 (by decide +kernel)⟩

private def data199_14_s2 : {v : ℕ // Piece 9086380738369043484375 5177729431913778934780 2147483648 7360443946450814533180 v} :=
  ⟨1, certify 9086380738369043484375 5177729431913778934780 2147483648 7360443946450814533180 1 (by decide +kernel)⟩

private def data199_14_s3 : {v : ℕ // Piece 9086380738369043484375 7360443946450814533180 2147483648 5614687453830761030455 v} :=
  ⟨0, certify 9086380738369043484375 7360443946450814533180 2147483648 5614687453830761030455 0 (by decide +kernel)⟩

private def data199_14_s4 : {v : ℕ // Piece 9086380738369043484375 5614687453830761030455 2147483648 1246943711872517439730 v} :=
  ⟨1, certify 9086380738369043484375 5614687453830761030455 2147483648 1246943711872517439730 1 (by decide +kernel)⟩

private def data199_14_s5 : {v : ℕ // Piece 9086380738369043484375 1246943711872517439730 1448681113 2542739084655650915660 v} :=
  ⟨1, certify 9086380738369043484375 1246943711872517439730 1448681113 2542739084655650915660 1 (by decide +kernel)⟩

private def data199_14 : Record := (9086380738369043484375, 2488981135616050132105, 12186099353, 2542739084655650915660, 0)

private def data199_14_cert : {o : Record // Valid o} :=
  ⟨data199_14, finish data199_14 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_14_s0.property data199_14_s1.property) data199_14_s2.property) data199_14_s3.property) data199_14_s4.property) data199_14_s5.property) (by decide +kernel)⟩

private def data199_15_s0 : {v : ℕ // Piece 9086380738369043484375 4297076517038097445460 2147483648 1115136206630083756760 v} :=
  ⟨0, certify 9086380738369043484375 4297076517038097445460 2147483648 1115136206630083756760 0 (by decide +kernel)⟩

private def data199_15_s1 : {v : ℕ // Piece 9086380738369043484375 1115136206630083756760 2147483648 4553348486437789035185 v} :=
  ⟨0, certify 9086380738369043484375 1115136206630083756760 2147483648 4553348486437789035185 0 (by decide +kernel)⟩

private def data199_15_s2 : {v : ℕ // Piece 9086380738369043484375 4553348486437789035185 2147483648 8153453155928266466360 v} :=
  ⟨1, certify 9086380738369043484375 4553348486437789035185 2147483648 8153453155928266466360 1 (by decide +kernel)⟩

private def data199_15_s3 : {v : ℕ // Piece 9086380738369043484375 8153453155928266466360 2147483648 2745450208396030585910 v} :=
  ⟨0, certify 9086380738369043484375 8153453155928266466360 2147483648 2745450208396030585910 0 (by decide +kernel)⟩

private def data199_15_s4 : {v : ℕ // Piece 9086380738369043484375 2745450208396030585910 2147483648 5055075727431629216960 v} :=
  ⟨1, certify 9086380738369043484375 2745450208396030585910 2147483648 5055075727431629216960 1 (by decide +kernel)⟩

private def data199_15_s5 : {v : ℕ // Piece 9086380738369043484375 5055075727431629216960 1448681113 8955960622126272881320 v} :=
  ⟨1, certify 9086380738369043484375 5055075727431629216960 1448681113 8955960622126272881320 1 (by decide +kernel)⟩

private def data199_15 : Record := (9086380738369043484375, 4297076517038097445460, 12186099353, 8955960622126272881320, 1)

private def data199_15_cert : {o : Record // Valid o} :=
  ⟨data199_15, finish data199_15 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_15_s0.property data199_15_s1.property) data199_15_s2.property) data199_15_s3.property) data199_15_s4.property) data199_15_s5.property) (by decide +kernel)⟩

private def data199_16_s0 : {v : ℕ // Piece 9086380738369043484375 4623160220976157855825 2147483648 5962192076464052480575 v} :=
  ⟨0, certify 9086380738369043484375 4623160220976157855825 2147483648 5962192076464052480575 0 (by decide +kernel)⟩

private def data199_16_s1 : {v : ℕ // Piece 9086380738369043484375 5962192076464052480575 2147483648 3633004902105080066575 v} :=
  ⟨0, certify 9086380738369043484375 5962192076464052480575 2147483648 3633004902105080066575 0 (by decide +kernel)⟩

private def data199_16_s2 : {v : ℕ // Piece 9086380738369043484375 3633004902105080066575 2147483648 796268607302101701325 v} :=
  ⟨1, certify 9086380738369043484375 3633004902105080066575 2147483648 796268607302101701325 1 (by decide +kernel)⟩

private def data199_16_s3 : {v : ℕ // Piece 9086380738369043484375 796268607302101701325 2147483648 3063422109270672644200 v} :=
  ⟨1, certify 9086380738369043484375 796268607302101701325 2147483648 3063422109270672644200 1 (by decide +kernel)⟩

private def data199_16_s4 : {v : ℕ // Piece 9086380738369043484375 3063422109270672644200 2147483648 5865388503305168982700 v} :=
  ⟨0, certify 9086380738369043484375 3063422109270672644200 2147483648 5865388503305168982700 0 (by decide +kernel)⟩

private def data199_16_s5 : {v : ℕ // Piece 9086380738369043484375 5865388503305168982700 1448681113 2630553535940873240900 v} :=
  ⟨0, certify 9086380738369043484375 5865388503305168982700 1448681113 2630553535940873240900 0 (by decide +kernel)⟩

private def data199_16 : Record := (9086380738369043484375, 4623160220976157855825, 12186099353, 2630553535940873240900, 0)

private def data199_16_cert : {o : Record // Valid o} :=
  ⟨data199_16, finish data199_16 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_16_s0.property data199_16_s1.property) data199_16_s2.property) data199_16_s3.property) data199_16_s4.property) data199_16_s5.property) (by decide +kernel)⟩

private def data199_17_s0 : {v : ℕ // Piece 9086380738369043484375 5438786862569480239385 2147483648 623102230565987355935 v} :=
  ⟨1, certify 9086380738369043484375 5438786862569480239385 2147483648 623102230565987355935 1 (by decide +kernel)⟩

private def data199_17_s1 : {v : ℕ // Piece 9086380738369043484375 623102230565987355935 2147483648 7754797877486654284610 v} :=
  ⟨1, certify 9086380738369043484375 623102230565987355935 2147483648 7754797877486654284610 1 (by decide +kernel)⟩

private def data199_17_s2 : {v : ℕ // Piece 9086380738369043484375 7754797877486654284610 2147483648 1269018706508510904785 v} :=
  ⟨1, certify 9086380738369043484375 7754797877486654284610 2147483648 1269018706508510904785 1 (by decide +kernel)⟩

private def data199_17_s3 : {v : ℕ // Piece 9086380738369043484375 1269018706508510904785 2147483648 7539233354420651273960 v} :=
  ⟨1, certify 9086380738369043484375 1269018706508510904785 2147483648 7539233354420651273960 1 (by decide +kernel)⟩

private def data199_17_s4 : {v : ℕ // Piece 9086380738369043484375 7539233354420651273960 2147483648 8942582678629961096510 v} :=
  ⟨1, certify 9086380738369043484375 7539233354420651273960 2147483648 8942582678629961096510 1 (by decide +kernel)⟩

private def data199_17_s5 : {v : ℕ // Piece 9086380738369043484375 8942582678629961096510 1448681113 7499952689008759942420 v} :=
  ⟨1, certify 9086380738369043484375 8942582678629961096510 1448681113 7499952689008759942420 1 (by decide +kernel)⟩

private def data199_17 : Record := (9086380738369043484375, 5438786862569480239385, 12186099353, 7499952689008759942420, 0)

private def data199_17_cert : {o : Record // Valid o} :=
  ⟨data199_17, finish data199_17 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_17_s0.property data199_17_s1.property) data199_17_s2.property) data199_17_s3.property) data199_17_s4.property) data199_17_s5.property) (by decide +kernel)⟩

private def data199_18_s0 : {v : ℕ // Piece 9086380738369043484375 5198906645551964863755 2147483648 4806802994320809025155 v} :=
  ⟨0, certify 9086380738369043484375 5198906645551964863755 2147483648 4806802994320809025155 0 (by decide +kernel)⟩

private def data199_18_s1 : {v : ℕ // Piece 9086380738369043484375 4806802994320809025155 2147483648 1101704706680951787930 v} :=
  ⟨1, certify 9086380738369043484375 4806802994320809025155 2147483648 1101704706680951787930 1 (by decide +kernel)⟩

private def data199_18_s2 : {v : ℕ // Piece 9086380738369043484375 1101704706680951787930 2147483648 3323124152814152427705 v} :=
  ⟨0, certify 9086380738369043484375 1101704706680951787930 2147483648 3323124152814152427705 0 (by decide +kernel)⟩

private def data199_18_s3 : {v : ℕ // Piece 9086380738369043484375 3323124152814152427705 2147483648 1054841852285992582605 v} :=
  ⟨1, certify 9086380738369043484375 3323124152814152427705 2147483648 1054841852285992582605 1 (by decide +kernel)⟩

private def data199_18_s4 : {v : ℕ // Piece 9086380738369043484375 1054841852285992582605 2147483648 7851329773902721175130 v} :=
  ⟨1, certify 9086380738369043484375 1054841852285992582605 2147483648 7851329773902721175130 1 (by decide +kernel)⟩

private def data199_18_s5 : {v : ℕ // Piece 9086380738369043484375 7851329773902721175130 1448681113 7432307047222156721835 v} :=
  ⟨1, certify 9086380738369043484375 7851329773902721175130 1448681113 7432307047222156721835 1 (by decide +kernel)⟩

private def data199_18 : Record := (9086380738369043484375, 5198906645551964863755, 12186099353, 7432307047222156721835, 0)

private def data199_18_cert : {o : Record // Valid o} :=
  ⟨data199_18, finish data199_18 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_18_s0.property data199_18_s1.property) data199_18_s2.property) data199_18_s3.property) data199_18_s4.property) data199_18_s5.property) (by decide +kernel)⟩

private def data199_19_s0 : {v : ℕ // Piece 9086380738369043484375 7817372992531086543135 2147483648 5269345535236684522185 v} :=
  ⟨0, certify 9086380738369043484375 7817372992531086543135 2147483648 5269345535236684522185 0 (by decide +kernel)⟩

private def data199_19_s1 : {v : ℕ // Piece 9086380738369043484375 5269345535236684522185 2147483648 7447188595315480375860 v} :=
  ⟨0, certify 9086380738369043484375 5269345535236684522185 2147483648 7447188595315480375860 0 (by decide +kernel)⟩

private def data199_19_s2 : {v : ℕ // Piece 9086380738369043484375 7447188595315480375860 2147483648 2115871621265449733535 v} :=
  ⟨1, certify 9086380738369043484375 7447188595315480375860 2147483648 2115871621265449733535 1 (by decide +kernel)⟩

private def data199_19_s3 : {v : ℕ // Piece 9086380738369043484375 2115871621265449733535 2147483648 5080980615279660043335 v} :=
  ⟨1, certify 9086380738369043484375 2115871621265449733535 2147483648 5080980615279660043335 1 (by decide +kernel)⟩

private def data199_19_s4 : {v : ℕ // Piece 9086380738369043484375 5080980615279660043335 2147483648 7014409783047444587760 v} :=
  ⟨1, certify 9086380738369043484375 5080980615279660043335 2147483648 7014409783047444587760 1 (by decide +kernel)⟩

private def data199_19_s5 : {v : ℕ // Piece 9086380738369043484375 7014409783047444587760 1448681113 7009845930418811215545 v} :=
  ⟨0, certify 9086380738369043484375 7014409783047444587760 1448681113 7009845930418811215545 0 (by decide +kernel)⟩

private def data199_19 : Record := (9086380738369043484375, 7817372992531086543135, 12186099353, 7009845930418811215545, 1)

private def data199_19_cert : {o : Record // Valid o} :=
  ⟨data199_19, finish data199_19 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_19_s0.property data199_19_s1.property) data199_19_s2.property) data199_19_s3.property) data199_19_s4.property) data199_19_s5.property) (by decide +kernel)⟩

private def data199_20_s0 : {v : ℕ // Piece 9086380738369043484375 8435617898961063170169 2147483648 350834423142046554864 v} :=
  ⟨0, certify 9086380738369043484375 8435617898961063170169 2147483648 350834423142046554864 0 (by decide +kernel)⟩

private def data199_20_s1 : {v : ℕ // Piece 9086380738369043484375 350834423142046554864 2147483648 373698316693728556659 v} :=
  ⟨0, certify 9086380738369043484375 350834423142046554864 2147483648 373698316693728556659 0 (by decide +kernel)⟩

private def data199_20_s2 : {v : ℕ // Piece 9086380738369043484375 373698316693728556659 2147483648 5416384034947689491679 v} :=
  ⟨1, certify 9086380738369043484375 373698316693728556659 2147483648 5416384034947689491679 1 (by decide +kernel)⟩

private def data199_20_s3 : {v : ℕ // Piece 9086380738369043484375 5416384034947689491679 2147483648 3574540617973884659799 v} :=
  ⟨0, certify 9086380738369043484375 5416384034947689491679 2147483648 3574540617973884659799 0 (by decide +kernel)⟩

private def data199_20_s4 : {v : ℕ // Piece 9086380738369043484375 3574540617973884659799 2147483648 3702586556490080888394 v} :=
  ⟨0, certify 9086380738369043484375 3574540617973884659799 2147483648 3702586556490080888394 0 (by decide +kernel)⟩

private def data199_20_s5 : {v : ℕ // Piece 9086380738369043484375 3702586556490080888394 1448681113 5871663537828154911648 v} :=
  ⟨1, certify 9086380738369043484375 3702586556490080888394 1448681113 5871663537828154911648 1 (by decide +kernel)⟩

private def data199_20 : Record := (9086380738369043484375, 8435617898961063170169, 12186099353, 5871663537828154911648, 0)

private def data199_20_cert : {o : Record // Valid o} :=
  ⟨data199_20, finish data199_20 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_20_s0.property data199_20_s1.property) data199_20_s2.property) data199_20_s3.property) data199_20_s4.property) data199_20_s5.property) (by decide +kernel)⟩

private def data199_21_s0 : {v : ℕ // Piece 9086380738369043484375 7788272540552090758611 2147483648 8538306916493357792316 v} :=
  ⟨1, certify 9086380738369043484375 7788272540552090758611 2147483648 8538306916493357792316 1 (by decide +kernel)⟩

private def data199_21_s1 : {v : ℕ // Piece 9086380738369043484375 8538306916493357792316 2147483648 2915233188028215192171 v} :=
  ⟨1, certify 9086380738369043484375 8538306916493357792316 2147483648 2915233188028215192171 1 (by decide +kernel)⟩

private def data199_21_s2 : {v : ℕ // Piece 9086380738369043484375 2915233188028215192171 2147483648 6289372989132167295801 v} :=
  ⟨0, certify 9086380738369043484375 2915233188028215192171 2147483648 6289372989132167295801 0 (by decide +kernel)⟩

private def data199_21_s3 : {v : ℕ // Piece 9086380738369043484375 6289372989132167295801 2147483648 7875025403706461428956 v} :=
  ⟨0, certify 9086380738369043484375 6289372989132167295801 2147483648 7875025403706461428956 0 (by decide +kernel)⟩

private def data199_21_s4 : {v : ℕ // Piece 9086380738369043484375 7875025403706461428956 2147483648 1675389651646391283636 v} :=
  ⟨0, certify 9086380738369043484375 7875025403706461428956 2147483648 1675389651646391283636 0 (by decide +kernel)⟩

private def data199_21_s5 : {v : ℕ // Piece 9086380738369043484375 1675389651646391283636 1448681113 7298159769116650980612 v} :=
  ⟨1, certify 9086380738369043484375 1675389651646391283636 1448681113 7298159769116650980612 1 (by decide +kernel)⟩

private def data199_21 : Record := (9086380738369043484375, 7788272540552090758611, 12186099353, 7298159769116650980612, 1)

private def data199_21_cert : {o : Record // Valid o} :=
  ⟨data199_21, finish data199_21 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_21_s0.property data199_21_s1.property) data199_21_s2.property) data199_21_s3.property) data199_21_s4.property) data199_21_s5.property) (by decide +kernel)⟩

private def data199_22_s0 : {v : ℕ // Piece 9086380738369043484375 2346684732889337665800 2147483648 7644807434658562236675 v} :=
  ⟨1, certify 9086380738369043484375 2346684732889337665800 2147483648 7644807434658562236675 1 (by decide +kernel)⟩

private def data199_22_s1 : {v : ℕ // Piece 9086380738369043484375 7644807434658562236675 2147483648 5571712286681395793175 v} :=
  ⟨0, certify 9086380738369043484375 7644807434658562236675 2147483648 5571712286681395793175 0 (by decide +kernel)⟩

private def data199_22_s2 : {v : ℕ // Piece 9086380738369043484375 5571712286681395793175 2147483648 910596522444934138425 v} :=
  ⟨0, certify 9086380738369043484375 5571712286681395793175 2147483648 910596522444934138425 0 (by decide +kernel)⟩

private def data199_22_s3 : {v : ℕ // Piece 9086380738369043484375 910596522444934138425 2147483648 8432545227333909341175 v} :=
  ⟨1, certify 9086380738369043484375 910596522444934138425 2147483648 8432545227333909341175 1 (by decide +kernel)⟩

private def data199_22_s4 : {v : ℕ // Piece 9086380738369043484375 8432545227333909341175 2147483648 8878603094921053079550 v} :=
  ⟨1, certify 9086380738369043484375 8432545227333909341175 2147483648 8878603094921053079550 1 (by decide +kernel)⟩

private def data199_22_s5 : {v : ℕ // Piece 9086380738369043484375 8878603094921053079550 1448681113 5417283082297689695475 v} :=
  ⟨0, certify 9086380738369043484375 8878603094921053079550 1448681113 5417283082297689695475 0 (by decide +kernel)⟩

private def data199_22 : Record := (9086380738369043484375, 2346684732889337665800, 12186099353, 5417283082297689695475, 1)

private def data199_22_cert : {o : Record // Valid o} :=
  ⟨data199_22, finish data199_22 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_22_s0.property data199_22_s1.property) data199_22_s2.property) data199_22_s3.property) data199_22_s4.property) data199_22_s5.property) (by decide +kernel)⟩

private def data199_23_s0 : {v : ℕ // Piece 9086380738369043484375 8463346756302731785875 2147483648 6021005092839236174625 v} :=
  ⟨0, certify 9086380738369043484375 8463346756302731785875 2147483648 6021005092839236174625 0 (by decide +kernel)⟩

private def data199_23_s1 : {v : ℕ // Piece 9086380738369043484375 6021005092839236174625 2147483648 8817779263817149788375 v} :=
  ⟨1, certify 9086380738369043484375 6021005092839236174625 2147483648 8817779263817149788375 1 (by decide +kernel)⟩

private def data199_23_s2 : {v : ℕ // Piece 9086380738369043484375 8817779263817149788375 2147483648 1637720271407023580250 v} :=
  ⟨1, certify 9086380738369043484375 8817779263817149788375 2147483648 1637720271407023580250 1 (by decide +kernel)⟩

private def data199_23_s3 : {v : ℕ // Piece 9086380738369043484375 1637720271407023580250 2147483648 1023729608829012612750 v} :=
  ⟨1, certify 9086380738369043484375 1637720271407023580250 2147483648 1023729608829012612750 1 (by decide +kernel)⟩

private def data199_23_s4 : {v : ℕ // Piece 9086380738369043484375 1023729608829012612750 2147483648 5937124059868981323375 v} :=
  ⟨0, certify 9086380738369043484375 1023729608829012612750 2147483648 5937124059868981323375 0 (by decide +kernel)⟩

private def data199_23_s5 : {v : ℕ // Piece 9086380738369043484375 5937124059868981323375 1448681113 1999098457422274384875 v} :=
  ⟨0, certify 9086380738369043484375 5937124059868981323375 1448681113 1999098457422274384875 0 (by decide +kernel)⟩

private def data199_23 : Record := (9086380738369043484375, 8463346756302731785875, 12186099353, 1999098457422274384875, 1)

private def data199_23_cert : {o : Record // Valid o} :=
  ⟨data199_23, finish data199_23 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_23_s0.property data199_23_s1.property) data199_23_s2.property) data199_23_s3.property) data199_23_s4.property) data199_23_s5.property) (by decide +kernel)⟩

private def data199_24_s0 : {v : ℕ // Piece 9086380738369043484375 9052778139559944772500 2147483648 5203411796562856025625 v} :=
  ⟨0, certify 9086380738369043484375 9052778139559944772500 2147483648 5203411796562856025625 0 (by decide +kernel)⟩

private def data199_24_s1 : {v : ℕ // Piece 9086380738369043484375 5203411796562856025625 2147483648 5912091558586882935000 v} :=
  ⟨0, certify 9086380738369043484375 5203411796562856025625 2147483648 5912091558586882935000 0 (by decide +kernel)⟩

private def data199_24_s2 : {v : ℕ // Piece 9086380738369043484375 5912091558586882935000 2147483648 5495828337460777719375 v} :=
  ⟨0, certify 9086380738369043484375 5912091558586882935000 2147483648 5495828337460777719375 0 (by decide +kernel)⟩

private def data199_24_s3 : {v : ℕ // Piece 9086380738369043484375 5495828337460777719375 2147483648 7399260213932789488125 v} :=
  ⟨1, certify 9086380738369043484375 5495828337460777719375 2147483648 7399260213932789488125 1 (by decide +kernel)⟩

private def data199_24_s4 : {v : ℕ // Piece 9086380738369043484375 7399260213932789488125 2147483648 5546718658817480694375 v} :=
  ⟨1, certify 9086380738369043484375 7399260213932789488125 2147483648 5546718658817480694375 1 (by decide +kernel)⟩

private def data199_24_s5 : {v : ℕ // Piece 9086380738369043484375 5546718658817480694375 1448681113 4816998132669327898125 v} :=
  ⟨0, certify 9086380738369043484375 5546718658817480694375 1448681113 4816998132669327898125 0 (by decide +kernel)⟩

private def data199_24 : Record := (9086380738369043484375, 9052778139559944772500, 12186099353, 4816998132669327898125, 0)

private def data199_24_cert : {o : Record // Valid o} :=
  ⟨data199_24, finish data199_24 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_24_s0.property data199_24_s1.property) data199_24_s2.property) data199_24_s3.property) data199_24_s4.property) data199_24_s5.property) (by decide +kernel)⟩

private def data199_25_s0 : {v : ℕ // Piece 9086380738369043484375 1124434852655779665000 2147483648 292214050037634099375 v} :=
  ⟨0, certify 9086380738369043484375 1124434852655779665000 2147483648 292214050037634099375 0 (by decide +kernel)⟩

private def data199_25_s1 : {v : ℕ // Piece 9086380738369043484375 292214050037634099375 2147483648 5833671756182663518125 v} :=
  ⟨0, certify 9086380738369043484375 292214050037634099375 2147483648 5833671756182663518125 0 (by decide +kernel)⟩

private def data199_25_s2 : {v : ℕ // Piece 9086380738369043484375 5833671756182663518125 2147483648 9038831165872413530625 v} :=
  ⟨0, certify 9086380738369043484375 5833671756182663518125 2147483648 9038831165872413530625 0 (by decide +kernel)⟩

private def data199_25_s3 : {v : ℕ // Piece 9086380738369043484375 9038831165872413530625 2147483648 1882139405028425668125 v} :=
  ⟨0, certify 9086380738369043484375 9038831165872413530625 2147483648 1882139405028425668125 0 (by decide +kernel)⟩

private def data199_25_s4 : {v : ℕ // Piece 9086380738369043484375 1882139405028425668125 2147483648 1950543980166180774375 v} :=
  ⟨0, certify 9086380738369043484375 1882139405028425668125 2147483648 1950543980166180774375 0 (by decide +kernel)⟩

private def data199_25_s5 : {v : ℕ // Piece 9086380738369043484375 1950543980166180774375 1448681113 8717741962128441742500 v} :=
  ⟨1, certify 9086380738369043484375 1950543980166180774375 1448681113 8717741962128441742500 1 (by decide +kernel)⟩

private def data199_25 : Record := (9086380738369043484375, 1124434852655779665000, 12186099353, 8717741962128441742500, 1)

private def data199_25_cert : {o : Record // Valid o} :=
  ⟨data199_25, finish data199_25 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_25_s0.property data199_25_s1.property) data199_25_s2.property) data199_25_s3.property) data199_25_s4.property) data199_25_s5.property) (by decide +kernel)⟩

private def data199_26_s0 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 0 (by decide +kernel)⟩

private def data199_26_s1 : {v : ℕ // Piece 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 v} :=
  ⟨1, certify 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 1 (by decide +kernel)⟩

private def data199_26_s2 : {v : ℕ // Piece 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 v} :=
  ⟨1, certify 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 1 (by decide +kernel)⟩

private def data199_26_s3 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 0 (by decide +kernel)⟩

private def data199_26_s4 : {v : ℕ // Piece 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 v} :=
  ⟨1, certify 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 1 (by decide +kernel)⟩

private def data199_26_s5 : {v : ℕ // Piece 9086380738369043484375 2596108782391155281250 1448681113 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 2596108782391155281250 1448681113 5192217564782310562500 0 (by decide +kernel)⟩

private def data199_26 : Record := (9086380738369043484375, 1298054391195577640625, 12186099353, 5192217564782310562500, 1)

private def data199_26_cert : {o : Record // Valid o} :=
  ⟨data199_26, finish data199_26 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data199_26_s0.property data199_26_s1.property) data199_26_s2.property) data199_26_s3.property) data199_26_s4.property) data199_26_s5.property) (by decide +kernel)⟩


private def runs199 : List Record := [data199_0, data199_1, data199_2, data199_3, data199_4, data199_5, data199_6, data199_7, data199_8, data199_9, data199_10, data199_11, data199_12, data199_13, data199_14, data199_15, data199_16, data199_17, data199_18, data199_19, data199_20, data199_21, data199_22, data199_23, data199_24, data199_25, data199_26]

private lemma cert199 : ∀ o ∈ runs199, Valid o :=
  valid_cons (o := data199_0) data199_0_cert.property (
    valid_cons (o := data199_1) data199_1_cert.property (
    valid_cons (o := data199_2) data199_2_cert.property (
    valid_cons (o := data199_3) data199_3_cert.property (
    valid_cons (o := data199_4) data199_4_cert.property (
    valid_cons (o := data199_5) data199_5_cert.property (
    valid_cons (o := data199_6) data199_6_cert.property (
    valid_cons (o := data199_7) data199_7_cert.property (
    valid_cons (o := data199_8) data199_8_cert.property (
    valid_cons (o := data199_9) data199_9_cert.property (
    valid_cons (o := data199_10) data199_10_cert.property (
    valid_cons (o := data199_11) data199_11_cert.property (
    valid_cons (o := data199_12) data199_12_cert.property (
    valid_cons (o := data199_13) data199_13_cert.property (
    valid_cons (o := data199_14) data199_14_cert.property (
    valid_cons (o := data199_15) data199_15_cert.property (
    valid_cons (o := data199_16) data199_16_cert.property (
    valid_cons (o := data199_17) data199_17_cert.property (
    valid_cons (o := data199_18) data199_18_cert.property (
    valid_cons (o := data199_19) data199_19_cert.property (
    valid_cons (o := data199_20) data199_20_cert.property (
    valid_cons (o := data199_21) data199_21_cert.property (
    valid_cons (o := data199_22) data199_22_cert.property (
    valid_cons (o := data199_23) data199_23_cert.property (
    valid_cons (o := data199_24) data199_24_cert.property (
    valid_cons (o := data199_25) data199_25_cert.property (
    valid_cons (o := data199_26) data199_26_cert.property (
    valid_empty)))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row199 : Covered 199 :=
  col28 199 (by decide) runs199 [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert199 (by decide +kernel)

private def data214_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data214_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 0 (by decide +kernel)⟩

private def data214_0_s2 : {v : ℕ // Piece 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 v} :=
  ⟨0, certify 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 0 (by decide +kernel)⟩

private def data214_0_s3 : {v : ℕ // Piece 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 v} :=
  ⟨1, certify 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 1 (by decide +kernel)⟩

private def data214_0_s4 : {v : ℕ // Piece 48076088562799171875 28644356956565001271 2147483648 26447628053703946651 v} :=
  ⟨0, certify 48076088562799171875 28644356956565001271 2147483648 26447628053703946651 0 (by decide +kernel)⟩

private def data214_0_s5 : {v : ℕ // Piece 48076088562799171875 26447628053703946651 2147483648 44201066538787986556 v} :=
  ⟨1, certify 48076088562799171875 26447628053703946651 2147483648 44201066538787986556 1 (by decide +kernel)⟩

private def data214_0_s6 : {v : ℕ // Piece 48076088562799171875 44201066538787986556 219737465 46429347811341807617 v} :=
  ⟨0, certify 48076088562799171875 44201066538787986556 219737465 46429347811341807617 0 (by decide +kernel)⟩

private def data214_0 : Record := (48076088562799171875, 1, 13104639353, 46429347811341807617, 1)

private def data214_0_cert : {o : Record // Valid o} :=
  ⟨data214_0, finish data214_0 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_0_s0.property data214_0_s1.property) data214_0_s2.property) data214_0_s3.property) data214_0_s4.property) data214_0_s5.property) data214_0_s6.property) (by decide +kernel)⟩

private def data214_1_s0 : {v : ℕ // Piece 48076088562799171875 35857820308867481632 2147483648 26475691412633613217 v} :=
  ⟨0, certify 48076088562799171875 35857820308867481632 2147483648 26475691412633613217 0 (by decide +kernel)⟩

private def data214_1_s1 : {v : ℕ // Piece 48076088562799171875 26475691412633613217 2147483648 38989947840672796102 v} :=
  ⟨0, certify 48076088562799171875 26475691412633613217 2147483648 38989947840672796102 0 (by decide +kernel)⟩

private def data214_1_s2 : {v : ℕ // Piece 48076088562799171875 38989947840672796102 2147483648 46326785464035588037 v} :=
  ⟨1, certify 48076088562799171875 38989947840672796102 2147483648 46326785464035588037 1 (by decide +kernel)⟩

private def data214_1_s3 : {v : ℕ // Piece 48076088562799171875 46326785464035588037 2147483648 14746810268328263647 v} :=
  ⟨0, certify 48076088562799171875 46326785464035588037 2147483648 14746810268328263647 0 (by decide +kernel)⟩

private def data214_1_s4 : {v : ℕ // Piece 48076088562799171875 14746810268328263647 2147483648 4287591415494570682 v} :=
  ⟨0, certify 48076088562799171875 14746810268328263647 2147483648 4287591415494570682 0 (by decide +kernel)⟩

private def data214_1_s5 : {v : ℕ // Piece 48076088562799171875 4287591415494570682 2147483648 24922821151814236267 v} :=
  ⟨0, certify 48076088562799171875 4287591415494570682 2147483648 24922821151814236267 0 (by decide +kernel)⟩

private def data214_1_s6 : {v : ℕ // Piece 48076088562799171875 24922821151814236267 219737465 104172681021128444 v} :=
  ⟨0, certify 48076088562799171875 24922821151814236267 219737465 104172681021128444 0 (by decide +kernel)⟩

private def data214_1 : Record := (48076088562799171875, 35857820308867481632, 13104639353, 104172681021128444, 1)

private def data214_1_cert : {o : Record // Valid o} :=
  ⟨data214_1, finish data214_1 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_1_s0.property data214_1_s1.property) data214_1_s2.property) data214_1_s3.property) data214_1_s4.property) data214_1_s5.property) data214_1_s6.property) (by decide +kernel)⟩

private def data214_2_s0 : {v : ℕ // Piece 48076088562799171875 32424793496991010749 2147483648 5116041721822358469 v} :=
  ⟨1, certify 48076088562799171875 32424793496991010749 2147483648 5116041721822358469 1 (by decide +kernel)⟩

private def data214_2_s1 : {v : ℕ // Piece 48076088562799171875 5116041721822358469 2147483648 35236427032431723414 v} :=
  ⟨1, certify 48076088562799171875 5116041721822358469 2147483648 35236427032431723414 1 (by decide +kernel)⟩

private def data214_2_s2 : {v : ℕ // Piece 48076088562799171875 35236427032431723414 2147483648 35117014892053237959 v} :=
  ⟨1, certify 48076088562799171875 35236427032431723414 2147483648 35117014892053237959 1 (by decide +kernel)⟩

private def data214_2_s3 : {v : ℕ // Piece 48076088562799171875 35117014892053237959 2147483648 18251223197045880729 v} :=
  ⟨0, certify 48076088562799171875 35117014892053237959 2147483648 18251223197045880729 0 (by decide +kernel)⟩

private def data214_2_s4 : {v : ℕ // Piece 48076088562799171875 18251223197045880729 2147483648 39007039158945629724 v} :=
  ⟨1, certify 48076088562799171875 18251223197045880729 2147483648 39007039158945629724 1 (by decide +kernel)⟩

private def data214_2_s5 : {v : ℕ // Piece 48076088562799171875 39007039158945629724 2147483648 18439452404409381069 v} :=
  ⟨0, certify 48076088562799171875 39007039158945629724 2147483648 18439452404409381069 0 (by decide +kernel)⟩

private def data214_2_s6 : {v : ℕ // Piece 48076088562799171875 18439452404409381069 219737465 42393561473303872008 v} :=
  ⟨1, certify 48076088562799171875 18439452404409381069 219737465 42393561473303872008 1 (by decide +kernel)⟩

private def data214_2 : Record := (48076088562799171875, 32424793496991010749, 13104639353, 42393561473303872008, 1)

private def data214_2_cert : {o : Record // Valid o} :=
  ⟨data214_2, finish data214_2 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_2_s0.property data214_2_s1.property) data214_2_s2.property) data214_2_s3.property) data214_2_s4.property) data214_2_s5.property) data214_2_s6.property) (by decide +kernel)⟩

private def data214_3_s0 : {v : ℕ // Piece 48076088562799171875 5973756949795681418 2147483648 34677411276037100708 v} :=
  ⟨1, certify 48076088562799171875 5973756949795681418 2147483648 34677411276037100708 1 (by decide +kernel)⟩

private def data214_3_s1 : {v : ℕ // Piece 48076088562799171875 34677411276037100708 2147483648 31196722707249635573 v} :=
  ⟨0, certify 48076088562799171875 34677411276037100708 2147483648 31196722707249635573 0 (by decide +kernel)⟩

private def data214_3_s2 : {v : ℕ // Piece 48076088562799171875 31196722707249635573 2147483648 183511247212718888 v} :=
  ⟨0, certify 48076088562799171875 31196722707249635573 2147483648 183511247212718888 0 (by decide +kernel)⟩

private def data214_3_s3 : {v : ℕ // Piece 48076088562799171875 183511247212718888 2147483648 33407419744115410403 v} :=
  ⟨1, certify 48076088562799171875 183511247212718888 2147483648 33407419744115410403 1 (by decide +kernel)⟩

private def data214_3_s4 : {v : ℕ // Piece 48076088562799171875 33407419744115410403 2147483648 18002839343272671743 v} :=
  ⟨1, certify 48076088562799171875 33407419744115410403 2147483648 18002839343272671743 1 (by decide +kernel)⟩

private def data214_3_s5 : {v : ℕ // Piece 48076088562799171875 18002839343272671743 2147483648 20742672080609094533 v} :=
  ⟨1, certify 48076088562799171875 18002839343272671743 2147483648 20742672080609094533 1 (by decide +kernel)⟩

private def data214_3_s6 : {v : ℕ // Piece 48076088562799171875 20742672080609094533 219737465 27045406200920917156 v} :=
  ⟨0, certify 48076088562799171875 20742672080609094533 219737465 27045406200920917156 0 (by decide +kernel)⟩

private def data214_3 : Record := (48076088562799171875, 5973756949795681418, 13104639353, 27045406200920917156, 0)

private def data214_3_cert : {o : Record // Valid o} :=
  ⟨data214_3, finish data214_3 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_3_s0.property data214_3_s1.property) data214_3_s2.property) data214_3_s3.property) data214_3_s4.property) data214_3_s5.property) data214_3_s6.property) (by decide +kernel)⟩

private def data214_4_s0 : {v : ℕ // Piece 48076088562799171875 6953484688415376146 2147483648 15553032578732724026 v} :=
  ⟨1, certify 48076088562799171875 6953484688415376146 2147483648 15553032578732724026 1 (by decide +kernel)⟩

private def data214_4_s1 : {v : ℕ // Piece 48076088562799171875 15553032578732724026 2147483648 5093102064798460181 v} :=
  ⟨1, certify 48076088562799171875 15553032578732724026 2147483648 5093102064798460181 1 (by decide +kernel)⟩

private def data214_4_s2 : {v : ℕ // Piece 48076088562799171875 5093102064798460181 2147483648 8150204055490664111 v} :=
  ⟨0, certify 48076088562799171875 5093102064798460181 2147483648 8150204055490664111 0 (by decide +kernel)⟩

private def data214_4_s3 : {v : ℕ // Piece 48076088562799171875 8150204055490664111 2147483648 27237264334348956566 v} :=
  ⟨1, certify 48076088562799171875 8150204055490664111 2147483648 27237264334348956566 1 (by decide +kernel)⟩

private def data214_4_s4 : {v : ℕ // Piece 48076088562799171875 27237264334348956566 2147483648 2952005201017518296 v} :=
  ⟨0, certify 48076088562799171875 27237264334348956566 2147483648 2952005201017518296 0 (by decide +kernel)⟩

private def data214_4_s5 : {v : ℕ // Piece 48076088562799171875 2952005201017518296 2147483648 4848749446682202551 v} :=
  ⟨1, certify 48076088562799171875 2952005201017518296 2147483648 4848749446682202551 1 (by decide +kernel)⟩

private def data214_4_s6 : {v : ℕ // Piece 48076088562799171875 4848749446682202551 219737465 39990683094567372832 v} :=
  ⟨1, certify 48076088562799171875 4848749446682202551 219737465 39990683094567372832 1 (by decide +kernel)⟩

private def data214_4 : Record := (48076088562799171875, 6953484688415376146, 13104639353, 39990683094567372832, 1)

private def data214_4_cert : {o : Record // Valid o} :=
  ⟨data214_4, finish data214_4 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_4_s0.property data214_4_s1.property) data214_4_s2.property) data214_4_s3.property) data214_4_s4.property) data214_4_s5.property) data214_4_s6.property) (by decide +kernel)⟩

private def data214_5_s0 : {v : ℕ // Piece 48076088562799171875 4410777429986155347 2147483648 9119430333259444632 v} :=
  ⟨1, certify 48076088562799171875 4410777429986155347 2147483648 9119430333259444632 1 (by decide +kernel)⟩

private def data214_5_s1 : {v : ℕ // Piece 48076088562799171875 9119430333259444632 2147483648 39511725666936997467 v} :=
  ⟨1, certify 48076088562799171875 9119430333259444632 2147483648 39511725666936997467 1 (by decide +kernel)⟩

private def data214_5_s2 : {v : ℕ // Piece 48076088562799171875 39511725666936997467 2147483648 13437015462451848477 v} :=
  ⟨1, certify 48076088562799171875 39511725666936997467 2147483648 13437015462451848477 1 (by decide +kernel)⟩

private def data214_5_s3 : {v : ℕ // Piece 48076088562799171875 13437015462451848477 2147483648 32925260238032367912 v} :=
  ⟨0, certify 48076088562799171875 13437015462451848477 2147483648 32925260238032367912 0 (by decide +kernel)⟩

private def data214_5_s4 : {v : ℕ // Piece 48076088562799171875 32925260238032367912 2147483648 36821642393718267897 v} :=
  ⟨1, certify 48076088562799171875 32925260238032367912 2147483648 36821642393718267897 1 (by decide +kernel)⟩

private def data214_5_s5 : {v : ℕ // Piece 48076088562799171875 36821642393718267897 2147483648 15563289816180749307 v} :=
  ⟨0, certify 48076088562799171875 36821642393718267897 2147483648 15563289816180749307 0 (by decide +kernel)⟩

private def data214_5_s6 : {v : ℕ // Piece 48076088562799171875 15563289816180749307 219737465 46211396060555065599 v} :=
  ⟨1, certify 48076088562799171875 15563289816180749307 219737465 46211396060555065599 1 (by decide +kernel)⟩

private def data214_5 : Record := (48076088562799171875, 4410777429986155347, 13104639353, 46211396060555065599, 1)

private def data214_5_cert : {o : Record // Valid o} :=
  ⟨data214_5, finish data214_5 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_5_s0.property data214_5_s1.property) data214_5_s2.property) data214_5_s3.property) data214_5_s4.property) data214_5_s5.property) data214_5_s6.property) (by decide +kernel)⟩

private def data214_6_s0 : {v : ℕ // Piece 48076088562799171875 22321825014421650379 2147483648 34003389273342935749 v} :=
  ⟨1, certify 48076088562799171875 22321825014421650379 2147483648 34003389273342935749 1 (by decide +kernel)⟩

private def data214_6_s1 : {v : ℕ // Piece 48076088562799171875 34003389273342935749 2147483648 13600505648003002219 v} :=
  ⟨1, certify 48076088562799171875 34003389273342935749 2147483648 13600505648003002219 1 (by decide +kernel)⟩

private def data214_6_s2 : {v : ℕ // Piece 48076088562799171875 13600505648003002219 2147483648 9507338881266945289 v} :=
  ⟨1, certify 48076088562799171875 13600505648003002219 2147483648 9507338881266945289 1 (by decide +kernel)⟩

private def data214_6_s3 : {v : ℕ // Piece 48076088562799171875 9507338881266945289 2147483648 1408312905843147334 v} :=
  ⟨0, certify 48076088562799171875 9507338881266945289 2147483648 1408312905843147334 0 (by decide +kernel)⟩

private def data214_6_s4 : {v : ℕ // Piece 48076088562799171875 1408312905843147334 2147483648 12146400822414290104 v} :=
  ⟨1, certify 48076088562799171875 1408312905843147334 2147483648 12146400822414290104 1 (by decide +kernel)⟩

private def data214_6_s5 : {v : ℕ // Piece 48076088562799171875 12146400822414290104 2147483648 22682182297502585974 v} :=
  ⟨1, certify 48076088562799171875 12146400822414290104 2147483648 22682182297502585974 1 (by decide +kernel)⟩

private def data214_6_s6 : {v : ℕ // Piece 48076088562799171875 22682182297502585974 219737465 4099755154340730593 v} :=
  ⟨0, certify 48076088562799171875 22682182297502585974 219737465 4099755154340730593 0 (by decide +kernel)⟩

private def data214_6 : Record := (48076088562799171875, 22321825014421650379, 13104639353, 4099755154340730593, 1)

private def data214_6_cert : {o : Record // Valid o} :=
  ⟨data214_6, finish data214_6 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_6_s0.property data214_6_s1.property) data214_6_s2.property) data214_6_s3.property) data214_6_s4.property) data214_6_s5.property) data214_6_s6.property) (by decide +kernel)⟩

private def data214_7_s0 : {v : ℕ // Piece 48076088562799171875 45106789717264386703 2147483648 45705791734619533918 v} :=
  ⟨0, certify 48076088562799171875 45106789717264386703 2147483648 45705791734619533918 0 (by decide +kernel)⟩

private def data214_7_s1 : {v : ℕ // Piece 48076088562799171875 45705791734619533918 2147483648 25453934353658965708 v} :=
  ⟨0, certify 48076088562799171875 45705791734619533918 2147483648 25453934353658965708 0 (by decide +kernel)⟩

private def data214_7_s2 : {v : ℕ // Piece 48076088562799171875 25453934353658965708 2147483648 39475372073259513073 v} :=
  ⟨0, certify 48076088562799171875 25453934353658965708 2147483648 39475372073259513073 0 (by decide +kernel)⟩

private def data214_7_s3 : {v : ℕ // Piece 48076088562799171875 39475372073259513073 2147483648 38144534170558905763 v} :=
  ⟨0, certify 48076088562799171875 39475372073259513073 2147483648 38144534170558905763 0 (by decide +kernel)⟩

private def data214_7_s4 : {v : ℕ // Piece 48076088562799171875 38144534170558905763 2147483648 46266551323868156653 v} :=
  ⟨0, certify 48076088562799171875 38144534170558905763 2147483648 46266551323868156653 0 (by decide +kernel)⟩

private def data214_7_s5 : {v : ℕ // Piece 48076088562799171875 46266551323868156653 2147483648 33491813409034586743 v} :=
  ⟨1, certify 48076088562799171875 46266551323868156653 2147483648 33491813409034586743 1 (by decide +kernel)⟩

private def data214_7_s6 : {v : ℕ // Piece 48076088562799171875 33491813409034586743 219737465 45372968600817729251 v} :=
  ⟨0, certify 48076088562799171875 33491813409034586743 219737465 45372968600817729251 0 (by decide +kernel)⟩

private def data214_7 : Record := (48076088562799171875, 45106789717264386703, 13104639353, 45372968600817729251, 1)

private def data214_7_cert : {o : Record // Valid o} :=
  ⟨data214_7, finish data214_7 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_7_s0.property data214_7_s1.property) data214_7_s2.property) data214_7_s3.property) data214_7_s4.property) data214_7_s5.property) data214_7_s6.property) (by decide +kernel)⟩

private def data214_8_s0 : {v : ℕ // Piece 48076088562799171875 38333961256648163031 2147483648 48032376256368896211 v} :=
  ⟨1, certify 48076088562799171875 38333961256648163031 2147483648 48032376256368896211 1 (by decide +kernel)⟩

private def data214_8_s1 : {v : ℕ // Piece 48076088562799171875 48032376256368896211 2147483648 8391730581264361041 v} :=
  ⟨1, certify 48076088562799171875 48032376256368896211 2147483648 8391730581264361041 1 (by decide +kernel)⟩

private def data214_8_s2 : {v : ℕ // Piece 48076088562799171875 8391730581264361041 2147483648 46114386793304391396 v} :=
  ⟨0, certify 48076088562799171875 8391730581264361041 2147483648 46114386793304391396 0 (by decide +kernel)⟩

private def data214_8_s3 : {v : ℕ // Piece 48076088562799171875 46114386793304391396 2147483648 8600617986380774901 v} :=
  ⟨0, certify 48076088562799171875 46114386793304391396 2147483648 8600617986380774901 0 (by decide +kernel)⟩

private def data214_8_s4 : {v : ℕ // Piece 48076088562799171875 8600617986380774901 2147483648 7648601610429443556 v} :=
  ⟨0, certify 48076088562799171875 8600617986380774901 2147483648 7648601610429443556 0 (by decide +kernel)⟩

private def data214_8_s5 : {v : ℕ // Piece 48076088562799171875 7648601610429443556 2147483648 42138509731516804986 v} :=
  ⟨1, certify 48076088562799171875 7648601610429443556 2147483648 42138509731516804986 1 (by decide +kernel)⟩

private def data214_8_s6 : {v : ℕ // Piece 48076088562799171875 42138509731516804986 219737465 804282066184325877 v} :=
  ⟨1, certify 48076088562799171875 42138509731516804986 219737465 804282066184325877 1 (by decide +kernel)⟩

private def data214_8 : Record := (48076088562799171875, 38333961256648163031, 13104639353, 804282066184325877, 0)

private def data214_8_cert : {o : Record // Valid o} :=
  ⟨data214_8, finish data214_8 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_8_s0.property data214_8_s1.property) data214_8_s2.property) data214_8_s3.property) data214_8_s4.property) data214_8_s5.property) data214_8_s6.property) (by decide +kernel)⟩

private def data214_9_s0 : {v : ℕ // Piece 48076088562799171875 20951819638107029417 2147483648 38958632058336882677 v} :=
  ⟨0, certify 48076088562799171875 20951819638107029417 2147483648 38958632058336882677 0 (by decide +kernel)⟩

private def data214_9_s1 : {v : ℕ // Piece 48076088562799171875 38958632058336882677 2147483648 21514900644909393737 v} :=
  ⟨1, certify 48076088562799171875 38958632058336882677 2147483648 21514900644909393737 1 (by decide +kernel)⟩

private def data214_9_s2 : {v : ℕ // Piece 48076088562799171875 21514900644909393737 2147483648 38708705399199596597 v} :=
  ⟨1, certify 48076088562799171875 21514900644909393737 2147483648 38708705399199596597 1 (by decide +kernel)⟩

private def data214_9_s3 : {v : ℕ // Piece 48076088562799171875 38708705399199596597 2147483648 15511367395589014007 v} :=
  ⟨1, certify 48076088562799171875 38708705399199596597 2147483648 15511367395589014007 1 (by decide +kernel)⟩

private def data214_9_s4 : {v : ℕ // Piece 48076088562799171875 15511367395589014007 2147483648 17824653581483382467 v} :=
  ⟨0, certify 48076088562799171875 15511367395589014007 2147483648 17824653581483382467 0 (by decide +kernel)⟩

private def data214_9_s5 : {v : ℕ // Piece 48076088562799171875 17824653581483382467 2147483648 991055298736939727 v} :=
  ⟨1, certify 48076088562799171875 17824653581483382467 2147483648 991055298736939727 1 (by decide +kernel)⟩

private def data214_9_s6 : {v : ℕ // Piece 48076088562799171875 991055298736939727 219737465 18986640608603028664 v} :=
  ⟨1, certify 48076088562799171875 991055298736939727 219737465 18986640608603028664 1 (by decide +kernel)⟩

private def data214_9 : Record := (48076088562799171875, 20951819638107029417, 13104639353, 18986640608603028664, 1)

private def data214_9_cert : {o : Record // Valid o} :=
  ⟨data214_9, finish data214_9 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_9_s0.property data214_9_s1.property) data214_9_s2.property) data214_9_s3.property) data214_9_s4.property) data214_9_s5.property) data214_9_s6.property) (by decide +kernel)⟩

private def data214_10_s0 : {v : ℕ // Piece 48076088562799171875 42913547782068390119 2147483648 10386210782875510814 v} :=
  ⟨1, certify 48076088562799171875 42913547782068390119 2147483648 10386210782875510814 1 (by decide +kernel)⟩

private def data214_10_s1 : {v : ℕ // Piece 48076088562799171875 10386210782875510814 2147483648 264146584169875484 v} :=
  ⟨0, certify 48076088562799171875 10386210782875510814 2147483648 264146584169875484 0 (by decide +kernel)⟩

private def data214_10_s2 : {v : ℕ // Piece 48076088562799171875 264146584169875484 2147483648 17757668457792825254 v} :=
  ⟨1, certify 48076088562799171875 264146584169875484 2147483648 17757668457792825254 1 (by decide +kernel)⟩

private def data214_10_s3 : {v : ℕ // Piece 48076088562799171875 17757668457792825254 2147483648 9698153658797872499 v} :=
  ⟨1, certify 48076088562799171875 17757668457792825254 2147483648 9698153658797872499 1 (by decide +kernel)⟩

private def data214_10_s4 : {v : ℕ // Piece 48076088562799171875 9698153658797872499 2147483648 43455799900615619594 v} :=
  ⟨0, certify 48076088562799171875 9698153658797872499 2147483648 43455799900615619594 0 (by decide +kernel)⟩

private def data214_10_s5 : {v : ℕ // Piece 48076088562799171875 43455799900615619594 2147483648 34686828901008380789 v} :=
  ⟨0, certify 48076088562799171875 43455799900615619594 2147483648 34686828901008380789 0 (by decide +kernel)⟩

private def data214_10_s6 : {v : ℕ // Piece 48076088562799171875 34686828901008380789 219737465 12103398861005095798 v} :=
  ⟨1, certify 48076088562799171875 34686828901008380789 219737465 12103398861005095798 1 (by decide +kernel)⟩

private def data214_10 : Record := (48076088562799171875, 42913547782068390119, 13104639353, 12103398861005095798, 0)

private def data214_10_cert : {o : Record // Valid o} :=
  ⟨data214_10, finish data214_10 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_10_s0.property data214_10_s1.property) data214_10_s2.property) data214_10_s3.property) data214_10_s4.property) data214_10_s5.property) data214_10_s6.property) (by decide +kernel)⟩

private def data214_11_s0 : {v : ℕ // Piece 48076088562799171875 17292555585703388508 2147483648 42526829517679279248 v} :=
  ⟨1, certify 48076088562799171875 17292555585703388508 2147483648 42526829517679279248 1 (by decide +kernel)⟩

private def data214_11_s1 : {v : ℕ // Piece 48076088562799171875 42526829517679279248 2147483648 33939076424960285313 v} :=
  ⟨1, certify 48076088562799171875 42526829517679279248 2147483648 33939076424960285313 1 (by decide +kernel)⟩

private def data214_11_s2 : {v : ℕ // Piece 48076088562799171875 33939076424960285313 2147483648 46399907951904863328 v} :=
  ⟨1, certify 48076088562799171875 33939076424960285313 2147483648 46399907951904863328 1 (by decide +kernel)⟩

private def data214_11_s3 : {v : ℕ // Piece 48076088562799171875 46399907951904863328 2147483648 35051749614096043668 v} :=
  ⟨0, certify 48076088562799171875 46399907951904863328 2147483648 35051749614096043668 0 (by decide +kernel)⟩

private def data214_11_s4 : {v : ℕ // Piece 48076088562799171875 35051749614096043668 2147483648 20461520832200080458 v} :=
  ⟨1, certify 48076088562799171875 35051749614096043668 2147483648 20461520832200080458 1 (by decide +kernel)⟩

private def data214_11_s5 : {v : ℕ // Piece 48076088562799171875 20461520832200080458 2147483648 35118961268304867198 v} :=
  ⟨1, certify 48076088562799171875 20461520832200080458 2147483648 35118961268304867198 1 (by decide +kernel)⟩

private def data214_11_s6 : {v : ℕ // Piece 48076088562799171875 35118961268304867198 219737465 10981399633109259186 v} :=
  ⟨1, certify 48076088562799171875 35118961268304867198 219737465 10981399633109259186 1 (by decide +kernel)⟩

private def data214_11 : Record := (48076088562799171875, 17292555585703388508, 13104639353, 10981399633109259186, 0)

private def data214_11_cert : {o : Record // Valid o} :=
  ⟨data214_11, finish data214_11 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_11_s0.property data214_11_s1.property) data214_11_s2.property) data214_11_s3.property) data214_11_s4.property) data214_11_s5.property) data214_11_s6.property) (by decide +kernel)⟩

private def data214_12_s0 : {v : ℕ // Piece 48076088562799171875 3096877612624085146 2147483648 29027529878791046776 v} :=
  ⟨1, certify 48076088562799171875 3096877612624085146 2147483648 29027529878791046776 1 (by decide +kernel)⟩

private def data214_12_s1 : {v : ℕ // Piece 48076088562799171875 29027529878791046776 2147483648 4400433792454762306 v} :=
  ⟨1, certify 48076088562799171875 29027529878791046776 2147483648 4400433792454762306 1 (by decide +kernel)⟩

private def data214_12_s2 : {v : ℕ // Piece 48076088562799171875 4400433792454762306 2147483648 18260669700703389361 v} :=
  ⟨1, certify 48076088562799171875 4400433792454762306 2147483648 18260669700703389361 1 (by decide +kernel)⟩

private def data214_12_s3 : {v : ℕ // Piece 48076088562799171875 18260669700703389361 2147483648 21173441064254861191 v} :=
  ⟨0, certify 48076088562799171875 18260669700703389361 2147483648 21173441064254861191 0 (by decide +kernel)⟩

private def data214_12_s4 : {v : ℕ // Piece 48076088562799171875 21173441064254861191 2147483648 26404194193404921046 v} :=
  ⟨1, certify 48076088562799171875 21173441064254861191 2147483648 26404194193404921046 1 (by decide +kernel)⟩

private def data214_12_s5 : {v : ℕ // Piece 48076088562799171875 26404194193404921046 2147483648 15515456776100578426 v} :=
  ⟨0, certify 48076088562799171875 26404194193404921046 2147483648 15515456776100578426 0 (by decide +kernel)⟩

private def data214_12_s6 : {v : ℕ // Piece 48076088562799171875 15515456776100578426 219737465 30120821337818669582 v} :=
  ⟨1, certify 48076088562799171875 15515456776100578426 219737465 30120821337818669582 1 (by decide +kernel)⟩

private def data214_12 : Record := (48076088562799171875, 3096877612624085146, 13104639353, 30120821337818669582, 1)

private def data214_12_cert : {o : Record // Valid o} :=
  ⟨data214_12, finish data214_12 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_12_s0.property data214_12_s1.property) data214_12_s2.property) data214_12_s3.property) data214_12_s4.property) data214_12_s5.property) data214_12_s6.property) (by decide +kernel)⟩

private def data214_13_s0 : {v : ℕ // Piece 48076088562799171875 12854592504779290597 2147483648 42927579754002668632 v} :=
  ⟨1, certify 48076088562799171875 12854592504779290597 2147483648 42927579754002668632 1 (by decide +kernel)⟩

private def data214_13_s1 : {v : ℕ // Piece 48076088562799171875 42927579754002668632 2147483648 31123740743520050842 v} :=
  ⟨1, certify 48076088562799171875 42927579754002668632 2147483648 31123740743520050842 1 (by decide +kernel)⟩

private def data214_13_s2 : {v : ℕ // Piece 48076088562799171875 31123740743520050842 2147483648 8784200576902987477 v} :=
  ⟨1, certify 48076088562799171875 31123740743520050842 2147483648 8784200576902987477 1 (by decide +kernel)⟩

private def data214_13_s3 : {v : ℕ // Piece 48076088562799171875 8784200576902987477 2147483648 26067197725452536287 v} :=
  ⟨0, certify 48076088562799171875 8784200576902987477 2147483648 26067197725452536287 0 (by decide +kernel)⟩

private def data214_13_s4 : {v : ℕ // Piece 48076088562799171875 26067197725452536287 2147483648 13491173785030190647 v} :=
  ⟨0, certify 48076088562799171875 26067197725452536287 2147483648 13491173785030190647 0 (by decide +kernel)⟩

private def data214_13_s5 : {v : ℕ // Piece 48076088562799171875 13491173785030190647 2147483648 2922255411659354557 v} :=
  ⟨0, certify 48076088562799171875 13491173785030190647 2147483648 2922255411659354557 0 (by decide +kernel)⟩

private def data214_13_s6 : {v : ℕ // Piece 48076088562799171875 2922255411659354557 219737465 24254541698712014849 v} :=
  ⟨0, certify 48076088562799171875 2922255411659354557 219737465 24254541698712014849 0 (by decide +kernel)⟩

private def data214_13 : Record := (48076088562799171875, 12854592504779290597, 13104639353, 24254541698712014849, 1)

private def data214_13_cert : {o : Record // Valid o} :=
  ⟨data214_13, finish data214_13 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_13_s0.property data214_13_s1.property) data214_13_s2.property) data214_13_s3.property) data214_13_s4.property) data214_13_s5.property) data214_13_s6.property) (by decide +kernel)⟩

private def data214_14_s0 : {v : ℕ // Piece 48076088562799171875 10635571161495295629 2147483648 20807609609518829124 v} :=
  ⟨0, certify 48076088562799171875 10635571161495295629 2147483648 20807609609518829124 0 (by decide +kernel)⟩

private def data214_14_s1 : {v : ℕ // Piece 48076088562799171875 20807609609518829124 2147483648 4593393407736071844 v} :=
  ⟨0, certify 48076088562799171875 20807609609518829124 2147483648 4593393407736071844 0 (by decide +kernel)⟩

private def data214_14_s2 : {v : ℕ // Piece 48076088562799171875 4593393407736071844 2147483648 46288583639754916164 v} :=
  ⟨0, certify 48076088562799171875 4593393407736071844 2147483648 46288583639754916164 0 (by decide +kernel)⟩

private def data214_14_s3 : {v : ℕ // Piece 48076088562799171875 46288583639754916164 2147483648 3149076235796900709 v} :=
  ⟨1, certify 48076088562799171875 46288583639754916164 2147483648 3149076235796900709 1 (by decide +kernel)⟩

private def data214_14_s4 : {v : ℕ // Piece 48076088562799171875 3149076235796900709 2147483648 8494710158730050979 v} :=
  ⟨0, certify 48076088562799171875 3149076235796900709 2147483648 8494710158730050979 0 (by decide +kernel)⟩

private def data214_14_s5 : {v : ℕ // Piece 48076088562799171875 8494710158730050979 2147483648 44205839553327141849 v} :=
  ⟨1, certify 48076088562799171875 8494710158730050979 2147483648 44205839553327141849 1 (by decide +kernel)⟩

private def data214_14_s6 : {v : ℕ // Piece 48076088562799171875 44205839553327141849 219737465 44800331939609256093 v} :=
  ⟨0, certify 48076088562799171875 44205839553327141849 219737465 44800331939609256093 0 (by decide +kernel)⟩

private def data214_14 : Record := (48076088562799171875, 10635571161495295629, 13104639353, 44800331939609256093, 0)

private def data214_14_cert : {o : Record // Valid o} :=
  ⟨data214_14, finish data214_14 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_14_s0.property data214_14_s1.property) data214_14_s2.property) data214_14_s3.property) data214_14_s4.property) data214_14_s5.property) data214_14_s6.property) (by decide +kernel)⟩

private def data214_15_s0 : {v : ℕ // Piece 48076088562799171875 15115400901097714703 2147483648 46769283510212389418 v} :=
  ⟨1, certify 48076088562799171875 15115400901097714703 2147483648 46769283510212389418 1 (by decide +kernel)⟩

private def data214_15_s1 : {v : ℕ // Piece 48076088562799171875 46769283510212389418 2147483648 32880376129149829958 v} :=
  ⟨0, certify 48076088562799171875 46769283510212389418 2147483648 32880376129149829958 0 (by decide +kernel)⟩

private def data214_15_s2 : {v : ℕ // Piece 48076088562799171875 32880376129149829958 2147483648 18787727796573539198 v} :=
  ⟨0, certify 48076088562799171875 32880376129149829958 2147483648 18787727796573539198 0 (by decide +kernel)⟩

private def data214_15_s3 : {v : ℕ // Piece 48076088562799171875 18787727796573539198 2147483648 13538088186860481263 v} :=
  ⟨1, certify 48076088562799171875 18787727796573539198 2147483648 13538088186860481263 1 (by decide +kernel)⟩

private def data214_15_s4 : {v : ℕ // Piece 48076088562799171875 13538088186860481263 2147483648 5878652003849794028 v} :=
  ⟨1, certify 48076088562799171875 13538088186860481263 2147483648 5878652003849794028 1 (by decide +kernel)⟩

private def data214_15_s5 : {v : ℕ // Piece 48076088562799171875 5878652003849794028 2147483648 11789647308387626618 v} :=
  ⟨1, certify 48076088562799171875 5878652003849794028 2147483648 11789647308387626618 1 (by decide +kernel)⟩

private def data214_15_s6 : {v : ℕ // Piece 48076088562799171875 11789647308387626618 219737465 39477680611930730251 v} :=
  ⟨1, certify 48076088562799171875 11789647308387626618 219737465 39477680611930730251 1 (by decide +kernel)⟩

private def data214_15 : Record := (48076088562799171875, 15115400901097714703, 13104639353, 39477680611930730251, 1)

private def data214_15_cert : {o : Record // Valid o} :=
  ⟨data214_15, finish data214_15 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_15_s0.property data214_15_s1.property) data214_15_s2.property) data214_15_s3.property) data214_15_s4.property) data214_15_s5.property) data214_15_s6.property) (by decide +kernel)⟩

private def data214_16_s0 : {v : ℕ // Piece 48076088562799171875 24528547405923872276 2147483648 35938927392432571556 v} :=
  ⟨0, certify 48076088562799171875 24528547405923872276 2147483648 35938927392432571556 0 (by decide +kernel)⟩

private def data214_16_s1 : {v : ℕ // Piece 48076088562799171875 35938927392432571556 2147483648 17803827905150491736 v} :=
  ⟨0, certify 48076088562799171875 35938927392432571556 2147483648 17803827905150491736 0 (by decide +kernel)⟩

private def data214_16_s2 : {v : ℕ // Piece 48076088562799171875 17803827905150491736 2147483648 6562935216065112941 v} :=
  ⟨0, certify 48076088562799171875 17803827905150491736 2147483648 6562935216065112941 0 (by decide +kernel)⟩

private def data214_16_s3 : {v : ℕ // Piece 48076088562799171875 6562935216065112941 2147483648 41837029207740365921 v} :=
  ⟨1, certify 48076088562799171875 6562935216065112941 2147483648 41837029207740365921 1 (by decide +kernel)⟩

private def data214_16_s4 : {v : ℕ // Piece 48076088562799171875 41837029207740365921 2147483648 7975811349705650801 v} :=
  ⟨0, certify 48076088562799171875 41837029207740365921 2147483648 7975811349705650801 0 (by decide +kernel)⟩

private def data214_16_s5 : {v : ℕ // Piece 48076088562799171875 7975811349705650801 2147483648 13973698133414715206 v} :=
  ⟨1, certify 48076088562799171875 7975811349705650801 2147483648 13973698133414715206 1 (by decide +kernel)⟩

private def data214_16_s6 : {v : ℕ // Piece 48076088562799171875 13973698133414715206 219737465 41745925649710738792 v} :=
  ⟨1, certify 48076088562799171875 13973698133414715206 219737465 41745925649710738792 1 (by decide +kernel)⟩

private def data214_16 : Record := (48076088562799171875, 24528547405923872276, 13104639353, 41745925649710738792, 1)

private def data214_16_cert : {o : Record // Valid o} :=
  ⟨data214_16, finish data214_16 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_16_s0.property data214_16_s1.property) data214_16_s2.property) data214_16_s3.property) data214_16_s4.property) data214_16_s5.property) data214_16_s6.property) (by decide +kernel)⟩

private def data214_17_s0 : {v : ℕ // Piece 48076088562799171875 7718047931475882882 2147483648 10475550257667645717 v} :=
  ⟨1, certify 48076088562799171875 7718047931475882882 2147483648 10475550257667645717 1 (by decide +kernel)⟩

private def data214_17_s1 : {v : ℕ // Piece 48076088562799171875 10475550257667645717 2147483648 21252760220525428602 v} :=
  ⟨1, certify 48076088562799171875 10475550257667645717 2147483648 21252760220525428602 1 (by decide +kernel)⟩

private def data214_17_s2 : {v : ℕ // Piece 48076088562799171875 21252760220525428602 2147483648 13274819814423664287 v} :=
  ⟨1, certify 48076088562799171875 21252760220525428602 2147483648 13274819814423664287 1 (by decide +kernel)⟩

private def data214_17_s3 : {v : ℕ // Piece 48076088562799171875 13274819814423664287 2147483648 26837385683945439897 v} :=
  ⟨0, certify 48076088562799171875 13274819814423664287 2147483648 26837385683945439897 0 (by decide +kernel)⟩

private def data214_17_s4 : {v : ℕ // Piece 48076088562799171875 26837385683945439897 2147483648 22618164299850487557 v} :=
  ⟨0, certify 48076088562799171875 26837385683945439897 2147483648 22618164299850487557 0 (by decide +kernel)⟩

private def data214_17_s5 : {v : ℕ // Piece 48076088562799171875 22618164299850487557 2147483648 23125916613136768767 v} :=
  ⟨0, certify 48076088562799171875 22618164299850487557 2147483648 23125916613136768767 0 (by decide +kernel)⟩

private def data214_17_s6 : {v : ℕ // Piece 48076088562799171875 23125916613136768767 219737465 2986711948451559069 v} :=
  ⟨0, certify 48076088562799171875 23125916613136768767 219737465 2986711948451559069 0 (by decide +kernel)⟩

private def data214_17 : Record := (48076088562799171875, 7718047931475882882, 13104639353, 2986711948451559069, 1)

private def data214_17_cert : {o : Record // Valid o} :=
  ⟨data214_17, finish data214_17 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_17_s0.property data214_17_s1.property) data214_17_s2.property) data214_17_s3.property) data214_17_s4.property) data214_17_s5.property) data214_17_s6.property) (by decide +kernel)⟩

private def data214_18_s0 : {v : ℕ // Piece 48076088562799171875 8706156659410853124 2147483648 20086334283537347094 v} :=
  ⟨1, certify 48076088562799171875 8706156659410853124 2147483648 20086334283537347094 1 (by decide +kernel)⟩

private def data214_18_s1 : {v : ℕ // Piece 48076088562799171875 20086334283537347094 2147483648 41876498235136058289 v} :=
  ⟨1, certify 48076088562799171875 20086334283537347094 2147483648 41876498235136058289 1 (by decide +kernel)⟩

private def data214_18_s2 : {v : ℕ // Piece 48076088562799171875 41876498235136058289 2147483648 28537881659410259709 v} :=
  ⟨1, certify 48076088562799171875 41876498235136058289 2147483648 28537881659410259709 1 (by decide +kernel)⟩

private def data214_18_s3 : {v : ℕ // Piece 48076088562799171875 28537881659410259709 2147483648 39217126370977492479 v} :=
  ⟨0, certify 48076088562799171875 28537881659410259709 2147483648 39217126370977492479 0 (by decide +kernel)⟩

private def data214_18_s4 : {v : ℕ // Piece 48076088562799171875 39217126370977492479 2147483648 13944346819245578349 v} :=
  ⟨1, certify 48076088562799171875 39217126370977492479 2147483648 13944346819245578349 1 (by decide +kernel)⟩

private def data214_18_s5 : {v : ℕ // Piece 48076088562799171875 13944346819245578349 2147483648 44207610121327319694 v} :=
  ⟨1, certify 48076088562799171875 13944346819245578349 2147483648 44207610121327319694 1 (by decide +kernel)⟩

private def data214_18_s6 : {v : ℕ // Piece 48076088562799171875 44207610121327319694 219737465 7410745935987789258 v} :=
  ⟨1, certify 48076088562799171875 44207610121327319694 219737465 7410745935987789258 1 (by decide +kernel)⟩

private def data214_18 : Record := (48076088562799171875, 8706156659410853124, 13104639353, 7410745935987789258, 0)

private def data214_18_cert : {o : Record // Valid o} :=
  ⟨data214_18, finish data214_18 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_18_s0.property data214_18_s1.property) data214_18_s2.property) data214_18_s3.property) data214_18_s4.property) data214_18_s5.property) data214_18_s6.property) (by decide +kernel)⟩

private def data214_19_s0 : {v : ℕ // Piece 48076088562799171875 6984984328437356793 2147483648 45457191408613521708 v} :=
  ⟨0, certify 48076088562799171875 6984984328437356793 2147483648 45457191408613521708 0 (by decide +kernel)⟩

private def data214_19_s1 : {v : ℕ // Piece 48076088562799171875 45457191408613521708 2147483648 43574037944579858448 v} :=
  ⟨0, certify 48076088562799171875 45457191408613521708 2147483648 43574037944579858448 0 (by decide +kernel)⟩

private def data214_19_s2 : {v : ℕ // Piece 48076088562799171875 43574037944579858448 2147483648 44418887148039081138 v} :=
  ⟨0, certify 48076088562799171875 43574037944579858448 2147483648 44418887148039081138 0 (by decide +kernel)⟩

private def data214_19_s3 : {v : ℕ // Piece 48076088562799171875 44418887148039081138 2147483648 42705518543072640153 v} :=
  ⟨1, certify 48076088562799171875 44418887148039081138 2147483648 42705518543072640153 1 (by decide +kernel)⟩

private def data214_19_s4 : {v : ℕ // Piece 48076088562799171875 42705518543072640153 2147483648 8746810284239606493 v} :=
  ⟨1, certify 48076088562799171875 42705518543072640153 2147483648 8746810284239606493 1 (by decide +kernel)⟩

private def data214_19_s5 : {v : ℕ // Piece 48076088562799171875 8746810284239606493 2147483648 29287360353201978033 v} :=
  ⟨0, certify 48076088562799171875 8746810284239606493 2147483648 29287360353201978033 0 (by decide +kernel)⟩

private def data214_19_s6 : {v : ℕ // Piece 48076088562799171875 29287360353201978033 219737465 21255808186897623531 v} :=
  ⟨1, certify 48076088562799171875 29287360353201978033 219737465 21255808186897623531 1 (by decide +kernel)⟩

private def data214_19 : Record := (48076088562799171875, 6984984328437356793, 13104639353, 21255808186897623531, 1)

private def data214_19_cert : {o : Record // Valid o} :=
  ⟨data214_19, finish data214_19 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_19_s0.property data214_19_s1.property) data214_19_s2.property) data214_19_s3.property) data214_19_s4.property) data214_19_s5.property) data214_19_s6.property) (by decide +kernel)⟩

private def data214_20_s0 : {v : ℕ // Piece 48076088562799171875 18252619212903340275 2147483648 10016472136761432900 v} :=
  ⟨0, certify 48076088562799171875 18252619212903340275 2147483648 10016472136761432900 0 (by decide +kernel)⟩

private def data214_20_s1 : {v : ℕ // Piece 48076088562799171875 10016472136761432900 2147483648 29620022067198257400 v} :=
  ⟨1, certify 48076088562799171875 10016472136761432900 2147483648 29620022067198257400 1 (by decide +kernel)⟩

private def data214_20_s2 : {v : ℕ // Piece 48076088562799171875 29620022067198257400 2147483648 43782120340274410650 v} :=
  ⟨1, certify 48076088562799171875 29620022067198257400 2147483648 43782120340274410650 1 (by decide +kernel)⟩

private def data214_20_s3 : {v : ℕ // Piece 48076088562799171875 43782120340274410650 2147483648 30911621283169708275 v} :=
  ⟨1, certify 48076088562799171875 43782120340274410650 2147483648 30911621283169708275 1 (by decide +kernel)⟩

private def data214_20_s4 : {v : ℕ // Piece 48076088562799171875 30911621283169708275 2147483648 43566148375242278400 v} :=
  ⟨1, certify 48076088562799171875 30911621283169708275 2147483648 43566148375242278400 1 (by decide +kernel)⟩

private def data214_20_s5 : {v : ℕ // Piece 48076088562799171875 43566148375242278400 2147483648 11470692780256702275 v} :=
  ⟨0, certify 48076088562799171875 43566148375242278400 2147483648 11470692780256702275 0 (by decide +kernel)⟩

private def data214_20_s6 : {v : ℕ // Piece 48076088562799171875 11470692780256702275 219737465 5889868067971140300 v} :=
  ⟨0, certify 48076088562799171875 11470692780256702275 219737465 5889868067971140300 0 (by decide +kernel)⟩

private def data214_20 : Record := (48076088562799171875, 18252619212903340275, 13104639353, 5889868067971140300, 0)

private def data214_20_cert : {o : Record // Valid o} :=
  ⟨data214_20, finish data214_20 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_20_s0.property data214_20_s1.property) data214_20_s2.property) data214_20_s3.property) data214_20_s4.property) data214_20_s5.property) data214_20_s6.property) (by decide +kernel)⟩

private def data214_21_s0 : {v : ℕ // Piece 48076088562799171875 32567460432439830750 2147483648 41751440551254784500 v} :=
  ⟨0, certify 48076088562799171875 32567460432439830750 2147483648 41751440551254784500 0 (by decide +kernel)⟩

private def data214_21_s1 : {v : ℕ // Piece 48076088562799171875 41751440551254784500 2147483648 40062064527103257000 v} :=
  ⟨0, certify 48076088562799171875 41751440551254784500 2147483648 40062064527103257000 0 (by decide +kernel)⟩

private def data214_21_s2 : {v : ℕ // Piece 48076088562799171875 40062064527103257000 2147483648 12355633980126482625 v} :=
  ⟨0, certify 48076088562799171875 40062064527103257000 2147483648 12355633980126482625 0 (by decide +kernel)⟩

private def data214_21_s3 : {v : ℕ // Piece 48076088562799171875 12355633980126482625 2147483648 7511961833372164500 v} :=
  ⟨0, certify 48076088562799171875 12355633980126482625 2147483648 7511961833372164500 0 (by decide +kernel)⟩

private def data214_21_s4 : {v : ℕ // Piece 48076088562799171875 7511961833372164500 2147483648 21101759115021302625 v} :=
  ⟨1, certify 48076088562799171875 7511961833372164500 2147483648 21101759115021302625 1 (by decide +kernel)⟩

private def data214_21_s5 : {v : ℕ // Piece 48076088562799171875 21101759115021302625 2147483648 39529886626921600125 v} :=
  ⟨1, certify 48076088562799171875 21101759115021302625 2147483648 39529886626921600125 1 (by decide +kernel)⟩

private def data214_21_s6 : {v : ℕ // Piece 48076088562799171875 39529886626921600125 219737465 17144628437742775875 v} :=
  ⟨1, certify 48076088562799171875 39529886626921600125 219737465 17144628437742775875 1 (by decide +kernel)⟩

private def data214_21 : Record := (48076088562799171875, 32567460432439830750, 13104639353, 17144628437742775875, 1)

private def data214_21_cert : {o : Record // Valid o} :=
  ⟨data214_21, finish data214_21 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_21_s0.property data214_21_s1.property) data214_21_s2.property) data214_21_s3.property) data214_21_s4.property) data214_21_s5.property) data214_21_s6.property) (by decide +kernel)⟩

private def data214_22_s0 : {v : ℕ // Piece 48076088562799171875 7110392233893322500 2147483648 17926027065918247500 v} :=
  ⟨0, certify 48076088562799171875 7110392233893322500 2147483648 17926027065918247500 0 (by decide +kernel)⟩

private def data214_22_s1 : {v : ℕ // Piece 48076088562799171875 17926027065918247500 2147483648 40047688914708313125 v} :=
  ⟨0, certify 48076088562799171875 17926027065918247500 2147483648 40047688914708313125 0 (by decide +kernel)⟩

private def data214_22_s2 : {v : ℕ // Piece 48076088562799171875 40047688914708313125 2147483648 33416139513377722500 v} :=
  ⟨1, certify 48076088562799171875 40047688914708313125 2147483648 33416139513377722500 1 (by decide +kernel)⟩

private def data214_22_s3 : {v : ℕ // Piece 48076088562799171875 33416139513377722500 2147483648 39277177509962975625 v} :=
  ⟨1, certify 48076088562799171875 33416139513377722500 2147483648 39277177509962975625 1 (by decide +kernel)⟩

private def data214_22_s4 : {v : ℕ // Piece 48076088562799171875 39277177509962975625 2147483648 35009340102816463125 v} :=
  ⟨1, certify 48076088562799171875 39277177509962975625 2147483648 35009340102816463125 1 (by decide +kernel)⟩

private def data214_22_s5 : {v : ℕ // Piece 48076088562799171875 35009340102816463125 2147483648 41283188000313997500 v} :=
  ⟨0, certify 48076088562799171875 35009340102816463125 2147483648 41283188000313997500 0 (by decide +kernel)⟩

private def data214_22_s6 : {v : ℕ // Piece 48076088562799171875 41283188000313997500 219737465 452673263870060625 v} :=
  ⟨0, certify 48076088562799171875 41283188000313997500 219737465 452673263870060625 0 (by decide +kernel)⟩

private def data214_22 : Record := (48076088562799171875, 7110392233893322500, 13104639353, 452673263870060625, 1)

private def data214_22_cert : {o : Record // Valid o} :=
  ⟨data214_22, finish data214_22 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_22_s0.property data214_22_s1.property) data214_22_s2.property) data214_22_s3.property) data214_22_s4.property) data214_22_s5.property) data214_22_s6.property) (by decide +kernel)⟩

private def data214_23_s0 : {v : ℕ // Piece 48076088562799171875 38460139423181004375 2147483648 24530346553760932500 v} :=
  ⟨0, certify 48076088562799171875 38460139423181004375 2147483648 24530346553760932500 0 (by decide +kernel)⟩

private def data214_23_s1 : {v : ℕ // Piece 48076088562799171875 24530346553760932500 2147483648 19282016624848188750 v} :=
  ⟨1, certify 48076088562799171875 24530346553760932500 2147483648 19282016624848188750 1 (by decide +kernel)⟩

private def data214_23_s2 : {v : ℕ // Piece 48076088562799171875 19282016624848188750 2147483648 4847113294095476250 v} :=
  ⟨1, certify 48076088562799171875 19282016624848188750 2147483648 4847113294095476250 1 (by decide +kernel)⟩

private def data214_23_s3 : {v : ℕ // Piece 48076088562799171875 4847113294095476250 2147483648 13664047321929138750 v} :=
  ⟨1, certify 48076088562799171875 4847113294095476250 2147483648 13664047321929138750 1 (by decide +kernel)⟩

private def data214_23_s4 : {v : ℕ // Piece 48076088562799171875 13664047321929138750 2147483648 27792786773106691875 v} :=
  ⟨1, certify 48076088562799171875 13664047321929138750 2147483648 27792786773106691875 1 (by decide +kernel)⟩

private def data214_23_s5 : {v : ℕ // Piece 48076088562799171875 27792786773106691875 2147483648 27661233341692479375 v} :=
  ⟨0, certify 48076088562799171875 27792786773106691875 2147483648 27661233341692479375 0 (by decide +kernel)⟩

private def data214_23_s6 : {v : ℕ // Piece 48076088562799171875 27661233341692479375 219737465 9868706842348777500 v} :=
  ⟨0, certify 48076088562799171875 27661233341692479375 219737465 9868706842348777500 0 (by decide +kernel)⟩

private def data214_23 : Record := (48076088562799171875, 38460139423181004375, 13104639353, 9868706842348777500, 0)

private def data214_23_cert : {o : Record // Valid o} :=
  ⟨data214_23, finish data214_23 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_23_s0.property data214_23_s1.property) data214_23_s2.property) data214_23_s3.property) data214_23_s4.property) data214_23_s5.property) data214_23_s6.property) (by decide +kernel)⟩

private def data214_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data214_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data214_24_s2 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data214_24_s3 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data214_24_s4 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data214_24_s5 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data214_24_s6 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 219737465 36981606586768593750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 219737465 36981606586768593750 1 (by decide +kernel)⟩

private def data214_24 : Record := (48076088562799171875, 22188963952061156250, 13104639353, 36981606586768593750, 1)

private def data214_24_cert : {o : Record // Valid o} :=
  ⟨data214_24, finish data214_24 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data214_24_s0.property data214_24_s1.property) data214_24_s2.property) data214_24_s3.property) data214_24_s4.property) data214_24_s5.property) data214_24_s6.property) (by decide +kernel)⟩


private def runs214 : List Record := [data214_0, data214_1, data214_2, data214_3, data214_4, data214_5, data214_6, data214_7, data214_8, data214_9, data214_10, data214_11, data214_12, data214_13, data214_14, data214_15, data214_16, data214_17, data214_18, data214_19, data214_20, data214_21, data214_22, data214_23, data214_24]

private lemma cert214 : ∀ o ∈ runs214, Valid o :=
  valid_cons (o := data214_0) data214_0_cert.property (
    valid_cons (o := data214_1) data214_1_cert.property (
    valid_cons (o := data214_2) data214_2_cert.property (
    valid_cons (o := data214_3) data214_3_cert.property (
    valid_cons (o := data214_4) data214_4_cert.property (
    valid_cons (o := data214_5) data214_5_cert.property (
    valid_cons (o := data214_6) data214_6_cert.property (
    valid_cons (o := data214_7) data214_7_cert.property (
    valid_cons (o := data214_8) data214_8_cert.property (
    valid_cons (o := data214_9) data214_9_cert.property (
    valid_cons (o := data214_10) data214_10_cert.property (
    valid_cons (o := data214_11) data214_11_cert.property (
    valid_cons (o := data214_12) data214_12_cert.property (
    valid_cons (o := data214_13) data214_13_cert.property (
    valid_cons (o := data214_14) data214_14_cert.property (
    valid_cons (o := data214_15) data214_15_cert.property (
    valid_cons (o := data214_16) data214_16_cert.property (
    valid_cons (o := data214_17) data214_17_cert.property (
    valid_cons (o := data214_18) data214_18_cert.property (
    valid_cons (o := data214_19) data214_19_cert.property (
    valid_cons (o := data214_20) data214_20_cert.property (
    valid_cons (o := data214_21) data214_21_cert.property (
    valid_cons (o := data214_22) data214_22_cert.property (
    valid_cons (o := data214_23) data214_23_cert.property (
    valid_cons (o := data214_24) data214_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row214 : Covered 214 :=
  col26 214 (by decide) runs214 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert214 (by decide +kernel)

private def data237_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data237_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data237_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data237_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data237_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 2147483648 560503442965931026 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 2147483648 560503442965931026 0 (by decide +kernel)⟩

private def data237_0_s5 : {v : ℕ // Piece 3698160658676859375 560503442965931026 2147483648 3521299293342533431 v} :=
  ⟨0, certify 3698160658676859375 560503442965931026 2147483648 3521299293342533431 0 (by decide +kernel)⟩

private def data237_0_s6 : {v : ℕ // Piece 3698160658676859375 3521299293342533431 1628165465 381955243375017617 v} :=
  ⟨0, certify 3698160658676859375 3521299293342533431 1628165465 381955243375017617 0 (by decide +kernel)⟩

private def data237_0 : Record := (3698160658676859375, 1, 14513067353, 381955243375017617, 0)

private def data237_0_cert : {o : Record // Valid o} :=
  ⟨data237_0, finish data237_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_0_s0.property data237_0_s1.property) data237_0_s2.property) data237_0_s3.property) data237_0_s4.property) data237_0_s5.property) data237_0_s6.property) (by decide +kernel)⟩

private def data237_1_s0 : {v : ℕ // Piece 3698160658676859375 1542221198031313532 2147483648 2545263568665348992 v} :=
  ⟨0, certify 3698160658676859375 1542221198031313532 2147483648 2545263568665348992 0 (by decide +kernel)⟩

private def data237_1_s1 : {v : ℕ // Piece 3698160658676859375 2545263568665348992 2147483648 2399374192444583252 v} :=
  ⟨0, certify 3698160658676859375 2545263568665348992 2147483648 2399374192444583252 0 (by decide +kernel)⟩

private def data237_1_s2 : {v : ℕ // Piece 3698160658676859375 2399374192444583252 2147483648 370344302225920937 v} :=
  ⟨1, certify 3698160658676859375 2399374192444583252 2147483648 370344302225920937 1 (by decide +kernel)⟩

private def data237_1_s3 : {v : ℕ // Piece 3698160658676859375 370344302225920937 2147483648 1463147823032561672 v} :=
  ⟨1, certify 3698160658676859375 370344302225920937 2147483648 1463147823032561672 1 (by decide +kernel)⟩

private def data237_1_s4 : {v : ℕ // Piece 3698160658676859375 1463147823032561672 2147483648 262610594846021957 v} :=
  ⟨1, certify 3698160658676859375 1463147823032561672 2147483648 262610594846021957 1 (by decide +kernel)⟩

private def data237_1_s5 : {v : ℕ // Piece 3698160658676859375 262610594846021957 2147483648 501808655082828917 v} :=
  ⟨1, certify 3698160658676859375 262610594846021957 2147483648 501808655082828917 1 (by decide +kernel)⟩

private def data237_1_s6 : {v : ℕ // Piece 3698160658676859375 501808655082828917 1628165465 3694316707703774494 v} :=
  ⟨1, certify 3698160658676859375 501808655082828917 1628165465 3694316707703774494 1 (by decide +kernel)⟩

private def data237_1 : Record := (3698160658676859375, 1542221198031313532, 14513067353, 3694316707703774494, 1)

private def data237_1_cert : {o : Record // Valid o} :=
  ⟨data237_1, finish data237_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_1_s0.property data237_1_s1.property) data237_1_s2.property) data237_1_s3.property) data237_1_s4.property) data237_1_s5.property) data237_1_s6.property) (by decide +kernel)⟩

private def data237_2_s0 : {v : ℕ // Piece 3698160658676859375 463102733511026549 2147483648 2745465546717882644 v} :=
  ⟨1, certify 3698160658676859375 463102733511026549 2147483648 2745465546717882644 1 (by decide +kernel)⟩

private def data237_2_s1 : {v : ℕ // Piece 3698160658676859375 2745465546717882644 2147483648 1018209866094241589 v} :=
  ⟨1, certify 3698160658676859375 2745465546717882644 2147483648 1018209866094241589 1 (by decide +kernel)⟩

private def data237_2_s2 : {v : ℕ // Piece 3698160658676859375 1018209866094241589 2147483648 2578346643194538884 v} :=
  ⟨0, certify 3698160658676859375 1018209866094241589 2147483648 2578346643194538884 0 (by decide +kernel)⟩

private def data237_2_s3 : {v : ℕ // Piece 3698160658676859375 2578346643194538884 2147483648 1571059555961587529 v} :=
  ⟨0, certify 3698160658676859375 2578346643194538884 2147483648 1571059555961587529 0 (by decide +kernel)⟩

private def data237_2_s4 : {v : ℕ // Piece 3698160658676859375 1571059555961587529 2147483648 1401606766158559274 v} :=
  ⟨0, certify 3698160658676859375 1571059555961587529 2147483648 1401606766158559274 0 (by decide +kernel)⟩

private def data237_2_s5 : {v : ℕ // Piece 3698160658676859375 1401606766158559274 2147483648 103544676182387744 v} :=
  ⟨0, certify 3698160658676859375 1401606766158559274 2147483648 103544676182387744 0 (by decide +kernel)⟩

private def data237_2_s6 : {v : ℕ // Piece 3698160658676859375 103544676182387744 1628165465 3294055740361901233 v} :=
  ⟨1, certify 3698160658676859375 103544676182387744 1628165465 3294055740361901233 1 (by decide +kernel)⟩

private def data237_2 : Record := (3698160658676859375, 463102733511026549, 14513067353, 3294055740361901233, 1)

private def data237_2_cert : {o : Record // Valid o} :=
  ⟨data237_2, finish data237_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_2_s0.property data237_2_s1.property) data237_2_s2.property) data237_2_s3.property) data237_2_s4.property) data237_2_s5.property) data237_2_s6.property) (by decide +kernel)⟩

private def data237_3_s0 : {v : ℕ // Piece 3698160658676859375 681336784958474518 2147483648 2429619292975161808 v} :=
  ⟨0, certify 3698160658676859375 681336784958474518 2147483648 2429619292975161808 0 (by decide +kernel)⟩

private def data237_3_s1 : {v : ℕ // Piece 3698160658676859375 2429619292975161808 2147483648 3040932208044410923 v} :=
  ⟨1, certify 3698160658676859375 2429619292975161808 2147483648 3040932208044410923 1 (by decide +kernel)⟩

private def data237_3_s2 : {v : ℕ // Piece 3698160658676859375 3040932208044410923 2147483648 2508456430555167238 v} :=
  ⟨0, certify 3698160658676859375 3040932208044410923 2147483648 2508456430555167238 0 (by decide +kernel)⟩

private def data237_3_s3 : {v : ℕ // Piece 3698160658676859375 2508456430555167238 2147483648 3422405932784503003 v} :=
  ⟨0, certify 3698160658676859375 2508456430555167238 2147483648 3422405932784503003 0 (by decide +kernel)⟩

private def data237_3_s4 : {v : ℕ // Piece 3698160658676859375 3422405932784503003 2147483648 1396527837873689218 v} :=
  ⟨0, certify 3698160658676859375 3422405932784503003 2147483648 1396527837873689218 0 (by decide +kernel)⟩

private def data237_3_s5 : {v : ℕ // Piece 3698160658676859375 1396527837873689218 2147483648 1532368569094111258 v} :=
  ⟨0, certify 3698160658676859375 1396527837873689218 2147483648 1532368569094111258 0 (by decide +kernel)⟩

private def data237_3_s6 : {v : ℕ // Piece 3698160658676859375 1532368569094111258 1628165465 137621021131396106 v} :=
  ⟨0, certify 3698160658676859375 1532368569094111258 1628165465 137621021131396106 0 (by decide +kernel)⟩

private def data237_3 : Record := (3698160658676859375, 681336784958474518, 14513067353, 137621021131396106, 1)

private def data237_3_cert : {o : Record // Valid o} :=
  ⟨data237_3, finish data237_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_3_s0.property data237_3_s1.property) data237_3_s2.property) data237_3_s3.property) data237_3_s4.property) data237_3_s5.property) data237_3_s6.property) (by decide +kernel)⟩

private def data237_4_s0 : {v : ℕ // Piece 3698160658676859375 2200188128101696596 2147483648 792494276606545476 v} :=
  ⟨0, certify 3698160658676859375 2200188128101696596 2147483648 792494276606545476 0 (by decide +kernel)⟩

private def data237_4_s1 : {v : ℕ // Piece 3698160658676859375 792494276606545476 2147483648 1620565699768984506 v} :=
  ⟨1, certify 3698160658676859375 792494276606545476 2147483648 1620565699768984506 1 (by decide +kernel)⟩

private def data237_4_s2 : {v : ℕ // Piece 3698160658676859375 1620565699768984506 2147483648 3694228354745774436 v} :=
  ⟨0, certify 3698160658676859375 1620565699768984506 2147483648 3694228354745774436 0 (by decide +kernel)⟩

private def data237_4_s3 : {v : ℕ // Piece 3698160658676859375 3694228354745774436 2147483648 876087295601514141 v} :=
  ⟨1, certify 3698160658676859375 3694228354745774436 2147483648 876087295601514141 1 (by decide +kernel)⟩

private def data237_4_s4 : {v : ℕ // Piece 3698160658676859375 876087295601514141 2147483648 3177034218510690621 v} :=
  ⟨1, certify 3698160658676859375 876087295601514141 2147483648 3177034218510690621 1 (by decide +kernel)⟩

private def data237_4_s5 : {v : ℕ // Piece 3698160658676859375 3177034218510690621 2147483648 1108835216803463376 v} :=
  ⟨1, certify 3698160658676859375 3177034218510690621 2147483648 1108835216803463376 1 (by decide +kernel)⟩

private def data237_4_s6 : {v : ℕ // Piece 3698160658676859375 1108835216803463376 1628165465 3450980519505494232 v} :=
  ⟨0, certify 3698160658676859375 1108835216803463376 1628165465 3450980519505494232 0 (by decide +kernel)⟩

private def data237_4 : Record := (3698160658676859375, 2200188128101696596, 14513067353, 3450980519505494232, 0)

private def data237_4_cert : {o : Record // Valid o} :=
  ⟨data237_4, finish data237_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_4_s0.property data237_4_s1.property) data237_4_s2.property) data237_4_s3.property) data237_4_s4.property) data237_4_s5.property) data237_4_s6.property) (by decide +kernel)⟩

private def data237_5_s0 : {v : ℕ // Piece 3698160658676859375 2698517532403117122 2147483648 3445592534052065907 v} :=
  ⟨0, certify 3698160658676859375 2698517532403117122 2147483648 3445592534052065907 0 (by decide +kernel)⟩

private def data237_5_s1 : {v : ℕ // Piece 3698160658676859375 3445592534052065907 2147483648 1614838949803016367 v} :=
  ⟨1, certify 3698160658676859375 3445592534052065907 2147483648 1614838949803016367 1 (by decide +kernel)⟩

private def data237_5_s2 : {v : ℕ // Piece 3698160658676859375 1614838949803016367 2147483648 3279961453758896877 v} :=
  ⟨1, certify 3698160658676859375 1614838949803016367 2147483648 3279961453758896877 1 (by decide +kernel)⟩

private def data237_5_s3 : {v : ℕ // Piece 3698160658676859375 3279961453758896877 2147483648 808403622247705812 v} :=
  ⟨0, certify 3698160658676859375 3279961453758896877 2147483648 808403622247705812 0 (by decide +kernel)⟩

private def data237_5_s4 : {v : ℕ // Piece 3698160658676859375 808403622247705812 2147483648 3047447429115377172 v} :=
  ⟨0, certify 3698160658676859375 808403622247705812 2147483648 3047447429115377172 0 (by decide +kernel)⟩

private def data237_5_s5 : {v : ℕ // Piece 3698160658676859375 3047447429115377172 2147483648 2660783757498489957 v} :=
  ⟨1, certify 3698160658676859375 3047447429115377172 2147483648 2660783757498489957 1 (by decide +kernel)⟩

private def data237_5_s6 : {v : ℕ // Piece 3698160658676859375 2660783757498489957 1628165465 3244040935392478899 v} :=
  ⟨1, certify 3698160658676859375 2660783757498489957 1628165465 3244040935392478899 1 (by decide +kernel)⟩

private def data237_5 : Record := (3698160658676859375, 2698517532403117122, 14513067353, 3244040935392478899, 0)

private def data237_5_cert : {o : Record // Valid o} :=
  ⟨data237_5, finish data237_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_5_s0.property data237_5_s1.property) data237_5_s2.property) data237_5_s3.property) data237_5_s4.property) data237_5_s5.property) data237_5_s6.property) (by decide +kernel)⟩

private def data237_6_s0 : {v : ℕ // Piece 3698160658676859375 1313289319136379679 2147483648 801379504948531549 v} :=
  ⟨0, certify 3698160658676859375 1313289319136379679 2147483648 801379504948531549 0 (by decide +kernel)⟩

private def data237_6_s1 : {v : ℕ // Piece 3698160658676859375 801379504948531549 2147483648 1838871234370459519 v} :=
  ⟨0, certify 3698160658676859375 801379504948531549 2147483648 1838871234370459519 0 (by decide +kernel)⟩

private def data237_6_s2 : {v : ℕ // Piece 3698160658676859375 1838871234370459519 2147483648 2339120795555937214 v} :=
  ⟨0, certify 3698160658676859375 1838871234370459519 2147483648 2339120795555937214 0 (by decide +kernel)⟩

private def data237_6_s3 : {v : ℕ // Piece 3698160658676859375 2339120795555937214 2147483648 554103553991900134 v} :=
  ⟨0, certify 3698160658676859375 2339120795555937214 2147483648 554103553991900134 0 (by decide +kernel)⟩

private def data237_6_s4 : {v : ℕ // Piece 3698160658676859375 554103553991900134 2147483648 3214724073921989404 v} :=
  ⟨0, certify 3698160658676859375 554103553991900134 2147483648 3214724073921989404 0 (by decide +kernel)⟩

private def data237_6_s5 : {v : ℕ // Piece 3698160658676859375 3214724073921989404 2147483648 1765202524598954899 v} :=
  ⟨0, certify 3698160658676859375 3214724073921989404 2147483648 1765202524598954899 0 (by decide +kernel)⟩

private def data237_6_s6 : {v : ℕ // Piece 3698160658676859375 1765202524598954899 1628165465 644737641629508068 v} :=
  ⟨0, certify 3698160658676859375 1765202524598954899 1628165465 644737641629508068 0 (by decide +kernel)⟩

private def data237_6 : Record := (3698160658676859375, 1313289319136379679, 14513067353, 644737641629508068, 0)

private def data237_6_cert : {o : Record // Valid o} :=
  ⟨data237_6, finish data237_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_6_s0.property data237_6_s1.property) data237_6_s2.property) data237_6_s3.property) data237_6_s4.property) data237_6_s5.property) data237_6_s6.property) (by decide +kernel)⟩

private def data237_7_s0 : {v : ℕ // Piece 3698160658676859375 1287982921520033678 2147483648 1520293759869127643 v} :=
  ⟨0, certify 3698160658676859375 1287982921520033678 2147483648 1520293759869127643 0 (by decide +kernel)⟩

private def data237_7_s1 : {v : ℕ // Piece 3698160658676859375 1520293759869127643 2147483648 2062689999393408683 v} :=
  ⟨1, certify 3698160658676859375 1520293759869127643 2147483648 2062689999393408683 1 (by decide +kernel)⟩

private def data237_7_s2 : {v : ℕ // Piece 3698160658676859375 2062689999393408683 2147483648 218451262804485923 v} :=
  ⟨0, certify 3698160658676859375 2062689999393408683 2147483648 218451262804485923 0 (by decide +kernel)⟩

private def data237_7_s3 : {v : ℕ // Piece 3698160658676859375 218451262804485923 2147483648 64385839615117238 v} :=
  ⟨1, certify 3698160658676859375 218451262804485923 2147483648 64385839615117238 1 (by decide +kernel)⟩

private def data237_7_s4 : {v : ℕ // Piece 3698160658676859375 64385839615117238 2147483648 1325619638154437378 v} :=
  ⟨0, certify 3698160658676859375 64385839615117238 2147483648 1325619638154437378 0 (by decide +kernel)⟩

private def data237_7_s5 : {v : ℕ // Piece 3698160658676859375 1325619638154437378 2147483648 3677948820949295468 v} :=
  ⟨1, certify 3698160658676859375 1325619638154437378 2147483648 3677948820949295468 1 (by decide +kernel)⟩

private def data237_7_s6 : {v : ℕ // Piece 3698160658676859375 3677948820949295468 1628165465 1050476020674492826 v} :=
  ⟨1, certify 3698160658676859375 3677948820949295468 1628165465 1050476020674492826 1 (by decide +kernel)⟩

private def data237_7 : Record := (3698160658676859375, 1287982921520033678, 14513067353, 1050476020674492826, 0)

private def data237_7_cert : {o : Record // Valid o} :=
  ⟨data237_7, finish data237_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_7_s0.property data237_7_s1.property) data237_7_s2.property) data237_7_s3.property) data237_7_s4.property) data237_7_s5.property) data237_7_s6.property) (by decide +kernel)⟩

private def data237_8_s0 : {v : ℕ // Piece 3698160658676859375 1138082019596351231 2147483648 3478732506093071036 v} :=
  ⟨0, certify 3698160658676859375 1138082019596351231 2147483648 3478732506093071036 0 (by decide +kernel)⟩

private def data237_8_s1 : {v : ℕ // Piece 3698160658676859375 3478732506093071036 2147483648 3540292603458824366 v} :=
  ⟨1, certify 3698160658676859375 3478732506093071036 2147483648 3540292603458824366 1 (by decide +kernel)⟩

private def data237_8_s2 : {v : ℕ // Piece 3698160658676859375 3540292603458824366 2147483648 346516746876141971 v} :=
  ⟨1, certify 3698160658676859375 3540292603458824366 2147483648 346516746876141971 1 (by decide +kernel)⟩

private def data237_8_s3 : {v : ℕ // Piece 3698160658676859375 346516746876141971 2147483648 381718148506930226 v} :=
  ⟨1, certify 3698160658676859375 346516746876141971 2147483648 381718148506930226 1 (by decide +kernel)⟩

private def data237_8_s4 : {v : ℕ // Piece 3698160658676859375 381718148506930226 2147483648 358737125209896131 v} :=
  ⟨1, certify 3698160658676859375 381718148506930226 2147483648 358737125209896131 1 (by decide +kernel)⟩

private def data237_8_s5 : {v : ℕ // Piece 3698160658676859375 358737125209896131 2147483648 969400211675191061 v} :=
  ⟨1, certify 3698160658676859375 358737125209896131 2147483648 969400211675191061 1 (by decide +kernel)⟩

private def data237_8_s6 : {v : ℕ // Piece 3698160658676859375 969400211675191061 1628165465 3608108454860449027 v} :=
  ⟨1, certify 3698160658676859375 969400211675191061 1628165465 3608108454860449027 1 (by decide +kernel)⟩

private def data237_8 : Record := (3698160658676859375, 1138082019596351231, 14513067353, 3608108454860449027, 0)

private def data237_8_cert : {o : Record // Valid o} :=
  ⟨data237_8, finish data237_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_8_s0.property data237_8_s1.property) data237_8_s2.property) data237_8_s3.property) data237_8_s4.property) data237_8_s5.property) data237_8_s6.property) (by decide +kernel)⟩

private def data237_9_s0 : {v : ℕ // Piece 3698160658676859375 1219279912012318942 2147483648 1194396395481976702 v} :=
  ⟨0, certify 3698160658676859375 1219279912012318942 2147483648 1194396395481976702 0 (by decide +kernel)⟩

private def data237_9_s1 : {v : ℕ // Piece 3698160658676859375 1194396395481976702 2147483648 1644683740810911637 v} :=
  ⟨0, certify 3698160658676859375 1194396395481976702 2147483648 1644683740810911637 0 (by decide +kernel)⟩

private def data237_9_s2 : {v : ℕ // Piece 3698160658676859375 1644683740810911637 2147483648 178082442681832747 v} :=
  ⟨1, certify 3698160658676859375 1644683740810911637 2147483648 178082442681832747 1 (by decide +kernel)⟩

private def data237_9_s3 : {v : ℕ // Piece 3698160658676859375 178082442681832747 2147483648 3531151365355562782 v} :=
  ⟨0, certify 3698160658676859375 178082442681832747 2147483648 3531151365355562782 0 (by decide +kernel)⟩

private def data237_9_s4 : {v : ℕ // Piece 3698160658676859375 3531151365355562782 2147483648 2520201096240403867 v} :=
  ⟨0, certify 3698160658676859375 3531151365355562782 2147483648 2520201096240403867 0 (by decide +kernel)⟩

private def data237_9_s5 : {v : ℕ // Piece 3698160658676859375 2520201096240403867 2147483648 3536671994841190627 v} :=
  ⟨1, certify 3698160658676859375 2520201096240403867 2147483648 3536671994841190627 1 (by decide +kernel)⟩

private def data237_9_s6 : {v : ℕ // Piece 3698160658676859375 3536671994841190627 1628165465 685842618867254339 v} :=
  ⟨1, certify 3698160658676859375 3536671994841190627 1628165465 685842618867254339 1 (by decide +kernel)⟩

private def data237_9 : Record := (3698160658676859375, 1219279912012318942, 14513067353, 685842618867254339, 1)

private def data237_9_cert : {o : Record // Valid o} :=
  ⟨data237_9, finish data237_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_9_s0.property data237_9_s1.property) data237_9_s2.property) data237_9_s3.property) data237_9_s4.property) data237_9_s5.property) data237_9_s6.property) (by decide +kernel)⟩

private def data237_10_s0 : {v : ℕ // Piece 3698160658676859375 2107518580778707419 2147483648 1862187524335647114 v} :=
  ⟨1, certify 3698160658676859375 2107518580778707419 2147483648 1862187524335647114 1 (by decide +kernel)⟩

private def data237_10_s1 : {v : ℕ // Piece 3698160658676859375 1862187524335647114 2147483648 3160880788100338284 v} :=
  ⟨0, certify 3698160658676859375 1862187524335647114 2147483648 3160880788100338284 0 (by decide +kernel)⟩

private def data237_10_s2 : {v : ℕ // Piece 3698160658676859375 3160880788100338284 2147483648 781093854255878304 v} :=
  ⟨1, certify 3698160658676859375 3160880788100338284 2147483648 781093854255878304 1 (by decide +kernel)⟩

private def data237_10_s3 : {v : ℕ // Piece 3698160658676859375 781093854255878304 2147483648 3521288098937848299 v} :=
  ⟨1, certify 3698160658676859375 781093854255878304 2147483648 3521288098937848299 1 (by decide +kernel)⟩

private def data237_10_s4 : {v : ℕ // Piece 3698160658676859375 3521288098937848299 2147483648 1965920850200856894 v} :=
  ⟨0, certify 3698160658676859375 3521288098937848299 2147483648 1965920850200856894 0 (by decide +kernel)⟩

private def data237_10_s5 : {v : ℕ // Piece 3698160658676859375 1965920850200856894 2147483648 3666427028616083964 v} :=
  ⟨1, certify 3698160658676859375 1965920850200856894 2147483648 3666427028616083964 1 (by decide +kernel)⟩

private def data237_10_s6 : {v : ℕ // Piece 3698160658676859375 3666427028616083964 1628165465 2538011149605538023 v} :=
  ⟨1, certify 3698160658676859375 3666427028616083964 1628165465 2538011149605538023 1 (by decide +kernel)⟩

private def data237_10 : Record := (3698160658676859375, 2107518580778707419, 14513067353, 2538011149605538023, 1)

private def data237_10_cert : {o : Record // Valid o} :=
  ⟨data237_10, finish data237_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_10_s0.property data237_10_s1.property) data237_10_s2.property) data237_10_s3.property) data237_10_s4.property) data237_10_s5.property) data237_10_s6.property) (by decide +kernel)⟩

private def data237_11_s0 : {v : ℕ // Piece 3698160658676859375 7895833473426483 2147483648 580920518512822098 v} :=
  ⟨1, certify 3698160658676859375 7895833473426483 2147483648 580920518512822098 1 (by decide +kernel)⟩

private def data237_11_s1 : {v : ℕ // Piece 3698160658676859375 580920518512822098 2147483648 1921139043837541788 v} :=
  ⟨0, certify 3698160658676859375 580920518512822098 2147483648 1921139043837541788 0 (by decide +kernel)⟩

private def data237_11_s2 : {v : ℕ // Piece 3698160658676859375 1921139043837541788 2147483648 1696280260826585928 v} :=
  ⟨0, certify 3698160658676859375 1921139043837541788 2147483648 1696280260826585928 0 (by decide +kernel)⟩

private def data237_11_s3 : {v : ℕ // Piece 3698160658676859375 1696280260826585928 2147483648 3153374551972825518 v} :=
  ⟨1, certify 3698160658676859375 1696280260826585928 2147483648 3153374551972825518 1 (by decide +kernel)⟩

private def data237_11_s4 : {v : ℕ // Piece 3698160658676859375 3153374551972825518 2147483648 1015114334285417808 v} :=
  ⟨0, certify 3698160658676859375 3153374551972825518 2147483648 1015114334285417808 0 (by decide +kernel)⟩

private def data237_11_s5 : {v : ℕ // Piece 3698160658676859375 1015114334285417808 2147483648 3112058705750128173 v} :=
  ⟨1, certify 3698160658676859375 1015114334285417808 2147483648 3112058705750128173 1 (by decide +kernel)⟩

private def data237_11_s6 : {v : ℕ // Piece 3698160658676859375 3112058705750128173 1628165465 3668999466875757261 v} :=
  ⟨1, certify 3698160658676859375 3112058705750128173 1628165465 3668999466875757261 1 (by decide +kernel)⟩

private def data237_11 : Record := (3698160658676859375, 7895833473426483, 14513067353, 3668999466875757261, 0)

private def data237_11_cert : {o : Record // Valid o} :=
  ⟨data237_11, finish data237_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_11_s0.property data237_11_s1.property) data237_11_s2.property) data237_11_s3.property) data237_11_s4.property) data237_11_s5.property) data237_11_s6.property) (by decide +kernel)⟩

private def data237_12_s0 : {v : ℕ // Piece 3698160658676859375 1577569591807213471 2147483648 2028600074964131101 v} :=
  ⟨1, certify 3698160658676859375 1577569591807213471 2147483648 2028600074964131101 1 (by decide +kernel)⟩

private def data237_12_s1 : {v : ℕ // Piece 3698160658676859375 2028600074964131101 2147483648 1158941381014435756 v} :=
  ⟨1, certify 3698160658676859375 2028600074964131101 2147483648 1158941381014435756 1 (by decide +kernel)⟩

private def data237_12_s2 : {v : ℕ // Piece 3698160658676859375 1158941381014435756 2147483648 192607874588075686 v} :=
  ⟨1, certify 3698160658676859375 1158941381014435756 2147483648 192607874588075686 1 (by decide +kernel)⟩

private def data237_12_s3 : {v : ℕ // Piece 3698160658676859375 192607874588075686 2147483648 2577858589784743516 v} :=
  ⟨0, certify 3698160658676859375 192607874588075686 2147483648 2577858589784743516 0 (by decide +kernel)⟩

private def data237_12_s4 : {v : ℕ // Piece 3698160658676859375 2577858589784743516 2147483648 1392041638625316871 v} :=
  ⟨0, certify 3698160658676859375 2577858589784743516 2147483648 1392041638625316871 0 (by decide +kernel)⟩

private def data237_12_s5 : {v : ℕ // Piece 3698160658676859375 1392041638625316871 2147483648 1330019124553767751 v} :=
  ⟨1, certify 3698160658676859375 1392041638625316871 2147483648 1330019124553767751 1 (by decide +kernel)⟩

private def data237_12_s6 : {v : ℕ // Piece 3698160658676859375 1330019124553767751 1628165465 891457839926968607 v} :=
  ⟨1, certify 3698160658676859375 1330019124553767751 1628165465 891457839926968607 1 (by decide +kernel)⟩

private def data237_12 : Record := (3698160658676859375, 1577569591807213471, 14513067353, 891457839926968607, 1)

private def data237_12_cert : {o : Record // Valid o} :=
  ⟨data237_12, finish data237_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_12_s0.property data237_12_s1.property) data237_12_s2.property) data237_12_s3.property) data237_12_s4.property) data237_12_s5.property) data237_12_s6.property) (by decide +kernel)⟩

private def data237_13_s0 : {v : ℕ // Piece 3698160658676859375 1864721442364157372 2147483648 167938712960579282 v} :=
  ⟨1, certify 3698160658676859375 1864721442364157372 2147483648 167938712960579282 1 (by decide +kernel)⟩

private def data237_13_s1 : {v : ℕ // Piece 3698160658676859375 167938712960579282 2147483648 125476030672587242 v} :=
  ⟨0, certify 3698160658676859375 167938712960579282 2147483648 125476030672587242 0 (by decide +kernel)⟩

private def data237_13_s2 : {v : ℕ // Piece 3698160658676859375 125476030672587242 2147483648 3522627747421812752 v} :=
  ⟨0, certify 3698160658676859375 125476030672587242 2147483648 3522627747421812752 0 (by decide +kernel)⟩

private def data237_13_s3 : {v : ℕ // Piece 3698160658676859375 3522627747421812752 2147483648 3260115113553707312 v} :=
  ⟨1, certify 3698160658676859375 3522627747421812752 2147483648 3260115113553707312 1 (by decide +kernel)⟩

private def data237_13_s4 : {v : ℕ // Piece 3698160658676859375 3260115113553707312 2147483648 3253383610890642422 v} :=
  ⟨0, certify 3698160658676859375 3260115113553707312 2147483648 3253383610890642422 0 (by decide +kernel)⟩

private def data237_13_s5 : {v : ℕ // Piece 3698160658676859375 3253383610890642422 2147483648 1240816068418775207 v} :=
  ⟨1, certify 3698160658676859375 3253383610890642422 2147483648 1240816068418775207 1 (by decide +kernel)⟩

private def data237_13_s6 : {v : ℕ // Piece 3698160658676859375 1240816068418775207 1628165465 1715939431252969399 v} :=
  ⟨1, certify 3698160658676859375 1240816068418775207 1628165465 1715939431252969399 1 (by decide +kernel)⟩

private def data237_13 : Record := (3698160658676859375, 1864721442364157372, 14513067353, 1715939431252969399, 0)

private def data237_13_cert : {o : Record // Valid o} :=
  ⟨data237_13, finish data237_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_13_s0.property data237_13_s1.property) data237_13_s2.property) data237_13_s3.property) data237_13_s4.property) data237_13_s5.property) data237_13_s6.property) (by decide +kernel)⟩

private def data237_14_s0 : {v : ℕ // Piece 3698160658676859375 985073515116179 2147483648 187848631922066174 v} :=
  ⟨0, certify 3698160658676859375 985073515116179 2147483648 187848631922066174 0 (by decide +kernel)⟩

private def data237_14_s1 : {v : ℕ // Piece 3698160658676859375 187848631922066174 2147483648 628990439273751644 v} :=
  ⟨1, certify 3698160658676859375 187848631922066174 2147483648 628990439273751644 1 (by decide +kernel)⟩

private def data237_14_s2 : {v : ℕ // Piece 3698160658676859375 628990439273751644 2147483648 369937543203055589 v} :=
  ⟨1, certify 3698160658676859375 628990439273751644 2147483648 369937543203055589 1 (by decide +kernel)⟩

private def data237_14_s3 : {v : ℕ // Piece 3698160658676859375 369937543203055589 2147483648 1490490280764241634 v} :=
  ⟨0, certify 3698160658676859375 369937543203055589 2147483648 1490490280764241634 0 (by decide +kernel)⟩

private def data237_14_s4 : {v : ℕ // Piece 3698160658676859375 1490490280764241634 2147483648 441729454788232154 v} :=
  ⟨0, certify 3698160658676859375 1490490280764241634 2147483648 441729454788232154 0 (by decide +kernel)⟩

private def data237_14_s5 : {v : ℕ // Piece 3698160658676859375 441729454788232154 2147483648 3227751636581120774 v} :=
  ⟨0, certify 3698160658676859375 441729454788232154 2147483648 3227751636581120774 0 (by decide +kernel)⟩

private def data237_14_s6 : {v : ℕ // Piece 3698160658676859375 3227751636581120774 1628165465 1925574075766287943 v} :=
  ⟨1, certify 3698160658676859375 3227751636581120774 1628165465 1925574075766287943 1 (by decide +kernel)⟩

private def data237_14 : Record := (3698160658676859375, 985073515116179, 14513067353, 1925574075766287943, 1)

private def data237_14_cert : {o : Record // Valid o} :=
  ⟨data237_14, finish data237_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_14_s0.property data237_14_s1.property) data237_14_s2.property) data237_14_s3.property) data237_14_s4.property) data237_14_s5.property) data237_14_s6.property) (by decide +kernel)⟩

private def data237_15_s0 : {v : ℕ // Piece 3698160658676859375 2584518241288212928 2147483648 1915854164546575018 v} :=
  ⟨0, certify 3698160658676859375 2584518241288212928 2147483648 1915854164546575018 0 (by decide +kernel)⟩

private def data237_15_s1 : {v : ℕ // Piece 3698160658676859375 1915854164546575018 2147483648 350161424294589808 v} :=
  ⟨1, certify 3698160658676859375 1915854164546575018 2147483648 350161424294589808 1 (by decide +kernel)⟩

private def data237_15_s2 : {v : ℕ // Piece 3698160658676859375 350161424294589808 2147483648 88707576248163298 v} :=
  ⟨0, certify 3698160658676859375 350161424294589808 2147483648 88707576248163298 0 (by decide +kernel)⟩

private def data237_15_s3 : {v : ℕ // Piece 3698160658676859375 88707576248163298 2147483648 1543044778349990863 v} :=
  ⟨0, certify 3698160658676859375 88707576248163298 2147483648 1543044778349990863 0 (by decide +kernel)⟩

private def data237_15_s4 : {v : ℕ // Piece 3698160658676859375 1543044778349990863 2147483648 93969667707347878 v} :=
  ⟨0, certify 3698160658676859375 1543044778349990863 2147483648 93969667707347878 0 (by decide +kernel)⟩

private def data237_15_s5 : {v : ℕ // Piece 3698160658676859375 93969667707347878 2147483648 3655192294493645968 v} :=
  ⟨1, certify 3698160658676859375 93969667707347878 2147483648 3655192294493645968 1 (by decide +kernel)⟩

private def data237_15_s6 : {v : ℕ // Piece 3698160658676859375 3655192294493645968 1628165465 3504566710343918201 v} :=
  ⟨1, certify 3698160658676859375 3655192294493645968 1628165465 3504566710343918201 1 (by decide +kernel)⟩

private def data237_15 : Record := (3698160658676859375, 2584518241288212928, 14513067353, 3504566710343918201, 1)

private def data237_15_cert : {o : Record // Valid o} :=
  ⟨data237_15, finish data237_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_15_s0.property data237_15_s1.property) data237_15_s2.property) data237_15_s3.property) data237_15_s4.property) data237_15_s5.property) data237_15_s6.property) (by decide +kernel)⟩

private def data237_16_s0 : {v : ℕ // Piece 3698160658676859375 3286663134423597351 2147483648 2770161346281280131 v} :=
  ⟨1, certify 3698160658676859375 3286663134423597351 2147483648 2770161346281280131 1 (by decide +kernel)⟩

private def data237_16_s1 : {v : ℕ // Piece 3698160658676859375 2770161346281280131 2147483648 2238384077356829436 v} :=
  ⟨0, certify 3698160658676859375 2770161346281280131 2147483648 2238384077356829436 0 (by decide +kernel)⟩

private def data237_16_s2 : {v : ℕ // Piece 3698160658676859375 2238384077356829436 2147483648 245114832939547266 v} :=
  ⟨0, certify 3698160658676859375 2238384077356829436 2147483648 245114832939547266 0 (by decide +kernel)⟩

private def data237_16_s3 : {v : ℕ // Piece 3698160658676859375 245114832939547266 2147483648 2148690886921451871 v} :=
  ⟨0, certify 3698160658676859375 245114832939547266 2147483648 2148690886921451871 0 (by decide +kernel)⟩

private def data237_16_s4 : {v : ℕ // Piece 3698160658676859375 2148690886921451871 2147483648 3058040897398624626 v} :=
  ⟨1, certify 3698160658676859375 2148690886921451871 2147483648 3058040897398624626 1 (by decide +kernel)⟩

private def data237_16_s5 : {v : ℕ // Piece 3698160658676859375 3058040897398624626 2147483648 2107078031205494406 v} :=
  ⟨0, certify 3698160658676859375 3058040897398624626 2147483648 2107078031205494406 0 (by decide +kernel)⟩

private def data237_16_s6 : {v : ℕ // Piece 3698160658676859375 2107078031205494406 1628165465 3608264358675657567 v} :=
  ⟨1, certify 3698160658676859375 2107078031205494406 1628165465 3608264358675657567 1 (by decide +kernel)⟩

private def data237_16 : Record := (3698160658676859375, 3286663134423597351, 14513067353, 3608264358675657567, 1)

private def data237_16_cert : {o : Record // Valid o} :=
  ⟨data237_16, finish data237_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_16_s0.property data237_16_s1.property) data237_16_s2.property) data237_16_s3.property) data237_16_s4.property) data237_16_s5.property) data237_16_s6.property) (by decide +kernel)⟩

private def data237_17_s0 : {v : ℕ // Piece 3698160658676859375 3222209232289133532 2147483648 1916023775989628367 v} :=
  ⟨0, certify 3698160658676859375 3222209232289133532 2147483648 1916023775989628367 0 (by decide +kernel)⟩

private def data237_17_s1 : {v : ℕ // Piece 3698160658676859375 1916023775989628367 2147483648 1914219480130353252 v} :=
  ⟨1, certify 3698160658676859375 1916023775989628367 2147483648 1914219480130353252 1 (by decide +kernel)⟩

private def data237_17_s2 : {v : ℕ // Piece 3698160658676859375 1914219480130353252 2147483648 1973349245159681562 v} :=
  ⟨1, certify 3698160658676859375 1914219480130353252 2147483648 1973349245159681562 1 (by decide +kernel)⟩

private def data237_17_s3 : {v : ℕ // Piece 3698160658676859375 1973349245159681562 2147483648 159693875100437922 v} :=
  ⟨0, certify 3698160658676859375 1973349245159681562 2147483648 159693875100437922 0 (by decide +kernel)⟩

private def data237_17_s4 : {v : ℕ // Piece 3698160658676859375 159693875100437922 2147483648 2552664565894248207 v} :=
  ⟨1, certify 3698160658676859375 159693875100437922 2147483648 2552664565894248207 1 (by decide +kernel)⟩

private def data237_17_s5 : {v : ℕ // Piece 3698160658676859375 2552664565894248207 2147483648 2950814722105733292 v} :=
  ⟨0, certify 3698160658676859375 2552664565894248207 2147483648 2950814722105733292 0 (by decide +kernel)⟩

private def data237_17_s6 : {v : ℕ // Piece 3698160658676859375 2950814722105733292 1628165465 2895472020258542619 v} :=
  ⟨0, certify 3698160658676859375 2950814722105733292 1628165465 2895472020258542619 0 (by decide +kernel)⟩

private def data237_17 : Record := (3698160658676859375, 3222209232289133532, 14513067353, 2895472020258542619, 1)

private def data237_17_cert : {o : Record // Valid o} :=
  ⟨data237_17, finish data237_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_17_s0.property data237_17_s1.property) data237_17_s2.property) data237_17_s3.property) data237_17_s4.property) data237_17_s5.property) data237_17_s6.property) (by decide +kernel)⟩

private def data237_18_s0 : {v : ℕ // Piece 3698160658676859375 3372096890356873299 2147483648 1899398634438381894 v} :=
  ⟨1, certify 3698160658676859375 3372096890356873299 2147483648 1899398634438381894 1 (by decide +kernel)⟩

private def data237_18_s1 : {v : ℕ // Piece 3698160658676859375 1899398634438381894 2147483648 849502404547687089 v} :=
  ⟨0, certify 3698160658676859375 1899398634438381894 2147483648 849502404547687089 0 (by decide +kernel)⟩

private def data237_18_s2 : {v : ℕ // Piece 3698160658676859375 849502404547687089 2147483648 1559535111586693134 v} :=
  ⟨1, certify 3698160658676859375 849502404547687089 2147483648 1559535111586693134 1 (by decide +kernel)⟩

private def data237_18_s3 : {v : ℕ // Piece 3698160658676859375 1559535111586693134 2147483648 2251894995685353654 v} :=
  ⟨0, certify 3698160658676859375 1559535111586693134 2147483648 2251894995685353654 0 (by decide +kernel)⟩

private def data237_18_s4 : {v : ℕ // Piece 3698160658676859375 2251894995685353654 2147483648 3264761612081715399 v} :=
  ⟨0, certify 3698160658676859375 2251894995685353654 2147483648 3264761612081715399 0 (by decide +kernel)⟩

private def data237_18_s5 : {v : ℕ // Piece 3698160658676859375 3264761612081715399 2147483648 1310635886581633869 v} :=
  ⟨1, certify 3698160658676859375 3264761612081715399 2147483648 1310635886581633869 1 (by decide +kernel)⟩

private def data237_18_s6 : {v : ℕ // Piece 3698160658676859375 1310635886581633869 1628165465 714040856998861608 v} :=
  ⟨1, certify 3698160658676859375 1310635886581633869 1628165465 714040856998861608 1 (by decide +kernel)⟩

private def data237_18 : Record := (3698160658676859375, 3372096890356873299, 14513067353, 714040856998861608, 0)

private def data237_18_cert : {o : Record // Valid o} :=
  ⟨data237_18, finish data237_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_18_s0.property data237_18_s1.property) data237_18_s2.property) data237_18_s3.property) data237_18_s4.property) data237_18_s5.property) data237_18_s6.property) (by decide +kernel)⟩

private def data237_19_s0 : {v : ℕ // Piece 3698160658676859375 3047664493625333643 2147483648 1248153537452279058 v} :=
  ⟨0, certify 3698160658676859375 3047664493625333643 2147483648 1248153537452279058 0 (by decide +kernel)⟩

private def data237_19_s1 : {v : ℕ // Piece 3698160658676859375 1248153537452279058 2147483648 182032872158608173 v} :=
  ⟨0, certify 3698160658676859375 1248153537452279058 2147483648 182032872158608173 0 (by decide +kernel)⟩

private def data237_19_s2 : {v : ℕ // Piece 3698160658676859375 182032872158608173 2147483648 1163512971202781988 v} :=
  ⟨1, certify 3698160658676859375 182032872158608173 2147483648 1163512971202781988 1 (by decide +kernel)⟩

private def data237_19_s3 : {v : ℕ // Piece 3698160658676859375 1163512971202781988 2147483648 631736387340279003 v} :=
  ⟨1, certify 3698160658676859375 1163512971202781988 2147483648 631736387340279003 1 (by decide +kernel)⟩

private def data237_19_s4 : {v : ℕ // Piece 3698160658676859375 631736387340279003 2147483648 977611393580667093 v} :=
  ⟨0, certify 3698160658676859375 631736387340279003 2147483648 977611393580667093 0 (by decide +kernel)⟩

private def data237_19_s5 : {v : ℕ // Piece 3698160658676859375 977611393580667093 2147483648 2746871976518753508 v} :=
  ⟨1, certify 3698160658676859375 977611393580667093 2147483648 2746871976518753508 1 (by decide +kernel)⟩

private def data237_19_s6 : {v : ℕ // Piece 3698160658676859375 2746871976518753508 1628165465 669763974226616856 v} :=
  ⟨0, certify 3698160658676859375 2746871976518753508 1628165465 669763974226616856 0 (by decide +kernel)⟩

private def data237_19 : Record := (3698160658676859375, 3047664493625333643, 14513067353, 669763974226616856, 1)

private def data237_19_cert : {o : Record // Valid o} :=
  ⟨data237_19, finish data237_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_19_s0.property data237_19_s1.property) data237_19_s2.property) data237_19_s3.property) data237_19_s4.property) data237_19_s5.property) data237_19_s6.property) (by decide +kernel)⟩

private def data237_20_s0 : {v : ℕ // Piece 3698160658676859375 417818149300868850 2147483648 302491201655049975 v} :=
  ⟨1, certify 3698160658676859375 417818149300868850 2147483648 302491201655049975 1 (by decide +kernel)⟩

private def data237_20_s1 : {v : ℕ // Piece 3698160658676859375 302491201655049975 2147483648 3297153674360883600 v} :=
  ⟨1, certify 3698160658676859375 302491201655049975 2147483648 3297153674360883600 1 (by decide +kernel)⟩

private def data237_20_s2 : {v : ℕ // Piece 3698160658676859375 3297153674360883600 2147483648 140843784061444725 v} :=
  ⟨0, certify 3698160658676859375 3297153674360883600 2147483648 140843784061444725 0 (by decide +kernel)⟩

private def data237_20_s3 : {v : ℕ // Piece 3698160658676859375 140843784061444725 2147483648 539623941251495850 v} :=
  ⟨0, certify 3698160658676859375 140843784061444725 2147483648 539623941251495850 0 (by decide +kernel)⟩

private def data237_20_s4 : {v : ℕ // Piece 3698160658676859375 539623941251495850 2147483648 4964073137315100 v} :=
  ⟨0, certify 3698160658676859375 539623941251495850 2147483648 4964073137315100 0 (by decide +kernel)⟩

private def data237_20_s5 : {v : ℕ // Piece 3698160658676859375 4964073137315100 2147483648 2794344842548211850 v} :=
  ⟨1, certify 3698160658676859375 4964073137315100 2147483648 2794344842548211850 1 (by decide +kernel)⟩

private def data237_20_s6 : {v : ℕ // Piece 3698160658676859375 2794344842548211850 1628165465 3596061875834796075 v} :=
  ⟨0, certify 3698160658676859375 2794344842548211850 1628165465 3596061875834796075 0 (by decide +kernel)⟩

private def data237_20 : Record := (3698160658676859375, 417818149300868850, 14513067353, 3596061875834796075, 1)

private def data237_20_cert : {o : Record // Valid o} :=
  ⟨data237_20, finish data237_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_20_s0.property data237_20_s1.property) data237_20_s2.property) data237_20_s3.property) data237_20_s4.property) data237_20_s5.property) data237_20_s6.property) (by decide +kernel)⟩

private def data237_21_s0 : {v : ℕ // Piece 3698160658676859375 1683724014463302000 2147483648 3010493915329690125 v} :=
  ⟨1, certify 3698160658676859375 1683724014463302000 2147483648 3010493915329690125 1 (by decide +kernel)⟩

private def data237_21_s1 : {v : ℕ // Piece 3698160658676859375 3010493915329690125 2147483648 2163909415523050125 v} :=
  ⟨1, certify 3698160658676859375 3010493915329690125 2147483648 2163909415523050125 1 (by decide +kernel)⟩

private def data237_21_s2 : {v : ℕ // Piece 3698160658676859375 2163909415523050125 2147483648 2890358657150241375 v} :=
  ⟨1, certify 3698160658676859375 2163909415523050125 2147483648 2890358657150241375 1 (by decide +kernel)⟩

private def data237_21_s3 : {v : ℕ // Piece 3698160658676859375 2890358657150241375 2147483648 2004330171185779500 v} :=
  ⟨1, certify 3698160658676859375 2890358657150241375 2147483648 2004330171185779500 1 (by decide +kernel)⟩

private def data237_21_s4 : {v : ℕ // Piece 3698160658676859375 2004330171185779500 2147483648 3394921437840570750 v} :=
  ⟨0, certify 3698160658676859375 2004330171185779500 2147483648 3394921437840570750 0 (by decide +kernel)⟩

private def data237_21_s5 : {v : ℕ // Piece 3698160658676859375 3394921437840570750 2147483648 1755535928436021375 v} :=
  ⟨0, certify 3698160658676859375 3394921437840570750 2147483648 1755535928436021375 0 (by decide +kernel)⟩

private def data237_21_s6 : {v : ℕ // Piece 3698160658676859375 1755535928436021375 1628165465 325736720965443375 v} :=
  ⟨0, certify 3698160658676859375 1755535928436021375 1628165465 325736720965443375 0 (by decide +kernel)⟩

private def data237_21 : Record := (3698160658676859375, 1683724014463302000, 14513067353, 325736720965443375, 0)

private def data237_21_cert : {o : Record // Valid o} :=
  ⟨data237_21, finish data237_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_21_s0.property data237_21_s1.property) data237_21_s2.property) data237_21_s3.property) data237_21_s4.property) data237_21_s5.property) data237_21_s6.property) (by decide +kernel)⟩

private def data237_22_s0 : {v : ℕ // Piece 3698160658676859375 820442080770716250 2147483648 2868474909775860000 v} :=
  ⟨0, certify 3698160658676859375 820442080770716250 2147483648 2868474909775860000 0 (by decide +kernel)⟩

private def data237_22_s1 : {v : ℕ // Piece 3698160658676859375 2868474909775860000 2147483648 1822962958108503750 v} :=
  ⟨0, certify 3698160658676859375 2868474909775860000 2147483648 1822962958108503750 0 (by decide +kernel)⟩

private def data237_22_s2 : {v : ℕ // Piece 3698160658676859375 1822962958108503750 2147483648 3325220835195538125 v} :=
  ⟨0, certify 3698160658676859375 1822962958108503750 2147483648 3325220835195538125 0 (by decide +kernel)⟩

private def data237_22_s3 : {v : ℕ // Piece 3698160658676859375 3325220835195538125 2147483648 44886549160963125 v} :=
  ⟨0, certify 3698160658676859375 3325220835195538125 2147483648 44886549160963125 0 (by decide +kernel)⟩

private def data237_22_s4 : {v : ℕ // Piece 3698160658676859375 44886549160963125 2147483648 1555852206976278750 v} :=
  ⟨0, certify 3698160658676859375 44886549160963125 2147483648 1555852206976278750 0 (by decide +kernel)⟩

private def data237_22_s5 : {v : ℕ // Piece 3698160658676859375 1555852206976278750 2147483648 3534324240027735000 v} :=
  ⟨1, certify 3698160658676859375 1555852206976278750 2147483648 3534324240027735000 1 (by decide +kernel)⟩

private def data237_22_s6 : {v : ℕ // Piece 3698160658676859375 3534324240027735000 1628165465 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 3534324240027735000 1628165465 1682138752218973125 1 (by decide +kernel)⟩

private def data237_22 : Record := (3698160658676859375, 820442080770716250, 14513067353, 1682138752218973125, 0)

private def data237_22_cert : {o : Record // Valid o} :=
  ⟨data237_22, finish data237_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_22_s0.property data237_22_s1.property) data237_22_s2.property) data237_22_s3.property) data237_22_s4.property) data237_22_s5.property) data237_22_s6.property) (by decide +kernel)⟩

private def data237_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data237_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data237_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data237_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data237_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 2147483648 443779279041223125 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 2147483648 443779279041223125 1 (by decide +kernel)⟩

private def data237_23_s5 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data237_23_s6 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 1628165465 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 1628165465 147926426347074375 0 (by decide +kernel)⟩

private def data237_23 : Record := (3698160658676859375, 443779279041223125, 14513067353, 147926426347074375, 0)

private def data237_23_cert : {o : Record // Valid o} :=
  ⟨data237_23, finish data237_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data237_23_s0.property data237_23_s1.property) data237_23_s2.property) data237_23_s3.property) data237_23_s4.property) data237_23_s5.property) data237_23_s6.property) (by decide +kernel)⟩


private def runs237 : List Record := [data237_0, data237_1, data237_2, data237_3, data237_4, data237_5, data237_6, data237_7, data237_8, data237_9, data237_10, data237_11, data237_12, data237_13, data237_14, data237_15, data237_16, data237_17, data237_18, data237_19, data237_20, data237_21, data237_22, data237_23]

private lemma cert237 : ∀ o ∈ runs237, Valid o :=
  valid_cons (o := data237_0) data237_0_cert.property (
    valid_cons (o := data237_1) data237_1_cert.property (
    valid_cons (o := data237_2) data237_2_cert.property (
    valid_cons (o := data237_3) data237_3_cert.property (
    valid_cons (o := data237_4) data237_4_cert.property (
    valid_cons (o := data237_5) data237_5_cert.property (
    valid_cons (o := data237_6) data237_6_cert.property (
    valid_cons (o := data237_7) data237_7_cert.property (
    valid_cons (o := data237_8) data237_8_cert.property (
    valid_cons (o := data237_9) data237_9_cert.property (
    valid_cons (o := data237_10) data237_10_cert.property (
    valid_cons (o := data237_11) data237_11_cert.property (
    valid_cons (o := data237_12) data237_12_cert.property (
    valid_cons (o := data237_13) data237_13_cert.property (
    valid_cons (o := data237_14) data237_14_cert.property (
    valid_cons (o := data237_15) data237_15_cert.property (
    valid_cons (o := data237_16) data237_16_cert.property (
    valid_cons (o := data237_17) data237_17_cert.property (
    valid_cons (o := data237_18) data237_18_cert.property (
    valid_cons (o := data237_19) data237_19_cert.property (
    valid_cons (o := data237_20) data237_20_cert.property (
    valid_cons (o := data237_21) data237_21_cert.property (
    valid_cons (o := data237_22) data237_22_cert.property (
    valid_cons (o := data237_23) data237_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row237 : Covered 237 :=
  col25 237 (by decide) runs237 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert237 (by decide +kernel)

private def data251_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data251_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data251_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data251_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data251_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 2147483648 560503442965931026 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 2147483648 560503442965931026 0 (by decide +kernel)⟩

private def data251_0_s5 : {v : ℕ // Piece 3698160658676859375 560503442965931026 2147483648 3521299293342533431 v} :=
  ⟨0, certify 3698160658676859375 560503442965931026 2147483648 3521299293342533431 0 (by decide +kernel)⟩

private def data251_0_s6 : {v : ℕ // Piece 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 v} :=
  ⟨0, certify 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 0 (by decide +kernel)⟩

private def data251_0_s7 : {v : ℕ // Piece 3698160658676859375 1163636317886716111 337985817 3455407726490406992 v} :=
  ⟨0, certify 3698160658676859375 1163636317886716111 337985817 3455407726490406992 0 (by decide +kernel)⟩

private def data251_0 : Record := (3698160658676859375, 1, 15370371353, 3455407726490406992, 0)

private def data251_0_cert : {o : Record // Valid o} :=
  ⟨data251_0, finish data251_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_0_s0.property data251_0_s1.property) data251_0_s2.property) data251_0_s3.property) data251_0_s4.property) data251_0_s5.property) data251_0_s6.property) data251_0_s7.property) (by decide +kernel)⟩

private def data251_1_s0 : {v : ℕ // Piece 3698160658676859375 1703920308781365407 2147483648 3582047862944207117 v} :=
  ⟨1, certify 3698160658676859375 1703920308781365407 2147483648 3582047862944207117 1 (by decide +kernel)⟩

private def data251_1_s1 : {v : ℕ // Piece 3698160658676859375 3582047862944207117 2147483648 2834902853942513252 v} :=
  ⟨0, certify 3698160658676859375 3582047862944207117 2147483648 2834902853942513252 0 (by decide +kernel)⟩

private def data251_1_s2 : {v : ℕ // Piece 3698160658676859375 2834902853942513252 2147483648 2367968230089860312 v} :=
  ⟨0, certify 3698160658676859375 2834902853942513252 2147483648 2367968230089860312 0 (by decide +kernel)⟩

private def data251_1_s3 : {v : ℕ // Piece 3698160658676859375 2367968230089860312 2147483648 900806520239291672 v} :=
  ⟨0, certify 3698160658676859375 2367968230089860312 2147483648 900806520239291672 0 (by decide +kernel)⟩

private def data251_1_s4 : {v : ℕ // Piece 3698160658676859375 900806520239291672 2147483648 1496240331299511332 v} :=
  ⟨1, certify 3698160658676859375 900806520239291672 2147483648 1496240331299511332 1 (by decide +kernel)⟩

private def data251_1_s5 : {v : ℕ // Piece 3698160658676859375 1496240331299511332 2147483648 2128154793498577667 v} :=
  ⟨1, certify 3698160658676859375 1496240331299511332 2147483648 2128154793498577667 1 (by decide +kernel)⟩

private def data251_1_s6 : {v : ℕ // Piece 3698160658676859375 2128154793498577667 2147483648 399653452054425302 v} :=
  ⟨0, certify 3698160658676859375 2128154793498577667 2147483648 399653452054425302 0 (by decide +kernel)⟩

private def data251_1_s7 : {v : ℕ // Piece 3698160658676859375 399653452054425302 337985817 787175885303585119 v} :=
  ⟨1, certify 3698160658676859375 399653452054425302 337985817 787175885303585119 1 (by decide +kernel)⟩

private def data251_1 : Record := (3698160658676859375, 1703920308781365407, 15370371353, 787175885303585119, 0)

private def data251_1_cert : {o : Record // Valid o} :=
  ⟨data251_1, finish data251_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_1_s0.property data251_1_s1.property) data251_1_s2.property) data251_1_s3.property) data251_1_s4.property) data251_1_s5.property) data251_1_s6.property) data251_1_s7.property) (by decide +kernel)⟩

private def data251_2_s0 : {v : ℕ // Piece 3698160658676859375 3464248623510784049 2147483648 374290037169412019 v} :=
  ⟨1, certify 3698160658676859375 3464248623510784049 2147483648 374290037169412019 1 (by decide +kernel)⟩

private def data251_2_s1 : {v : ℕ // Piece 3698160658676859375 374290037169412019 2147483648 2103523383245855339 v} :=
  ⟨0, certify 3698160658676859375 374290037169412019 2147483648 2103523383245855339 0 (by decide +kernel)⟩

private def data251_2_s2 : {v : ℕ // Piece 3698160658676859375 2103523383245855339 2147483648 2091820070110112009 v} :=
  ⟨1, certify 3698160658676859375 2103523383245855339 2147483648 2091820070110112009 1 (by decide +kernel)⟩

private def data251_2_s3 : {v : ℕ // Piece 3698160658676859375 2091820070110112009 2147483648 2596929647506010654 v} :=
  ⟨0, certify 3698160658676859375 2091820070110112009 2147483648 2596929647506010654 0 (by decide +kernel)⟩

private def data251_2_s4 : {v : ℕ // Piece 3698160658676859375 2596929647506010654 2147483648 811785060051801149 v} :=
  ⟨0, certify 3698160658676859375 2596929647506010654 2147483648 811785060051801149 0 (by decide +kernel)⟩

private def data251_2_s5 : {v : ℕ // Piece 3698160658676859375 811785060051801149 2147483648 1859302075592151494 v} :=
  ⟨1, certify 3698160658676859375 811785060051801149 2147483648 1859302075592151494 1 (by decide +kernel)⟩

private def data251_2_s6 : {v : ℕ // Piece 3698160658676859375 1859302075592151494 2147483648 325219488295644689 v} :=
  ⟨1, certify 3698160658676859375 1859302075592151494 2147483648 325219488295644689 1 (by decide +kernel)⟩

private def data251_2_s7 : {v : ℕ // Piece 3698160658676859375 325219488295644689 337985817 1020133573036342483 v} :=
  ⟨0, certify 3698160658676859375 325219488295644689 337985817 1020133573036342483 0 (by decide +kernel)⟩

private def data251_2 : Record := (3698160658676859375, 3464248623510784049, 15370371353, 1020133573036342483, 0)

private def data251_2_cert : {o : Record // Valid o} :=
  ⟨data251_2, finish data251_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_2_s0.property data251_2_s1.property) data251_2_s2.property) data251_2_s3.property) data251_2_s4.property) data251_2_s5.property) data251_2_s6.property) data251_2_s7.property) (by decide +kernel)⟩

private def data251_3_s0 : {v : ℕ // Piece 3698160658676859375 2684417814189631393 2147483648 530872844645806183 v} :=
  ⟨1, certify 3698160658676859375 2684417814189631393 2147483648 530872844645806183 1 (by decide +kernel)⟩

private def data251_3_s1 : {v : ℕ // Piece 3698160658676859375 530872844645806183 2147483648 2546414879386558423 v} :=
  ⟨1, certify 3698160658676859375 530872844645806183 2147483648 2546414879386558423 1 (by decide +kernel)⟩

private def data251_3_s2 : {v : ℕ // Piece 3698160658676859375 2546414879386558423 2147483648 2453430658435724113 v} :=
  ⟨0, certify 3698160658676859375 2546414879386558423 2147483648 2453430658435724113 0 (by decide +kernel)⟩

private def data251_3_s3 : {v : ℕ // Piece 3698160658676859375 2453430658435724113 2147483648 3646082123347953628 v} :=
  ⟨0, certify 3698160658676859375 2453430658435724113 2147483648 3646082123347953628 0 (by decide +kernel)⟩

private def data251_3_s4 : {v : ℕ // Piece 3698160658676859375 3646082123347953628 2147483648 1255747615697971093 v} :=
  ⟨0, certify 3698160658676859375 3646082123347953628 2147483648 1255747615697971093 0 (by decide +kernel)⟩

private def data251_3_s5 : {v : ℕ // Piece 3698160658676859375 1255747615697971093 2147483648 2152659091167833758 v} :=
  ⟨1, certify 3698160658676859375 1255747615697971093 2147483648 2152659091167833758 1 (by decide +kernel)⟩

private def data251_3_s6 : {v : ℕ // Piece 3698160658676859375 2152659091167833758 2147483648 2146323794159363248 v} :=
  ⟨0, certify 3698160658676859375 2152659091167833758 2147483648 2146323794159363248 0 (by decide +kernel)⟩

private def data251_3_s7 : {v : ℕ // Piece 3698160658676859375 2146323794159363248 337985817 2318707499721790481 v} :=
  ⟨1, certify 3698160658676859375 2146323794159363248 337985817 2318707499721790481 1 (by decide +kernel)⟩

private def data251_3 : Record := (3698160658676859375, 2684417814189631393, 15370371353, 2318707499721790481, 0)

private def data251_3_cert : {o : Record // Valid o} :=
  ⟨data251_3, finish data251_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_3_s0.property data251_3_s1.property) data251_3_s2.property) data251_3_s3.property) data251_3_s4.property) data251_3_s5.property) data251_3_s6.property) data251_3_s7.property) (by decide +kernel)⟩

private def data251_4_s0 : {v : ℕ // Piece 3698160658676859375 2460569821908931596 2147483648 2008843192063846101 v} :=
  ⟨1, certify 3698160658676859375 2460569821908931596 2147483648 2008843192063846101 1 (by decide +kernel)⟩

private def data251_4_s1 : {v : ℕ // Piece 3698160658676859375 2008843192063846101 2147483648 3164340697259335131 v} :=
  ⟨1, certify 3698160658676859375 2008843192063846101 2147483648 3164340697259335131 1 (by decide +kernel)⟩

private def data251_4_s2 : {v : ℕ // Piece 3698160658676859375 3164340697259335131 2147483648 2715068452285034436 v} :=
  ⟨0, certify 3698160658676859375 3164340697259335131 2147483648 2715068452285034436 0 (by decide +kernel)⟩

private def data251_4_s3 : {v : ℕ // Piece 3698160658676859375 2715068452285034436 2147483648 3454762588089183516 v} :=
  ⟨0, certify 3698160658676859375 2715068452285034436 2147483648 3454762588089183516 0 (by decide +kernel)⟩

private def data251_4_s4 : {v : ℕ // Piece 3698160658676859375 3454762588089183516 2147483648 1025572004485191246 v} :=
  ⟨0, certify 3698160658676859375 3454762588089183516 2147483648 1025572004485191246 0 (by decide +kernel)⟩

private def data251_4_s5 : {v : ℕ // Piece 3698160658676859375 1025572004485191246 2147483648 74129818283545251 v} :=
  ⟨1, certify 3698160658676859375 1025572004485191246 2147483648 74129818283545251 1 (by decide +kernel)⟩

private def data251_4_s6 : {v : ℕ // Piece 3698160658676859375 74129818283545251 2147483648 965346348710971281 v} :=
  ⟨1, certify 3698160658676859375 74129818283545251 2147483648 965346348710971281 1 (by decide +kernel)⟩

private def data251_4_s7 : {v : ℕ // Piece 3698160658676859375 965346348710971281 337985817 79271460474681732 v} :=
  ⟨1, certify 3698160658676859375 965346348710971281 337985817 79271460474681732 1 (by decide +kernel)⟩

private def data251_4 : Record := (3698160658676859375, 2460569821908931596, 15370371353, 79271460474681732, 1)

private def data251_4_cert : {o : Record // Valid o} :=
  ⟨data251_4, finish data251_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_4_s0.property data251_4_s1.property) data251_4_s2.property) data251_4_s3.property) data251_4_s4.property) data251_4_s5.property) data251_4_s6.property) data251_4_s7.property) (by decide +kernel)⟩

private def data251_5_s0 : {v : ℕ // Piece 3698160658676859375 145373678454929622 2147483648 2646516976709503407 v} :=
  ⟨0, certify 3698160658676859375 145373678454929622 2147483648 2646516976709503407 0 (by decide +kernel)⟩

private def data251_5_s1 : {v : ℕ // Piece 3698160658676859375 2646516976709503407 2147483648 771911685045313242 v} :=
  ⟨1, certify 3698160658676859375 2646516976709503407 2147483648 771911685045313242 1 (by decide +kernel)⟩

private def data251_5_s2 : {v : ℕ // Piece 3698160658676859375 771911685045313242 2147483648 3270216629888865627 v} :=
  ⟨1, certify 3698160658676859375 771911685045313242 2147483648 3270216629888865627 1 (by decide +kernel)⟩

private def data251_5_s3 : {v : ℕ // Piece 3698160658676859375 3270216629888865627 2147483648 3458995714896205812 v} :=
  ⟨0, certify 3698160658676859375 3270216629888865627 2147483648 3458995714896205812 0 (by decide +kernel)⟩

private def data251_5_s4 : {v : ℕ // Piece 3698160658676859375 3458995714896205812 2147483648 3227726670710955297 v} :=
  ⟨1, certify 3698160658676859375 3458995714896205812 2147483648 3227726670710955297 1 (by decide +kernel)⟩

private def data251_5_s5 : {v : ℕ // Piece 3698160658676859375 3227726670710955297 2147483648 1700918606300411832 v} :=
  ⟨1, certify 3698160658676859375 3227726670710955297 2147483648 1700918606300411832 1 (by decide +kernel)⟩

private def data251_5_s6 : {v : ℕ // Piece 3698160658676859375 1700918606300411832 2147483648 29033759264883792 v} :=
  ⟨0, certify 3698160658676859375 1700918606300411832 2147483648 29033759264883792 0 (by decide +kernel)⟩

private def data251_5_s7 : {v : ℕ // Piece 3698160658676859375 29033759264883792 337985817 2526042312648576399 v} :=
  ⟨0, certify 3698160658676859375 29033759264883792 337985817 2526042312648576399 0 (by decide +kernel)⟩

private def data251_5 : Record := (3698160658676859375, 145373678454929622, 15370371353, 2526042312648576399, 0)

private def data251_5_cert : {o : Record // Valid o} :=
  ⟨data251_5, finish data251_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_5_s0.property data251_5_s1.property) data251_5_s2.property) data251_5_s3.property) data251_5_s4.property) data251_5_s5.property) data251_5_s6.property) data251_5_s7.property) (by decide +kernel)⟩

private def data251_6_s0 : {v : ℕ // Piece 3698160658676859375 3162077303758708429 2147483648 2656014383892879049 v} :=
  ⟨0, certify 3698160658676859375 3162077303758708429 2147483648 2656014383892879049 0 (by decide +kernel)⟩

private def data251_6_s1 : {v : ℕ // Piece 3698160658676859375 2656014383892879049 2147483648 3582415121196450769 v} :=
  ⟨1, certify 3698160658676859375 2656014383892879049 2147483648 3582415121196450769 1 (by decide +kernel)⟩

private def data251_6_s2 : {v : ℕ // Piece 3698160658676859375 3582415121196450769 2147483648 2495232873953837839 v} :=
  ⟨1, certify 3698160658676859375 3582415121196450769 2147483648 2495232873953837839 1 (by decide +kernel)⟩

private def data251_6_s3 : {v : ℕ // Piece 3698160658676859375 2495232873953837839 2147483648 1286134723108647634 v} :=
  ⟨0, certify 3698160658676859375 2495232873953837839 2147483648 1286134723108647634 0 (by decide +kernel)⟩

private def data251_6_s4 : {v : ℕ // Piece 3698160658676859375 1286134723108647634 2147483648 400613836734365029 v} :=
  ⟨1, certify 3698160658676859375 1286134723108647634 2147483648 400613836734365029 1 (by decide +kernel)⟩

private def data251_6_s5 : {v : ℕ // Piece 3698160658676859375 400613836734365029 2147483648 3459047809687786774 v} :=
  ⟨0, certify 3698160658676859375 400613836734365029 2147483648 3459047809687786774 0 (by decide +kernel)⟩

private def data251_6_s6 : {v : ℕ // Piece 3698160658676859375 3459047809687786774 2147483648 1238857091079971494 v} :=
  ⟨0, certify 3698160658676859375 3459047809687786774 2147483648 1238857091079971494 0 (by decide +kernel)⟩

private def data251_6_s7 : {v : ℕ // Piece 3698160658676859375 1238857091079971494 337985817 3693048479160216818 v} :=
  ⟨0, certify 3698160658676859375 1238857091079971494 337985817 3693048479160216818 0 (by decide +kernel)⟩

private def data251_6 : Record := (3698160658676859375, 3162077303758708429, 15370371353, 3693048479160216818, 1)

private def data251_6_cert : {o : Record // Valid o} :=
  ⟨data251_6, finish data251_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_6_s0.property data251_6_s1.property) data251_6_s2.property) data251_6_s3.property) data251_6_s4.property) data251_6_s5.property) data251_6_s6.property) data251_6_s7.property) (by decide +kernel)⟩

private def data251_7_s0 : {v : ℕ // Piece 3698160658676859375 2339579348081339303 2147483648 441671688441602018 v} :=
  ⟨1, certify 3698160658676859375 2339579348081339303 2147483648 441671688441602018 1 (by decide +kernel)⟩

private def data251_7_s1 : {v : ℕ // Piece 3698160658676859375 441671688441602018 2147483648 2011172363867176808 v} :=
  ⟨1, certify 3698160658676859375 441671688441602018 2147483648 2011172363867176808 1 (by decide +kernel)⟩

private def data251_7_s2 : {v : ℕ // Piece 3698160658676859375 2011172363867176808 2147483648 375472858096922798 v} :=
  ⟨0, certify 3698160658676859375 2011172363867176808 2147483648 375472858096922798 0 (by decide +kernel)⟩

private def data251_7_s3 : {v : ℕ // Piece 3698160658676859375 375472858096922798 2147483648 1190042927588660363 v} :=
  ⟨1, certify 3698160658676859375 375472858096922798 2147483648 1190042927588660363 1 (by decide +kernel)⟩

private def data251_7_s4 : {v : ℕ // Piece 3698160658676859375 1190042927588660363 2147483648 72565219453352378 v} :=
  ⟨0, certify 3698160658676859375 1190042927588660363 2147483648 72565219453352378 0 (by decide +kernel)⟩

private def data251_7_s5 : {v : ℕ // Piece 3698160658676859375 72565219453352378 2147483648 777044685825926093 v} :=
  ⟨1, certify 3698160658676859375 72565219453352378 2147483648 777044685825926093 1 (by decide +kernel)⟩

private def data251_7_s6 : {v : ℕ // Piece 3698160658676859375 777044685825926093 2147483648 1710858910766079383 v} :=
  ⟨0, certify 3698160658676859375 777044685825926093 2147483648 1710858910766079383 0 (by decide +kernel)⟩

private def data251_7_s7 : {v : ℕ // Piece 3698160658676859375 1710858910766079383 337985817 3081037453219137826 v} :=
  ⟨0, certify 3698160658676859375 1710858910766079383 337985817 3081037453219137826 0 (by decide +kernel)⟩

private def data251_7 : Record := (3698160658676859375, 2339579348081339303, 15370371353, 3081037453219137826, 0)

private def data251_7_cert : {o : Record // Valid o} :=
  ⟨data251_7, finish data251_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_7_s0.property data251_7_s1.property) data251_7_s2.property) data251_7_s3.property) data251_7_s4.property) data251_7_s5.property) data251_7_s6.property) data251_7_s7.property) (by decide +kernel)⟩

private def data251_8_s0 : {v : ℕ // Piece 3698160658676859375 2923073890616208731 2147483648 2025519405101544161 v} :=
  ⟨0, certify 3698160658676859375 2923073890616208731 2147483648 2025519405101544161 0 (by decide +kernel)⟩

private def data251_8_s1 : {v : ℕ // Piece 3698160658676859375 2025519405101544161 2147483648 1976962992735944366 v} :=
  ⟨0, certify 3698160658676859375 2025519405101544161 2147483648 1976962992735944366 0 (by decide +kernel)⟩

private def data251_8_s2 : {v : ℕ // Piece 3698160658676859375 1976962992735944366 2147483648 2108121040607924471 v} :=
  ⟨0, certify 3698160658676859375 1976962992735944366 2147483648 2108121040607924471 0 (by decide +kernel)⟩

private def data251_8_s3 : {v : ℕ // Piece 3698160658676859375 2108121040607924471 2147483648 3071029674665687726 v} :=
  ⟨1, certify 3698160658676859375 2108121040607924471 2147483648 3071029674665687726 1 (by decide +kernel)⟩

private def data251_8_s4 : {v : ℕ // Piece 3698160658676859375 3071029674665687726 2147483648 1446974089522519256 v} :=
  ⟨0, certify 3698160658676859375 3071029674665687726 2147483648 1446974089522519256 0 (by decide +kernel)⟩

private def data251_8_s5 : {v : ℕ // Piece 3698160658676859375 1446974089522519256 2147483648 427328142531586061 v} :=
  ⟨0, certify 3698160658676859375 1446974089522519256 2147483648 427328142531586061 0 (by decide +kernel)⟩

private def data251_8_s6 : {v : ℕ // Piece 3698160658676859375 427328142531586061 2147483648 3588161398348893266 v} :=
  ⟨1, certify 3698160658676859375 427328142531586061 2147483648 3588161398348893266 1 (by decide +kernel)⟩

private def data251_8_s7 : {v : ℕ // Piece 3698160658676859375 3588161398348893266 337985817 3398334879684909652 v} :=
  ⟨0, certify 3698160658676859375 3588161398348893266 337985817 3398334879684909652 0 (by decide +kernel)⟩

private def data251_8 : Record := (3698160658676859375, 2923073890616208731, 15370371353, 3398334879684909652, 0)

private def data251_8_cert : {o : Record // Valid o} :=
  ⟨data251_8, finish data251_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_8_s0.property data251_8_s1.property) data251_8_s2.property) data251_8_s3.property) data251_8_s4.property) data251_8_s5.property) data251_8_s6.property) data251_8_s7.property) (by decide +kernel)⟩

private def data251_9_s0 : {v : ℕ // Piece 3698160658676859375 1085515963023023317 2147483648 1681377727013671702 v} :=
  ⟨1, certify 3698160658676859375 1085515963023023317 2147483648 1681377727013671702 1 (by decide +kernel)⟩

private def data251_9_s1 : {v : ℕ // Piece 3698160658676859375 1681377727013671702 2147483648 2664706938033316012 v} :=
  ⟨1, certify 3698160658676859375 1681377727013671702 2147483648 2664706938033316012 1 (by decide +kernel)⟩

private def data251_9_s2 : {v : ℕ // Piece 3698160658676859375 2664706938033316012 2147483648 3397512387370290247 v} :=
  ⟨0, certify 3698160658676859375 2664706938033316012 2147483648 3397512387370290247 0 (by decide +kernel)⟩

private def data251_9_s3 : {v : ℕ // Piece 3698160658676859375 3397512387370290247 2147483648 3176179914516557782 v} :=
  ⟨0, certify 3698160658676859375 3397512387370290247 2147483648 3176179914516557782 0 (by decide +kernel)⟩

private def data251_9_s4 : {v : ℕ // Piece 3698160658676859375 3176179914516557782 2147483648 1046523865121811367 v} :=
  ⟨1, certify 3698160658676859375 3176179914516557782 2147483648 1046523865121811367 1 (by decide +kernel)⟩

private def data251_9_s5 : {v : ℕ // Piece 3698160658676859375 1046523865121811367 2147483648 2362160856532557502 v} :=
  ⟨0, certify 3698160658676859375 1046523865121811367 2147483648 2362160856532557502 0 (by decide +kernel)⟩

private def data251_9_s6 : {v : ℕ // Piece 3698160658676859375 2362160856532557502 2147483648 55149642955044562 v} :=
  ⟨1, certify 3698160658676859375 2362160856532557502 2147483648 55149642955044562 1 (by decide +kernel)⟩

private def data251_9_s7 : {v : ℕ // Piece 3698160658676859375 55149642955044562 337985817 1981904193581410589 v} :=
  ⟨1, certify 3698160658676859375 55149642955044562 337985817 1981904193581410589 1 (by decide +kernel)⟩

private def data251_9 : Record := (3698160658676859375, 1085515963023023317, 15370371353, 1981904193581410589, 1)

private def data251_9_cert : {o : Record // Valid o} :=
  ⟨data251_9, finish data251_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_9_s0.property data251_9_s1.property) data251_9_s2.property) data251_9_s3.property) data251_9_s4.property) data251_9_s5.property) data251_9_s6.property) data251_9_s7.property) (by decide +kernel)⟩

private def data251_10_s0 : {v : ℕ // Piece 3698160658676859375 2789656251680894919 2147483648 1228773972783615864 v} :=
  ⟨1, certify 3698160658676859375 2789656251680894919 2147483648 1228773972783615864 1 (by decide +kernel)⟩

private def data251_10_s1 : {v : ℕ // Piece 3698160658676859375 1228773972783615864 2147483648 1635815852440447659 v} :=
  ⟨0, certify 3698160658676859375 1228773972783615864 2147483648 1635815852440447659 0 (by decide +kernel)⟩

private def data251_10_s2 : {v : ℕ // Piece 3698160658676859375 1635815852440447659 2147483648 1404762581937878304 v} :=
  ⟨1, certify 3698160658676859375 1635815852440447659 2147483648 1404762581937878304 1 (by decide +kernel)⟩

private def data251_10_s3 : {v : ℕ // Piece 3698160658676859375 1404762581937878304 2147483648 300623809892520174 v} :=
  ⟨1, certify 3698160658676859375 1404762581937878304 2147483648 300623809892520174 1 (by decide +kernel)⟩

private def data251_10_s4 : {v : ℕ // Piece 3698160658676859375 300623809892520174 2147483648 1522531364114435019 v} :=
  ⟨0, certify 3698160658676859375 300623809892520174 2147483648 1522531364114435019 0 (by decide +kernel)⟩

private def data251_10_s5 : {v : ℕ // Piece 3698160658676859375 1522531364114435019 2147483648 2229065507786474589 v} :=
  ⟨0, certify 3698160658676859375 1522531364114435019 2147483648 2229065507786474589 0 (by decide +kernel)⟩

private def data251_10_s6 : {v : ℕ // Piece 3698160658676859375 2229065507786474589 2147483648 2508140240347543134 v} :=
  ⟨0, certify 3698160658676859375 2229065507786474589 2147483648 2508140240347543134 0 (by decide +kernel)⟩

private def data251_10_s7 : {v : ℕ // Piece 3698160658676859375 2508140240347543134 337985817 483217588370748648 v} :=
  ⟨0, certify 3698160658676859375 2508140240347543134 337985817 483217588370748648 0 (by decide +kernel)⟩

private def data251_10 : Record := (3698160658676859375, 2789656251680894919, 15370371353, 483217588370748648, 1)

private def data251_10_cert : {o : Record // Valid o} :=
  ⟨data251_10, finish data251_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_10_s0.property data251_10_s1.property) data251_10_s2.property) data251_10_s3.property) data251_10_s4.property) data251_10_s5.property) data251_10_s6.property) data251_10_s7.property) (by decide +kernel)⟩

private def data251_11_s0 : {v : ℕ // Piece 3698160658676859375 265548976597052733 2147483648 616391677399735848 v} :=
  ⟨0, certify 3698160658676859375 265548976597052733 2147483648 616391677399735848 0 (by decide +kernel)⟩

private def data251_11_s1 : {v : ℕ // Piece 3698160658676859375 616391677399735848 2147483648 2479907244545133663 v} :=
  ⟨0, certify 3698160658676859375 616391677399735848 2147483648 2479907244545133663 0 (by decide +kernel)⟩

private def data251_11_s2 : {v : ℕ // Piece 3698160658676859375 2479907244545133663 2147483648 3406886642971871553 v} :=
  ⟨0, certify 3698160658676859375 2479907244545133663 2147483648 3406886642971871553 0 (by decide +kernel)⟩

private def data251_11_s3 : {v : ℕ // Piece 3698160658676859375 3406886642971871553 2147483648 1469858780186226768 v} :=
  ⟨1, certify 3698160658676859375 3406886642971871553 2147483648 1469858780186226768 1 (by decide +kernel)⟩

private def data251_11_s4 : {v : ℕ // Piece 3698160658676859375 1469858780186226768 2147483648 951188289698012808 v} :=
  ⟨1, certify 3698160658676859375 1469858780186226768 2147483648 951188289698012808 1 (by decide +kernel)⟩

private def data251_11_s5 : {v : ℕ // Piece 3698160658676859375 951188289698012808 2147483648 1861213113792916923 v} :=
  ⟨1, certify 3698160658676859375 951188289698012808 2147483648 1861213113792916923 1 (by decide +kernel)⟩

private def data251_11_s6 : {v : ℕ // Piece 3698160658676859375 1861213113792916923 2147483648 1870310764473915738 v} :=
  ⟨0, certify 3698160658676859375 1861213113792916923 2147483648 1870310764473915738 0 (by decide +kernel)⟩

private def data251_11_s7 : {v : ℕ // Piece 3698160658676859375 1870310764473915738 337985817 1617324249279377886 v} :=
  ⟨1, certify 3698160658676859375 1870310764473915738 337985817 1617324249279377886 1 (by decide +kernel)⟩

private def data251_11 : Record := (3698160658676859375, 265548976597052733, 15370371353, 1617324249279377886, 0)

private def data251_11_cert : {o : Record // Valid o} :=
  ⟨data251_11, finish data251_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_11_s0.property data251_11_s1.property) data251_11_s2.property) data251_11_s3.property) data251_11_s4.property) data251_11_s5.property) data251_11_s6.property) data251_11_s7.property) (by decide +kernel)⟩

private def data251_12_s0 : {v : ℕ // Piece 3698160658676859375 3674265895683137221 2147483648 2871137546767032976 v} :=
  ⟨0, certify 3698160658676859375 3674265895683137221 2147483648 2871137546767032976 0 (by decide +kernel)⟩

private def data251_12_s1 : {v : ℕ // Piece 3698160658676859375 2871137546767032976 2147483648 3641532710143597006 v} :=
  ⟨0, certify 3698160658676859375 2871137546767032976 2147483648 3641532710143597006 0 (by decide +kernel)⟩

private def data251_12_s2 : {v : ℕ // Piece 3698160658676859375 3641532710143597006 2147483648 1099461183933183811 v} :=
  ⟨0, certify 3698160658676859375 3641532710143597006 2147483648 1099461183933183811 0 (by decide +kernel)⟩

private def data251_12_s3 : {v : ℕ // Piece 3698160658676859375 1099461183933183811 2147483648 140288346935126641 v} :=
  ⟨0, certify 3698160658676859375 1099461183933183811 2147483648 140288346935126641 0 (by decide +kernel)⟩

private def data251_12_s4 : {v : ℕ // Piece 3698160658676859375 140288346935126641 2147483648 3327948348645724996 v} :=
  ⟨1, certify 3698160658676859375 140288346935126641 2147483648 3327948348645724996 1 (by decide +kernel)⟩

private def data251_12_s5 : {v : ℕ // Piece 3698160658676859375 3327948348645724996 2147483648 1529398220934607126 v} :=
  ⟨1, certify 3698160658676859375 3327948348645724996 2147483648 1529398220934607126 1 (by decide +kernel)⟩

private def data251_12_s6 : {v : ℕ // Piece 3698160658676859375 1529398220934607126 2147483648 365744118017467531 v} :=
  ⟨1, certify 3698160658676859375 1529398220934607126 2147483648 365744118017467531 1 (by decide +kernel)⟩

private def data251_12_s7 : {v : ℕ // Piece 3698160658676859375 365744118017467531 337985817 41839129445177357 v} :=
  ⟨1, certify 3698160658676859375 365744118017467531 337985817 41839129445177357 1 (by decide +kernel)⟩

private def data251_12 : Record := (3698160658676859375, 3674265895683137221, 15370371353, 41839129445177357, 0)

private def data251_12_cert : {o : Record // Valid o} :=
  ⟨data251_12, finish data251_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_12_s0.property data251_12_s1.property) data251_12_s2.property) data251_12_s3.property) data251_12_s4.property) data251_12_s5.property) data251_12_s6.property) data251_12_s7.property) (by decide +kernel)⟩

private def data251_13_s0 : {v : ℕ // Piece 3698160658676859375 670135966883259872 2147483648 3552445974007366157 v} :=
  ⟨1, certify 3698160658676859375 670135966883259872 2147483648 3552445974007366157 1 (by decide +kernel)⟩

private def data251_13_s1 : {v : ℕ // Piece 3698160658676859375 3552445974007366157 2147483648 2797636666820089742 v} :=
  ⟨0, certify 3698160658676859375 3552445974007366157 2147483648 2797636666820089742 0 (by decide +kernel)⟩

private def data251_13_s2 : {v : ℕ // Piece 3698160658676859375 2797636666820089742 2147483648 2471291182830374627 v} :=
  ⟨0, certify 3698160658676859375 2797636666820089742 2147483648 2471291182830374627 0 (by decide +kernel)⟩

private def data251_13_s3 : {v : ℕ // Piece 3698160658676859375 2471291182830374627 2147483648 224732409023906687 v} :=
  ⟨0, certify 3698160658676859375 2471291182830374627 2147483648 224732409023906687 0 (by decide +kernel)⟩

private def data251_13_s4 : {v : ℕ // Piece 3698160658676859375 224732409023906687 2147483648 2165991197980088672 v} :=
  ⟨1, certify 3698160658676859375 224732409023906687 2147483648 2165991197980088672 1 (by decide +kernel)⟩

private def data251_13_s5 : {v : ℕ // Piece 3698160658676859375 2165991197980088672 2147483648 1355934921070077707 v} :=
  ⟨1, certify 3698160658676859375 2165991197980088672 2147483648 1355934921070077707 1 (by decide +kernel)⟩

private def data251_13_s6 : {v : ℕ // Piece 3698160658676859375 1355934921070077707 2147483648 3108495993007885292 v} :=
  ⟨0, certify 3698160658676859375 1355934921070077707 2147483648 3108495993007885292 0 (by decide +kernel)⟩

private def data251_13_s7 : {v : ℕ // Piece 3698160658676859375 3108495993007885292 337985817 2315376030244825024 v} :=
  ⟨0, certify 3698160658676859375 3108495993007885292 337985817 2315376030244825024 0 (by decide +kernel)⟩

private def data251_13 : Record := (3698160658676859375, 670135966883259872, 15370371353, 2315376030244825024, 1)

private def data251_13_cert : {o : Record // Valid o} :=
  ⟨data251_13, finish data251_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_13_s0.property data251_13_s1.property) data251_13_s2.property) data251_13_s3.property) data251_13_s4.property) data251_13_s5.property) data251_13_s6.property) data251_13_s7.property) (by decide +kernel)⟩

private def data251_14_s0 : {v : ℕ // Piece 3698160658676859375 36196370432162429 2147483648 1162460949910124924 v} :=
  ⟨1, certify 3698160658676859375 36196370432162429 2147483648 1162460949910124924 1 (by decide +kernel)⟩

private def data251_14_s1 : {v : ℕ // Piece 3698160658676859375 1162460949910124924 2147483648 3478506869855822894 v} :=
  ⟨1, certify 3698160658676859375 1162460949910124924 2147483648 3478506869855822894 1 (by decide +kernel)⟩

private def data251_14_s2 : {v : ℕ // Piece 3698160658676859375 3478506869855822894 2147483648 2112441982149576839 v} :=
  ⟨0, certify 3698160658676859375 3478506869855822894 2147483648 2112441982149576839 0 (by decide +kernel)⟩

private def data251_14_s3 : {v : ℕ // Piece 3698160658676859375 2112441982149576839 2147483648 3309978828284009759 v} :=
  ⟨0, certify 3698160658676859375 2112441982149576839 2147483648 3309978828284009759 0 (by decide +kernel)⟩

private def data251_14_s4 : {v : ℕ // Piece 3698160658676859375 3309978828284009759 2147483648 2031240158975262779 v} :=
  ⟨0, certify 3698160658676859375 3309978828284009759 2147483648 2031240158975262779 0 (by decide +kernel)⟩

private def data251_14_s5 : {v : ℕ // Piece 3698160658676859375 2031240158975262779 2147483648 3023240266295398274 v} :=
  ⟨0, certify 3698160658676859375 2031240158975262779 2147483648 3023240266295398274 0 (by decide +kernel)⟩

private def data251_14_s6 : {v : ℕ // Piece 3698160658676859375 3023240266295398274 2147483648 335928337099506119 v} :=
  ⟨0, certify 3698160658676859375 3023240266295398274 2147483648 335928337099506119 0 (by decide +kernel)⟩

private def data251_14_s7 : {v : ℕ // Piece 3698160658676859375 335928337099506119 337985817 33454107668553568 v} :=
  ⟨0, certify 3698160658676859375 335928337099506119 337985817 33454107668553568 0 (by decide +kernel)⟩

private def data251_14 : Record := (3698160658676859375, 36196370432162429, 15370371353, 33454107668553568, 0)

private def data251_14_cert : {o : Record // Valid o} :=
  ⟨data251_14, finish data251_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_14_s0.property data251_14_s1.property) data251_14_s2.property) data251_14_s3.property) data251_14_s4.property) data251_14_s5.property) data251_14_s6.property) data251_14_s7.property) (by decide +kernel)⟩

private def data251_15_s0 : {v : ℕ // Piece 3698160658676859375 1394025591832728553 2147483648 1524437072433653143 v} :=
  ⟨0, certify 3698160658676859375 1394025591832728553 2147483648 1524437072433653143 0 (by decide +kernel)⟩

private def data251_15_s1 : {v : ℕ // Piece 3698160658676859375 1524437072433653143 2147483648 801671596939371058 v} :=
  ⟨0, certify 3698160658676859375 1524437072433653143 2147483648 801671596939371058 0 (by decide +kernel)⟩

private def data251_15_s2 : {v : ℕ // Piece 3698160658676859375 801671596939371058 2147483648 549962572762975798 v} :=
  ⟨1, certify 3698160658676859375 801671596939371058 2147483648 549962572762975798 1 (by decide +kernel)⟩

private def data251_15_s3 : {v : ℕ // Piece 3698160658676859375 549962572762975798 2147483648 3051868340893162738 v} :=
  ⟨1, certify 3698160658676859375 549962572762975798 2147483648 3051868340893162738 1 (by decide +kernel)⟩

private def data251_15_s4 : {v : ℕ // Piece 3698160658676859375 3051868340893162738 2147483648 1422513988654941628 v} :=
  ⟨0, certify 3698160658676859375 3051868340893162738 2147483648 1422513988654941628 0 (by decide +kernel)⟩

private def data251_15_s5 : {v : ℕ // Piece 3698160658676859375 1422513988654941628 2147483648 2245441107962458468 v} :=
  ⟨0, certify 3698160658676859375 1422513988654941628 2147483648 2245441107962458468 0 (by decide +kernel)⟩

private def data251_15_s6 : {v : ℕ // Piece 3698160658676859375 2245441107962458468 2147483648 1711494872612426758 v} :=
  ⟨1, certify 3698160658676859375 2245441107962458468 2147483648 1711494872612426758 1 (by decide +kernel)⟩

private def data251_15_s7 : {v : ℕ // Piece 3698160658676859375 1711494872612426758 337985817 392849552165539451 v} :=
  ⟨1, certify 3698160658676859375 1711494872612426758 337985817 392849552165539451 1 (by decide +kernel)⟩

private def data251_15 : Record := (3698160658676859375, 1394025591832728553, 15370371353, 392849552165539451, 0)

private def data251_15_cert : {o : Record // Valid o} :=
  ⟨data251_15, finish data251_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_15_s0.property data251_15_s1.property) data251_15_s2.property) data251_15_s3.property) data251_15_s4.property) data251_15_s5.property) data251_15_s6.property) data251_15_s7.property) (by decide +kernel)⟩

private def data251_16_s0 : {v : ℕ // Piece 3698160658676859375 590075473108549851 2147483648 2231077689791151381 v} :=
  ⟨1, certify 3698160658676859375 590075473108549851 2147483648 2231077689791151381 1 (by decide +kernel)⟩

private def data251_16_s1 : {v : ℕ // Piece 3698160658676859375 2231077689791151381 2147483648 1386491574638697561 v} :=
  ⟨1, certify 3698160658676859375 2231077689791151381 2147483648 1386491574638697561 1 (by decide +kernel)⟩

private def data251_16_s2 : {v : ℕ // Piece 3698160658676859375 1386491574638697561 2147483648 1638429749876615391 v} :=
  ⟨1, certify 3698160658676859375 1386491574638697561 2147483648 1638429749876615391 1 (by decide +kernel)⟩

private def data251_16_s3 : {v : ℕ // Piece 3698160658676859375 1638429749876615391 2147483648 1562832075855173121 v} :=
  ⟨0, certify 3698160658676859375 1638429749876615391 2147483648 1562832075855173121 0 (by decide +kernel)⟩

private def data251_16_s4 : {v : ℕ // Piece 3698160658676859375 1562832075855173121 2147483648 3094876331627342751 v} :=
  ⟨0, certify 3698160658676859375 1562832075855173121 2147483648 3094876331627342751 0 (by decide +kernel)⟩

private def data251_16_s5 : {v : ℕ // Piece 3698160658676859375 3094876331627342751 2147483648 1407204780859850031 v} :=
  ⟨0, certify 3698160658676859375 3094876331627342751 2147483648 1407204780859850031 0 (by decide +kernel)⟩

private def data251_16_s6 : {v : ℕ // Piece 3698160658676859375 1407204780859850031 2147483648 2244786469825146336 v} :=
  ⟨0, certify 3698160658676859375 1407204780859850031 2147483648 2244786469825146336 0 (by decide +kernel)⟩

private def data251_16_s7 : {v : ℕ // Piece 3698160658676859375 2244786469825146336 337985817 1545480041867442567 v} :=
  ⟨1, certify 3698160658676859375 2244786469825146336 337985817 1545480041867442567 1 (by decide +kernel)⟩

private def data251_16 : Record := (3698160658676859375, 590075473108549851, 15370371353, 1545480041867442567, 0)

private def data251_16_cert : {o : Record // Valid o} :=
  ⟨data251_16, finish data251_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_16_s0.property data251_16_s1.property) data251_16_s2.property) data251_16_s3.property) data251_16_s4.property) data251_16_s5.property) data251_16_s6.property) data251_16_s7.property) (by decide +kernel)⟩

private def data251_17_s0 : {v : ℕ // Piece 3698160658676859375 3390015099331071657 2147483648 2425872960869663367 v} :=
  ⟨0, certify 3698160658676859375 3390015099331071657 2147483648 2425872960869663367 0 (by decide +kernel)⟩

private def data251_17_s1 : {v : ℕ // Piece 3698160658676859375 2425872960869663367 2147483648 3321566943440266377 v} :=
  ⟨1, certify 3698160658676859375 2425872960869663367 2147483648 3321566943440266377 1 (by decide +kernel)⟩

private def data251_17_s2 : {v : ℕ // Piece 3698160658676859375 3321566943440266377 2147483648 1120872053009347812 v} :=
  ⟨0, certify 3698160658676859375 3321566943440266377 2147483648 1120872053009347812 0 (by decide +kernel)⟩

private def data251_17_s3 : {v : ℕ // Piece 3698160658676859375 1120872053009347812 2147483648 1564117891249341672 v} :=
  ⟨1, certify 3698160658676859375 1120872053009347812 2147483648 1564117891249341672 1 (by decide +kernel)⟩

private def data251_17_s4 : {v : ℕ // Piece 3698160658676859375 1564117891249341672 2147483648 1755732869803092582 v} :=
  ⟨0, certify 3698160658676859375 1564117891249341672 2147483648 1755732869803092582 0 (by decide +kernel)⟩

private def data251_17_s5 : {v : ℕ // Piece 3698160658676859375 1755732869803092582 2147483648 3299874313130252667 v} :=
  ⟨0, certify 3698160658676859375 1755732869803092582 2147483648 3299874313130252667 0 (by decide +kernel)⟩

private def data251_17_s6 : {v : ℕ // Piece 3698160658676859375 3299874313130252667 2147483648 894828995167506552 v} :=
  ⟨1, certify 3698160658676859375 3299874313130252667 2147483648 894828995167506552 1 (by decide +kernel)⟩

private def data251_17_s7 : {v : ℕ // Piece 3698160658676859375 894828995167506552 337985817 2916520839817810119 v} :=
  ⟨0, certify 3698160658676859375 894828995167506552 337985817 2916520839817810119 0 (by decide +kernel)⟩

private def data251_17 : Record := (3698160658676859375, 3390015099331071657, 15370371353, 2916520839817810119, 1)

private def data251_17_cert : {o : Record // Valid o} :=
  ⟨data251_17, finish data251_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_17_s0.property data251_17_s1.property) data251_17_s2.property) data251_17_s3.property) data251_17_s4.property) data251_17_s5.property) data251_17_s6.property) data251_17_s7.property) (by decide +kernel)⟩

private def data251_18_s0 : {v : ℕ // Piece 3698160658676859375 992995590727443924 2147483648 2724395423275227519 v} :=
  ⟨1, certify 3698160658676859375 992995590727443924 2147483648 2724395423275227519 1 (by decide +kernel)⟩

private def data251_18_s1 : {v : ℕ // Piece 3698160658676859375 2724395423275227519 2147483648 3665366710031917089 v} :=
  ⟨1, certify 3698160658676859375 2724395423275227519 2147483648 3665366710031917089 1 (by decide +kernel)⟩

private def data251_18_s2 : {v : ℕ // Piece 3698160658676859375 3665366710031917089 2147483648 3530523187539213759 v} :=
  ⟨0, certify 3698160658676859375 3665366710031917089 2147483648 3530523187539213759 0 (by decide +kernel)⟩

private def data251_18_s3 : {v : ℕ // Piece 3698160658676859375 3530523187539213759 2147483648 1784728139356055529 v} :=
  ⟨0, certify 3698160658676859375 3530523187539213759 2147483648 1784728139356055529 0 (by decide +kernel)⟩

private def data251_18_s4 : {v : ℕ // Piece 3698160658676859375 1784728139356055529 2147483648 1046449906307801649 v} :=
  ⟨0, certify 3698160658676859375 1784728139356055529 2147483648 1046449906307801649 0 (by decide +kernel)⟩

private def data251_18_s5 : {v : ℕ // Piece 3698160658676859375 1046449906307801649 2147483648 2778791050840541994 v} :=
  ⟨1, certify 3698160658676859375 1046449906307801649 2147483648 2778791050840541994 1 (by decide +kernel)⟩

private def data251_18_s6 : {v : ℕ // Piece 3698160658676859375 2778791050840541994 2147483648 1088102293925484564 v} :=
  ⟨0, certify 3698160658676859375 2778791050840541994 2147483648 1088102293925484564 0 (by decide +kernel)⟩

private def data251_18_s7 : {v : ℕ // Piece 3698160658676859375 1088102293925484564 337985817 1416252865073313483 v} :=
  ⟨1, certify 3698160658676859375 1088102293925484564 337985817 1416252865073313483 1 (by decide +kernel)⟩

private def data251_18 : Record := (3698160658676859375, 992995590727443924, 15370371353, 1416252865073313483, 0)

private def data251_18_cert : {o : Record // Valid o} :=
  ⟨data251_18, finish data251_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_18_s0.property data251_18_s1.property) data251_18_s2.property) data251_18_s3.property) data251_18_s4.property) data251_18_s5.property) data251_18_s6.property) data251_18_s7.property) (by decide +kernel)⟩

private def data251_19_s0 : {v : ℕ // Piece 3698160658676859375 209581989717432393 2147483648 3397471890226371558 v} :=
  ⟨0, certify 3698160658676859375 209581989717432393 2147483648 3397471890226371558 0 (by decide +kernel)⟩

private def data251_19_s1 : {v : ℕ // Piece 3698160658676859375 3397471890226371558 2147483648 24751414896303798 v} :=
  ⟨0, certify 3698160658676859375 3397471890226371558 2147483648 24751414896303798 0 (by decide +kernel)⟩

private def data251_19_s2 : {v : ℕ // Piece 3698160658676859375 24751414896303798 2147483648 453700000509705738 v} :=
  ⟨0, certify 3698160658676859375 24751414896303798 2147483648 453700000509705738 0 (by decide +kernel)⟩

private def data251_19_s3 : {v : ℕ // Piece 3698160658676859375 453700000509705738 2147483648 3023700854478149628 v} :=
  ⟨0, certify 3698160658676859375 453700000509705738 2147483648 3023700854478149628 0 (by decide +kernel)⟩

private def data251_19_s4 : {v : ℕ // Piece 3698160658676859375 3023700854478149628 2147483648 3606375080760297093 v} :=
  ⟨0, certify 3698160658676859375 3023700854478149628 2147483648 3606375080760297093 0 (by decide +kernel)⟩

private def data251_19_s5 : {v : ℕ // Piece 3698160658676859375 3606375080760297093 2147483648 876450482904955383 v} :=
  ⟨1, certify 3698160658676859375 3606375080760297093 2147483648 876450482904955383 1 (by decide +kernel)⟩

private def data251_19_s6 : {v : ℕ // Piece 3698160658676859375 876450482904955383 2147483648 638750257816352373 v} :=
  ⟨1, certify 3698160658676859375 876450482904955383 2147483648 638750257816352373 1 (by decide +kernel)⟩

private def data251_19_s7 : {v : ℕ // Piece 3698160658676859375 638750257816352373 337985817 2511535685662523106 v} :=
  ⟨1, certify 3698160658676859375 638750257816352373 337985817 2511535685662523106 1 (by decide +kernel)⟩

private def data251_19 : Record := (3698160658676859375, 209581989717432393, 15370371353, 2511535685662523106, 1)

private def data251_19_cert : {o : Record // Valid o} :=
  ⟨data251_19, finish data251_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_19_s0.property data251_19_s1.property) data251_19_s2.property) data251_19_s3.property) data251_19_s4.property) data251_19_s5.property) data251_19_s6.property) data251_19_s7.property) (by decide +kernel)⟩

private def data251_20_s0 : {v : ℕ // Piece 3698160658676859375 1192531646968353225 2147483648 375577380680284350 v} :=
  ⟨0, certify 3698160658676859375 1192531646968353225 2147483648 375577380680284350 0 (by decide +kernel)⟩

private def data251_20_s1 : {v : ℕ // Piece 3698160658676859375 375577380680284350 2147483648 1908516272881430475 v} :=
  ⟨0, certify 3698160658676859375 375577380680284350 2147483648 1908516272881430475 0 (by decide +kernel)⟩

private def data251_20_s2 : {v : ℕ // Piece 3698160658676859375 1908516272881430475 2147483648 637829801433038475 v} :=
  ⟨0, certify 3698160658676859375 1908516272881430475 2147483648 637829801433038475 0 (by decide +kernel)⟩

private def data251_20_s3 : {v : ℕ // Piece 3698160658676859375 637829801433038475 2147483648 2191371587221792725 v} :=
  ⟨0, certify 3698160658676859375 637829801433038475 2147483648 2191371587221792725 0 (by decide +kernel)⟩

private def data251_20_s4 : {v : ℕ // Piece 3698160658676859375 2191371587221792725 2147483648 1905204727793408850 v} :=
  ⟨0, certify 3698160658676859375 2191371587221792725 2147483648 1905204727793408850 0 (by decide +kernel)⟩

private def data251_20_s5 : {v : ℕ // Piece 3698160658676859375 1905204727793408850 2147483648 3671378990851024350 v} :=
  ⟨1, certify 3698160658676859375 1905204727793408850 2147483648 3671378990851024350 1 (by decide +kernel)⟩

private def data251_20_s6 : {v : ℕ // Piece 3698160658676859375 3671378990851024350 2147483648 3302237757403651725 v} :=
  ⟨0, certify 3698160658676859375 3671378990851024350 2147483648 3302237757403651725 0 (by decide +kernel)⟩

private def data251_20_s7 : {v : ℕ // Piece 3698160658676859375 3302237757403651725 337985817 2426683011431046075 v} :=
  ⟨0, certify 3698160658676859375 3302237757403651725 337985817 2426683011431046075 0 (by decide +kernel)⟩

private def data251_20 : Record := (3698160658676859375, 1192531646968353225, 15370371353, 2426683011431046075, 1)

private def data251_20_cert : {o : Record // Valid o} :=
  ⟨data251_20, finish data251_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_20_s0.property data251_20_s1.property) data251_20_s2.property) data251_20_s3.property) data251_20_s4.property) data251_20_s5.property) data251_20_s6.property) data251_20_s7.property) (by decide +kernel)⟩

private def data251_21_s0 : {v : ℕ // Piece 3698160658676859375 3598581904924442625 2147483648 3609800583336612000 v} :=
  ⟨0, certify 3698160658676859375 3598581904924442625 2147483648 3609800583336612000 0 (by decide +kernel)⟩

private def data251_21_s1 : {v : ℕ // Piece 3698160658676859375 3609800583336612000 2147483648 1871564699422112625 v} :=
  ⟨0, certify 3698160658676859375 3609800583336612000 2147483648 1871564699422112625 0 (by decide +kernel)⟩

private def data251_21_s2 : {v : ℕ // Piece 3698160658676859375 1871564699422112625 2147483648 1048586945714335125 v} :=
  ⟨1, certify 3698160658676859375 1871564699422112625 2147483648 1048586945714335125 1 (by decide +kernel)⟩

private def data251_21_s3 : {v : ℕ // Piece 3698160658676859375 1048586945714335125 2147483648 16386101699404500 v} :=
  ⟨0, certify 3698160658676859375 1048586945714335125 2147483648 16386101699404500 0 (by decide +kernel)⟩

private def data251_21_s4 : {v : ℕ // Piece 3698160658676859375 16386101699404500 2147483648 486091512636242625 v} :=
  ⟨0, certify 3698160658676859375 16386101699404500 2147483648 486091512636242625 0 (by decide +kernel)⟩

private def data251_21_s5 : {v : ℕ // Piece 3698160658676859375 486091512636242625 2147483648 1550894627165365125 v} :=
  ⟨0, certify 3698160658676859375 486091512636242625 2147483648 1550894627165365125 0 (by decide +kernel)⟩

private def data251_21_s6 : {v : ℕ // Piece 3698160658676859375 1550894627165365125 2147483648 2164985526706553250 v} :=
  ⟨0, certify 3698160658676859375 1550894627165365125 2147483648 2164985526706553250 0 (by decide +kernel)⟩

private def data251_21_s7 : {v : ℕ // Piece 3698160658676859375 2164985526706553250 337985817 808105502531990250 v} :=
  ⟨0, certify 3698160658676859375 2164985526706553250 337985817 808105502531990250 0 (by decide +kernel)⟩

private def data251_21 : Record := (3698160658676859375, 3598581904924442625, 15370371353, 808105502531990250, 1)

private def data251_21_cert : {o : Record // Valid o} :=
  ⟨data251_21, finish data251_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_21_s0.property data251_21_s1.property) data251_21_s2.property) data251_21_s3.property) data251_21_s4.property) data251_21_s5.property) data251_21_s6.property) data251_21_s7.property) (by decide +kernel)⟩

private def data251_22_s0 : {v : ℕ // Piece 3698160658676859375 1463600456192778750 2147483648 1742947752787250625 v} :=
  ⟨1, certify 3698160658676859375 1463600456192778750 2147483648 1742947752787250625 1 (by decide +kernel)⟩

private def data251_22_s1 : {v : ℕ // Piece 3698160658676859375 1742947752787250625 2147483648 1019014988830925625 v} :=
  ⟨0, certify 3698160658676859375 1742947752787250625 2147483648 1019014988830925625 0 (by decide +kernel)⟩

private def data251_22_s2 : {v : ℕ // Piece 3698160658676859375 1019014988830925625 2147483648 109428958085225625 v} :=
  ⟨0, certify 3698160658676859375 1019014988830925625 2147483648 109428958085225625 0 (by decide +kernel)⟩

private def data251_22_s3 : {v : ℕ // Piece 3698160658676859375 109428958085225625 2147483648 1974361675427150625 v} :=
  ⟨1, certify 3698160658676859375 109428958085225625 2147483648 1974361675427150625 1 (by decide +kernel)⟩

private def data251_22_s4 : {v : ℕ // Piece 3698160658676859375 1974361675427150625 2147483648 1877431394687310000 v} :=
  ⟨0, certify 3698160658676859375 1974361675427150625 2147483648 1877431394687310000 0 (by decide +kernel)⟩

private def data251_22_s5 : {v : ℕ // Piece 3698160658676859375 1877431394687310000 2147483648 1122480332195000625 v} :=
  ⟨0, certify 3698160658676859375 1877431394687310000 2147483648 1122480332195000625 0 (by decide +kernel)⟩

private def data251_22_s6 : {v : ℕ // Piece 3698160658676859375 1122480332195000625 2147483648 243988687389706875 v} :=
  ⟨0, certify 3698160658676859375 1122480332195000625 2147483648 243988687389706875 0 (by decide +kernel)⟩

private def data251_22_s7 : {v : ℕ // Piece 3698160658676859375 243988687389706875 337985817 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 243988687389706875 337985817 1682138752218973125 1 (by decide +kernel)⟩

private def data251_22 : Record := (3698160658676859375, 1463600456192778750, 15370371353, 1682138752218973125, 1)

private def data251_22_cert : {o : Record // Valid o} :=
  ⟨data251_22, finish data251_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_22_s0.property data251_22_s1.property) data251_22_s2.property) data251_22_s3.property) data251_22_s4.property) data251_22_s5.property) data251_22_s6.property) data251_22_s7.property) (by decide +kernel)⟩

private def data251_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data251_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data251_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data251_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data251_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 2147483648 443779279041223125 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 2147483648 443779279041223125 1 (by decide +kernel)⟩

private def data251_23_s5 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data251_23_s6 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data251_23_s7 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 337985817 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 337985817 147926426347074375 0 (by decide +kernel)⟩

private def data251_23 : Record := (3698160658676859375, 443779279041223125, 15370371353, 147926426347074375, 0)

private def data251_23_cert : {o : Record // Valid o} :=
  ⟨data251_23, finish data251_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data251_23_s0.property data251_23_s1.property) data251_23_s2.property) data251_23_s3.property) data251_23_s4.property) data251_23_s5.property) data251_23_s6.property) data251_23_s7.property) (by decide +kernel)⟩


private def runs251 : List Record := [data251_0, data251_1, data251_2, data251_3, data251_4, data251_5, data251_6, data251_7, data251_8, data251_9, data251_10, data251_11, data251_12, data251_13, data251_14, data251_15, data251_16, data251_17, data251_18, data251_19, data251_20, data251_21, data251_22, data251_23]

private lemma cert251 : ∀ o ∈ runs251, Valid o :=
  valid_cons (o := data251_0) data251_0_cert.property (
    valid_cons (o := data251_1) data251_1_cert.property (
    valid_cons (o := data251_2) data251_2_cert.property (
    valid_cons (o := data251_3) data251_3_cert.property (
    valid_cons (o := data251_4) data251_4_cert.property (
    valid_cons (o := data251_5) data251_5_cert.property (
    valid_cons (o := data251_6) data251_6_cert.property (
    valid_cons (o := data251_7) data251_7_cert.property (
    valid_cons (o := data251_8) data251_8_cert.property (
    valid_cons (o := data251_9) data251_9_cert.property (
    valid_cons (o := data251_10) data251_10_cert.property (
    valid_cons (o := data251_11) data251_11_cert.property (
    valid_cons (o := data251_12) data251_12_cert.property (
    valid_cons (o := data251_13) data251_13_cert.property (
    valid_cons (o := data251_14) data251_14_cert.property (
    valid_cons (o := data251_15) data251_15_cert.property (
    valid_cons (o := data251_16) data251_16_cert.property (
    valid_cons (o := data251_17) data251_17_cert.property (
    valid_cons (o := data251_18) data251_18_cert.property (
    valid_cons (o := data251_19) data251_19_cert.property (
    valid_cons (o := data251_20) data251_20_cert.property (
    valid_cons (o := data251_21) data251_21_cert.property (
    valid_cons (o := data251_22) data251_22_cert.property (
    valid_cons (o := data251_23) data251_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row251 : Covered 251 :=
  col25 251 (by decide) runs251 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert251 (by decide +kernel)

private def data260_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data260_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 0 (by decide +kernel)⟩

private def data260_0_s2 : {v : ℕ // Piece 1298054391195577640625 74865356524638044836 2147483648 1128055600950989796541 v} :=
  ⟨1, certify 1298054391195577640625 74865356524638044836 2147483648 1128055600950989796541 1 (by decide +kernel)⟩

private def data260_0_s3 : {v : ℕ // Piece 1298054391195577640625 1128055600950989796541 2147483648 653633508272954235646 v} :=
  ⟨1, certify 1298054391195577640625 1128055600950989796541 2147483648 653633508272954235646 1 (by decide +kernel)⟩

private def data260_0_s4 : {v : ℕ // Piece 1298054391195577640625 653633508272954235646 2147483648 747588956495691524776 v} :=
  ⟨0, certify 1298054391195577640625 653633508272954235646 2147483648 747588956495691524776 0 (by decide +kernel)⟩

private def data260_0_s5 : {v : ℕ // Piece 1298054391195577640625 747588956495691524776 2147483648 332657597915583017806 v} :=
  ⟨1, certify 1298054391195577640625 747588956495691524776 2147483648 332657597915583017806 1 (by decide +kernel)⟩

private def data260_0_s6 : {v : ℕ // Piece 1298054391195577640625 332657597915583017806 2147483648 326601774281450341111 v} :=
  ⟨1, certify 1298054391195577640625 332657597915583017806 2147483648 326601774281450341111 1 (by decide +kernel)⟩

private def data260_0_s7 : {v : ℕ // Piece 1298054391195577640625 326601774281450341111 889109817 105315991305737399492 v} :=
  ⟨1, certify 1298054391195577640625 326601774281450341111 889109817 105315991305737399492 1 (by decide +kernel)⟩

private def data260_0 : Record := (1298054391195577640625, 1, 15921495353, 105315991305737399492, 1)

private def data260_0_cert : {o : Record // Valid o} :=
  ⟨data260_0, finish data260_0 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_0_s0.property data260_0_s1.property) data260_0_s2.property) data260_0_s3.property) data260_0_s4.property) data260_0_s5.property) data260_0_s6.property) data260_0_s7.property) (by decide +kernel)⟩

private def data260_1_s0 : {v : ℕ // Piece 1298054391195577640625 978432377844532910981 2147483648 1079063001334122673286 v} :=
  ⟨1, certify 1298054391195577640625 978432377844532910981 2147483648 1079063001334122673286 1 (by decide +kernel)⟩

private def data260_1_s1 : {v : ℕ // Piece 1298054391195577640625 1079063001334122673286 2147483648 292788306745119650366 v} :=
  ⟨0, certify 1298054391195577640625 1079063001334122673286 2147483648 292788306745119650366 0 (by decide +kernel)⟩

private def data260_1_s2 : {v : ℕ // Piece 1298054391195577640625 292788306745119650366 2147483648 344310491756470779221 v} :=
  ⟨0, certify 1298054391195577640625 292788306745119650366 2147483648 344310491756470779221 0 (by decide +kernel)⟩

private def data260_1_s3 : {v : ℕ // Piece 1298054391195577640625 344310491756470779221 2147483648 929883319100377825601 v} :=
  ⟨0, certify 1298054391195577640625 344310491756470779221 2147483648 929883319100377825601 0 (by decide +kernel)⟩

private def data260_1_s4 : {v : ℕ // Piece 1298054391195577640625 929883319100377825601 2147483648 535054539490331215256 v} :=
  ⟨1, certify 1298054391195577640625 929883319100377825601 2147483648 535054539490331215256 1 (by decide +kernel)⟩

private def data260_1_s5 : {v : ℕ // Piece 1298054391195577640625 535054539490331215256 2147483648 621425363775936599561 v} :=
  ⟨0, certify 1298054391195577640625 535054539490331215256 2147483648 621425363775936599561 0 (by decide +kernel)⟩

private def data260_1_s6 : {v : ℕ // Piece 1298054391195577640625 621425363775936599561 2147483648 1106553400679737233641 v} :=
  ⟨0, certify 1298054391195577640625 621425363775936599561 2147483648 1106553400679737233641 0 (by decide +kernel)⟩

private def data260_1_s7 : {v : ℕ // Piece 1298054391195577640625 1106553400679737233641 889109817 451934896655201309152 v} :=
  ⟨0, certify 1298054391195577640625 1106553400679737233641 889109817 451934896655201309152 0 (by decide +kernel)⟩

private def data260_1 : Record := (1298054391195577640625, 978432377844532910981, 15921495353, 451934896655201309152, 0)

private def data260_1_cert : {o : Record // Valid o} :=
  ⟨data260_1, finish data260_1 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_1_s0.property data260_1_s1.property) data260_1_s2.property) data260_1_s3.property) data260_1_s4.property) data260_1_s5.property) data260_1_s6.property) data260_1_s7.property) (by decide +kernel)⟩

private def data260_2_s0 : {v : ℕ // Piece 1298054391195577640625 806849277780464742067 2147483648 1142105465171589093577 v} :=
  ⟨0, certify 1298054391195577640625 806849277780464742067 2147483648 1142105465171589093577 0 (by decide +kernel)⟩

private def data260_2_s1 : {v : ℕ // Piece 1298054391195577640625 1142105465171589093577 2147483648 854934616823822612887 v} :=
  ⟨0, certify 1298054391195577640625 1142105465171589093577 2147483648 854934616823822612887 0 (by decide +kernel)⟩

private def data260_2_s2 : {v : ℕ // Piece 1298054391195577640625 854934616823822612887 2147483648 757092234445586883997 v} :=
  ⟨1, certify 1298054391195577640625 854934616823822612887 2147483648 757092234445586883997 1 (by decide +kernel)⟩

private def data260_2_s3 : {v : ℕ // Piece 1298054391195577640625 757092234445586883997 2147483648 1131145884638502510907 v} :=
  ⟨1, certify 1298054391195577640625 757092234445586883997 2147483648 1131145884638502510907 1 (by decide +kernel)⟩

private def data260_2_s4 : {v : ℕ // Piece 1298054391195577640625 1131145884638502510907 2147483648 801420975029829280117 v} :=
  ⟨0, certify 1298054391195577640625 1131145884638502510907 2147483648 801420975029829280117 0 (by decide +kernel)⟩

private def data260_2_s5 : {v : ℕ // Piece 1298054391195577640625 801420975029829280117 2147483648 345923306046509495002 v} :=
  ⟨1, certify 1298054391195577640625 801420975029829280117 2147483648 345923306046509495002 1 (by decide +kernel)⟩

private def data260_2_s6 : {v : ℕ // Piece 1298054391195577640625 345923306046509495002 2147483648 340803858056706716437 v} :=
  ⟨0, certify 1298054391195577640625 345923306046509495002 2147483648 340803858056706716437 0 (by decide +kernel)⟩

private def data260_2_s7 : {v : ℕ // Piece 1298054391195577640625 340803858056706716437 889109817 1264729906095070158089 v} :=
  ⟨1, certify 1298054391195577640625 340803858056706716437 889109817 1264729906095070158089 1 (by decide +kernel)⟩

private def data260_2 : Record := (1298054391195577640625, 806849277780464742067, 15921495353, 1264729906095070158089, 0)

private def data260_2_cert : {o : Record // Valid o} :=
  ⟨data260_2, finish data260_2 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_2_s0.property data260_2_s1.property) data260_2_s2.property) data260_2_s3.property) data260_2_s4.property) data260_2_s5.property) data260_2_s6.property) data260_2_s7.property) (by decide +kernel)⟩

private def data260_3_s0 : {v : ℕ // Piece 1298054391195577640625 792003128349323680694 2147483648 300499317781394046764 v} :=
  ⟨1, certify 1298054391195577640625 792003128349323680694 2147483648 300499317781394046764 1 (by decide +kernel)⟩

private def data260_3_s1 : {v : ℕ // Piece 1298054391195577640625 300499317781394046764 2147483648 191156932762865549309 v} :=
  ⟨1, certify 1298054391195577640625 300499317781394046764 2147483648 191156932762865549309 1 (by decide +kernel)⟩

private def data260_3_s2 : {v : ℕ // Piece 1298054391195577640625 191156932762865549309 2147483648 605887153965790007579 v} :=
  ⟨0, certify 1298054391195577640625 191156932762865549309 2147483648 605887153965790007579 0 (by decide +kernel)⟩

private def data260_3_s3 : {v : ℕ // Piece 1298054391195577640625 605887153965790007579 2147483648 275130806847414677699 v} :=
  ⟨1, certify 1298054391195577640625 605887153965790007579 2147483648 275130806847414677699 1 (by decide +kernel)⟩

private def data260_3_s4 : {v : ℕ // Piece 1298054391195577640625 275130806847414677699 2147483648 443139132840492780794 v} :=
  ⟨1, certify 1298054391195577640625 275130806847414677699 2147483648 443139132840492780794 1 (by decide +kernel)⟩

private def data260_3_s5 : {v : ℕ // Piece 1298054391195577640625 443139132840492780794 2147483648 216622122502272890489 v} :=
  ⟨0, certify 1298054391195577640625 443139132840492780794 2147483648 216622122502272890489 0 (by decide +kernel)⟩

private def data260_3_s6 : {v : ℕ // Piece 1298054391195577640625 216622122502272890489 2147483648 165237934300876101659 v} :=
  ⟨0, certify 1298054391195577640625 216622122502272890489 2147483648 165237934300876101659 0 (by decide +kernel)⟩

private def data260_3_s7 : {v : ℕ // Piece 1298054391195577640625 165237934300876101659 889109817 982409166090523369948 v} :=
  ⟨0, certify 1298054391195577640625 165237934300876101659 889109817 982409166090523369948 0 (by decide +kernel)⟩

private def data260_3 : Record := (1298054391195577640625, 792003128349323680694, 15921495353, 982409166090523369948, 0)

private def data260_3_cert : {o : Record // Valid o} :=
  ⟨data260_3, finish data260_3 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_3_s0.property data260_3_s1.property) data260_3_s2.property) data260_3_s3.property) data260_3_s4.property) data260_3_s5.property) data260_3_s6.property) data260_3_s7.property) (by decide +kernel)⟩

private def data260_4_s0 : {v : ℕ // Piece 1298054391195577640625 224478797771138065528 2147483648 708860812954361793118 v} :=
  ⟨0, certify 1298054391195577640625 224478797771138065528 2147483648 708860812954361793118 0 (by decide +kernel)⟩

private def data260_4_s1 : {v : ℕ // Piece 1298054391195577640625 708860812954361793118 2147483648 640313887211752279033 v} :=
  ⟨1, certify 1298054391195577640625 708860812954361793118 2147483648 640313887211752279033 1 (by decide +kernel)⟩

private def data260_4_s2 : {v : ℕ // Piece 1298054391195577640625 640313887211752279033 2147483648 1099453498567479660523 v} :=
  ⟨1, certify 1298054391195577640625 640313887211752279033 2147483648 1099453498567479660523 1 (by decide +kernel)⟩

private def data260_4_s3 : {v : ℕ // Piece 1298054391195577640625 1099453498567479660523 2147483648 810001971983227957963 v} :=
  ⟨1, certify 1298054391195577640625 1099453498567479660523 2147483648 810001971983227957963 1 (by decide +kernel)⟩

private def data260_4_s4 : {v : ℕ // Piece 1298054391195577640625 810001971983227957963 2147483648 53136222077336209228 v} :=
  ⟨0, certify 1298054391195577640625 810001971983227957963 2147483648 53136222077336209228 0 (by decide +kernel)⟩

private def data260_4_s5 : {v : ℕ // Piece 1298054391195577640625 53136222077336209228 2147483648 455010361564158572818 v} :=
  ⟨0, certify 1298054391195577640625 53136222077336209228 2147483648 455010361564158572818 0 (by decide +kernel)⟩

private def data260_4_s6 : {v : ℕ // Piece 1298054391195577640625 455010361564158572818 2147483648 1037151950365236352858 v} :=
  ⟨0, certify 1298054391195577640625 455010361564158572818 2147483648 1037151950365236352858 0 (by decide +kernel)⟩

private def data260_4_s7 : {v : ℕ // Piece 1298054391195577640625 1037151950365236352858 889109817 633989529971303380526 v} :=
  ⟨0, certify 1298054391195577640625 1037151950365236352858 889109817 633989529971303380526 0 (by decide +kernel)⟩

private def data260_4 : Record := (1298054391195577640625, 224478797771138065528, 15921495353, 633989529971303380526, 1)

private def data260_4_cert : {o : Record // Valid o} :=
  ⟨data260_4, finish data260_4 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_4_s0.property data260_4_s1.property) data260_4_s2.property) data260_4_s3.property) data260_4_s4.property) data260_4_s5.property) data260_4_s6.property) data260_4_s7.property) (by decide +kernel)⟩

private def data260_5_s0 : {v : ℕ // Piece 1298054391195577640625 809008097015894366801 2147483648 758457390431136270581 v} :=
  ⟨0, certify 1298054391195577640625 809008097015894366801 2147483648 758457390431136270581 0 (by decide +kernel)⟩

private def data260_5_s1 : {v : ℕ // Piece 1298054391195577640625 758457390431136270581 2147483648 1064285667554549264636 v} :=
  ⟨0, certify 1298054391195577640625 758457390431136270581 2147483648 1064285667554549264636 0 (by decide +kernel)⟩

private def data260_5_s2 : {v : ℕ // Piece 1298054391195577640625 1064285667554549264636 2147483648 933504195604573644716 v} :=
  ⟨1, certify 1298054391195577640625 1064285667554549264636 2147483648 933504195604573644716 1 (by decide +kernel)⟩

private def data260_5_s3 : {v : ℕ // Piece 1298054391195577640625 933504195604573644716 2147483648 770236144805783782196 v} :=
  ⟨0, certify 1298054391195577640625 933504195604573644716 2147483648 770236144805783782196 0 (by decide +kernel)⟩

private def data260_5_s4 : {v : ℕ // Piece 1298054391195577640625 770236144805783782196 2147483648 814061703882708705326 v} :=
  ⟨1, certify 1298054391195577640625 770236144805783782196 2147483648 814061703882708705326 1 (by decide +kernel)⟩

private def data260_5_s5 : {v : ℕ // Piece 1298054391195577640625 814061703882708705326 2147483648 1205487594784218664856 v} :=
  ⟨1, certify 1298054391195577640625 814061703882708705326 2147483648 1205487594784218664856 1 (by decide +kernel)⟩

private def data260_5_s6 : {v : ℕ // Piece 1298054391195577640625 1205487594784218664856 2147483648 1143494120442303527786 v} :=
  ⟨0, certify 1298054391195577640625 1205487594784218664856 2147483648 1143494120442303527786 0 (by decide +kernel)⟩

private def data260_5_s7 : {v : ℕ // Piece 1298054391195577640625 1143494120442303527786 889109817 954287119083804486967 v} :=
  ⟨0, certify 1298054391195577640625 1143494120442303527786 889109817 954287119083804486967 0 (by decide +kernel)⟩

private def data260_5 : Record := (1298054391195577640625, 809008097015894366801, 15921495353, 954287119083804486967, 1)

private def data260_5_cert : {o : Record // Valid o} :=
  ⟨data260_5, finish data260_5 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_5_s0.property data260_5_s1.property) data260_5_s2.property) data260_5_s3.property) data260_5_s4.property) data260_5_s5.property) data260_5_s6.property) data260_5_s7.property) (by decide +kernel)⟩

private def data260_6_s0 : {v : ℕ // Piece 1298054391195577640625 752917462672224010732 2147483648 1044929431747435771567 v} :=
  ⟨1, certify 1298054391195577640625 752917462672224010732 2147483648 1044929431747435771567 1 (by decide +kernel)⟩

private def data260_6_s1 : {v : ℕ // Piece 1298054391195577640625 1044929431747435771567 2147483648 835212616555655117452 v} :=
  ⟨1, certify 1298054391195577640625 1044929431747435771567 2147483648 835212616555655117452 1 (by decide +kernel)⟩

private def data260_6_s2 : {v : ℕ // Piece 1298054391195577640625 835212616555655117452 2147483648 265344383385710399887 v} :=
  ⟨0, certify 1298054391195577640625 835212616555655117452 2147483648 265344383385710399887 0 (by decide +kernel)⟩

private def data260_6_s3 : {v : ℕ // Piece 1298054391195577640625 265344383385710399887 2147483648 195301692014488765372 v} :=
  ⟨1, certify 1298054391195577640625 265344383385710399887 2147483648 195301692014488765372 1 (by decide +kernel)⟩

private def data260_6_s4 : {v : ℕ // Piece 1298054391195577640625 195301692014488765372 2147483648 676925957107095146032 v} :=
  ⟨1, certify 1298054391195577640625 195301692014488765372 2147483648 676925957107095146032 1 (by decide +kernel)⟩

private def data260_6_s5 : {v : ℕ // Piece 1298054391195577640625 676925957107095146032 2147483648 108955620633977140867 v} :=
  ⟨1, certify 1298054391195577640625 676925957107095146032 2147483648 108955620633977140867 1 (by decide +kernel)⟩

private def data260_6_s6 : {v : ℕ // Piece 1298054391195577640625 108955620633977140867 2147483648 372633923969112459502 v} :=
  ⟨1, certify 1298054391195577640625 108955620633977140867 2147483648 372633923969112459502 1 (by decide +kernel)⟩

private def data260_6_s7 : {v : ℕ // Piece 1298054391195577640625 372633923969112459502 889109817 818515654174074895019 v} :=
  ⟨1, certify 1298054391195577640625 372633923969112459502 889109817 818515654174074895019 1 (by decide +kernel)⟩

private def data260_6 : Record := (1298054391195577640625, 752917462672224010732, 15921495353, 818515654174074895019, 1)

private def data260_6_cert : {o : Record // Valid o} :=
  ⟨data260_6, finish data260_6 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_6_s0.property data260_6_s1.property) data260_6_s2.property) data260_6_s3.property) data260_6_s4.property) data260_6_s5.property) data260_6_s6.property) data260_6_s7.property) (by decide +kernel)⟩

private def data260_7_s0 : {v : ℕ // Piece 1298054391195577640625 1268090616306636699974 2147483648 273609053802792496319 v} :=
  ⟨1, certify 1298054391195577640625 1268090616306636699974 2147483648 273609053802792496319 1 (by decide +kernel)⟩

private def data260_7_s1 : {v : ℕ // Piece 1298054391195577640625 273609053802792496319 2147483648 544303564684684643639 v} :=
  ⟨1, certify 1298054391195577640625 273609053802792496319 2147483648 544303564684684643639 1 (by decide +kernel)⟩

private def data260_7_s2 : {v : ℕ // Piece 1298054391195577640625 544303564684684643639 2147483648 437591178364137505559 v} :=
  ⟨0, certify 1298054391195577640625 544303564684684643639 2147483648 437591178364137505559 0 (by decide +kernel)⟩

private def data260_7_s3 : {v : ℕ // Piece 1298054391195577640625 437591178364137505559 2147483648 809063224104727026329 v} :=
  ⟨1, certify 1298054391195577640625 437591178364137505559 2147483648 809063224104727026329 1 (by decide +kernel)⟩

private def data260_7_s4 : {v : ℕ // Piece 1298054391195577640625 809063224104727026329 2147483648 330010344298492165199 v} :=
  ⟨0, certify 1298054391195577640625 809063224104727026329 2147483648 330010344298492165199 0 (by decide +kernel)⟩

private def data260_7_s5 : {v : ℕ // Piece 1298054391195577640625 330010344298492165199 2147483648 322563262521926721419 v} :=
  ⟨0, certify 1298054391195577640625 330010344298492165199 2147483648 322563262521926721419 0 (by decide +kernel)⟩

private def data260_7_s6 : {v : ℕ // Piece 1298054391195577640625 322563262521926721419 2147483648 1000497228137539659239 v} :=
  ⟨1, certify 1298054391195577640625 322563262521926721419 2147483648 1000497228137539659239 1 (by decide +kernel)⟩

private def data260_7_s7 : {v : ℕ // Piece 1298054391195577640625 1000497228137539659239 889109817 893380953744016731958 v} :=
  ⟨0, certify 1298054391195577640625 1000497228137539659239 889109817 893380953744016731958 0 (by decide +kernel)⟩

private def data260_7 : Record := (1298054391195577640625, 1268090616306636699974, 15921495353, 893380953744016731958, 0)

private def data260_7_cert : {o : Record // Valid o} :=
  ⟨data260_7, finish data260_7 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_7_s0.property data260_7_s1.property) data260_7_s2.property) data260_7_s3.property) data260_7_s4.property) data260_7_s5.property) data260_7_s6.property) data260_7_s7.property) (by decide +kernel)⟩

private def data260_8_s0 : {v : ℕ // Piece 1298054391195577640625 862897104599816991253 2147483648 799938933941282699968 v} :=
  ⟨0, certify 1298054391195577640625 862897104599816991253 2147483648 799938933941282699968 0 (by decide +kernel)⟩

private def data260_8_s1 : {v : ℕ // Piece 1298054391195577640625 799938933941282699968 2147483648 482006820297697382008 v} :=
  ⟨0, certify 1298054391195577640625 799938933941282699968 2147483648 482006820297697382008 0 (by decide +kernel)⟩

private def data260_8_s2 : {v : ℕ // Piece 1298054391195577640625 482006820297697382008 2147483648 789027505508775562123 v} :=
  ⟨1, certify 1298054391195577640625 482006820297697382008 2147483648 789027505508775562123 1 (by decide +kernel)⟩

private def data260_8_s3 : {v : ℕ // Piece 1298054391195577640625 789027505508775562123 2147483648 146229180182022585688 v} :=
  ⟨1, certify 1298054391195577640625 789027505508775562123 2147483648 146229180182022585688 1 (by decide +kernel)⟩

private def data260_8_s4 : {v : ℕ // Piece 1298054391195577640625 146229180182022585688 2147483648 491167435138597565578 v} :=
  ⟨1, certify 1298054391195577640625 146229180182022585688 2147483648 491167435138597565578 1 (by decide +kernel)⟩

private def data260_8_s5 : {v : ℕ // Piece 1298054391195577640625 491167435138597565578 2147483648 855455367575149938418 v} :=
  ⟨0, certify 1298054391195577640625 491167435138597565578 2147483648 855455367575149938418 0 (by decide +kernel)⟩

private def data260_8_s6 : {v : ℕ // Piece 1298054391195577640625 855455367575149938418 2147483648 1019601572269048755208 v} :=
  ⟨0, certify 1298054391195577640625 855455367575149938418 2147483648 1019601572269048755208 0 (by decide +kernel)⟩

private def data260_8_s7 : {v : ℕ // Piece 1298054391195577640625 1019601572269048755208 889109817 278673537086655534101 v} :=
  ⟨1, certify 1298054391195577640625 1019601572269048755208 889109817 278673537086655534101 1 (by decide +kernel)⟩

private def data260_8 : Record := (1298054391195577640625, 862897104599816991253, 15921495353, 278673537086655534101, 0)

private def data260_8_cert : {o : Record // Valid o} :=
  ⟨data260_8, finish data260_8 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_8_s0.property data260_8_s1.property) data260_8_s2.property) data260_8_s3.property) data260_8_s4.property) data260_8_s5.property) data260_8_s6.property) data260_8_s7.property) (by decide +kernel)⟩

private def data260_9_s0 : {v : ℕ // Piece 1298054391195577640625 68342899153820959361 2147483648 494495314602694234316 v} :=
  ⟨0, certify 1298054391195577640625 68342899153820959361 2147483648 494495314602694234316 0 (by decide +kernel)⟩

private def data260_9_s1 : {v : ℕ // Piece 1298054391195577640625 494495314602694234316 2147483648 818227975053728612921 v} :=
  ⟨1, certify 1298054391195577640625 494495314602694234316 2147483648 818227975053728612921 1 (by decide +kernel)⟩

private def data260_9_s2 : {v : ℕ // Piece 1298054391195577640625 818227975053728612921 2147483648 96255626152402870301 v} :=
  ⟨1, certify 1298054391195577640625 818227975053728612921 2147483648 96255626152402870301 1 (by decide +kernel)⟩

private def data260_9_s3 : {v : ℕ // Piece 1298054391195577640625 96255626152402870301 2147483648 584728322921109347831 v} :=
  ⟨0, certify 1298054391195577640625 96255626152402870301 2147483648 584728322921109347831 0 (by decide +kernel)⟩

private def data260_9_s4 : {v : ℕ // Piece 1298054391195577640625 584728322921109347831 2147483648 461221888853950471886 v} :=
  ⟨1, certify 1298054391195577640625 584728322921109347831 2147483648 461221888853950471886 1 (by decide +kernel)⟩

private def data260_9_s5 : {v : ℕ // Piece 1298054391195577640625 461221888853950471886 2147483648 30604150421681381966 v} :=
  ⟨0, certify 1298054391195577640625 461221888853950471886 2147483648 30604150421681381966 0 (by decide +kernel)⟩

private def data260_9_s6 : {v : ℕ // Piece 1298054391195577640625 30604150421681381966 2147483648 773317940773440465071 v} :=
  ⟨0, certify 1298054391195577640625 30604150421681381966 2147483648 773317940773440465071 0 (by decide +kernel)⟩

private def data260_9_s7 : {v : ℕ // Piece 1298054391195577640625 773317940773440465071 889109817 111882478403852935237 v} :=
  ⟨1, certify 1298054391195577640625 773317940773440465071 889109817 111882478403852935237 1 (by decide +kernel)⟩

private def data260_9 : Record := (1298054391195577640625, 68342899153820959361, 15921495353, 111882478403852935237, 0)

private def data260_9_cert : {o : Record // Valid o} :=
  ⟨data260_9, finish data260_9 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_9_s0.property data260_9_s1.property) data260_9_s2.property) data260_9_s3.property) data260_9_s4.property) data260_9_s5.property) data260_9_s6.property) data260_9_s7.property) (by decide +kernel)⟩

private def data260_10_s0 : {v : ℕ // Piece 1298054391195577640625 1178797838097463545277 2147483648 84811656340673784337 v} :=
  ⟨1, certify 1298054391195577640625 1178797838097463545277 2147483648 84811656340673784337 1 (by decide +kernel)⟩

private def data260_10_s1 : {v : ℕ // Piece 1298054391195577640625 84811656340673784337 2147483648 1256242771361607914572 v} :=
  ⟨0, certify 1298054391195577640625 84811656340673784337 2147483648 1256242771361607914572 0 (by decide +kernel)⟩

private def data260_10_s2 : {v : ℕ // Piece 1298054391195577640625 1256242771361607914572 2147483648 1058671370520314205607 v} :=
  ⟨1, certify 1298054391195577640625 1256242771361607914572 2147483648 1058671370520314205607 1 (by decide +kernel)⟩

private def data260_10_s3 : {v : ℕ // Piece 1298054391195577640625 1058671370520314205607 2147483648 1081933641381187562692 v} :=
  ⟨1, certify 1298054391195577640625 1058671370520314205607 2147483648 1081933641381187562692 1 (by decide +kernel)⟩

private def data260_10_s4 : {v : ℕ // Piece 1298054391195577640625 1081933641381187562692 2147483648 894819455077621736077 v} :=
  ⟨1, certify 1298054391195577640625 1081933641381187562692 2147483648 894819455077621736077 1 (by decide +kernel)⟩

private def data260_10_s5 : {v : ℕ // Piece 1298054391195577640625 894819455077621736077 2147483648 317121181621208717887 v} :=
  ⟨1, certify 1298054391195577640625 894819455077621736077 2147483648 317121181621208717887 1 (by decide +kernel)⟩

private def data260_10_s6 : {v : ℕ // Piece 1298054391195577640625 317121181621208717887 2147483648 1196208786824322373372 v} :=
  ⟨0, certify 1298054391195577640625 317121181621208717887 2147483648 1196208786824322373372 0 (by decide +kernel)⟩

private def data260_10_s7 : {v : ℕ // Piece 1298054391195577640625 1196208786824322373372 889109817 29957318280391627409 v} :=
  ⟨0, certify 1298054391195577640625 1196208786824322373372 889109817 29957318280391627409 0 (by decide +kernel)⟩

private def data260_10 : Record := (1298054391195577640625, 1178797838097463545277, 15921495353, 29957318280391627409, 1)

private def data260_10_cert : {o : Record // Valid o} :=
  ⟨data260_10, finish data260_10 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_10_s0.property data260_10_s1.property) data260_10_s2.property) data260_10_s3.property) data260_10_s4.property) data260_10_s5.property) data260_10_s6.property) data260_10_s7.property) (by decide +kernel)⟩

private def data260_11_s0 : {v : ℕ // Piece 1298054391195577640625 145323627173262809789 2147483648 696976167900209931209 v} :=
  ⟨1, certify 1298054391195577640625 145323627173262809789 2147483648 696976167900209931209 1 (by decide +kernel)⟩

private def data260_11_s1 : {v : ℕ // Piece 1298054391195577640625 696976167900209931209 2147483648 1021463932981884762104 v} :=
  ⟨0, certify 1298054391195577640625 696976167900209931209 2147483648 1021463932981884762104 0 (by decide +kernel)⟩

private def data260_11_s2 : {v : ℕ // Piece 1298054391195577640625 1021463932981884762104 2147483648 1195838365328745014849 v} :=
  ⟨0, certify 1298054391195577640625 1021463932981884762104 2147483648 1195838365328745014849 0 (by decide +kernel)⟩

private def data260_11_s3 : {v : ℕ // Piece 1298054391195577640625 1195838365328745014849 2147483648 73698319707931148069 v} :=
  ⟨0, certify 1298054391195577640625 1195838365328745014849 2147483648 73698319707931148069 0 (by decide +kernel)⟩

private def data260_11_s4 : {v : ℕ // Piece 1298054391195577640625 73698319707931148069 2147483648 771503661371696066639 v} :=
  ⟨0, certify 1298054391195577640625 73698319707931148069 2147483648 771503661371696066639 0 (by decide +kernel)⟩

private def data260_11_s5 : {v : ℕ // Piece 1298054391195577640625 771503661371696066639 2147483648 919829464359391149809 v} :=
  ⟨1, certify 1298054391195577640625 771503661371696066639 2147483648 919829464359391149809 1 (by decide +kernel)⟩

private def data260_11_s6 : {v : ℕ // Piece 1298054391195577640625 919829464359391149809 2147483648 102064014823112388704 v} :=
  ⟨1, certify 1298054391195577640625 919829464359391149809 2147483648 102064014823112388704 1 (by decide +kernel)⟩

private def data260_11_s7 : {v : ℕ // Piece 1298054391195577640625 102064014823112388704 889109817 1172084460229272695938 v} :=
  ⟨0, certify 1298054391195577640625 102064014823112388704 889109817 1172084460229272695938 0 (by decide +kernel)⟩

private def data260_11 : Record := (1298054391195577640625, 145323627173262809789, 15921495353, 1172084460229272695938, 1)

private def data260_11_cert : {o : Record // Valid o} :=
  ⟨data260_11, finish data260_11 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_11_s0.property data260_11_s1.property) data260_11_s2.property) data260_11_s3.property) data260_11_s4.property) data260_11_s5.property) data260_11_s6.property) data260_11_s7.property) (by decide +kernel)⟩

private def data260_12_s0 : {v : ℕ // Piece 1298054391195577640625 14325324901719117688 2147483648 1207180982293309166953 v} :=
  ⟨0, certify 1298054391195577640625 14325324901719117688 2147483648 1207180982293309166953 0 (by decide +kernel)⟩

private def data260_12_s1 : {v : ℕ // Piece 1298054391195577640625 1207180982293309166953 2147483648 934250446357466002918 v} :=
  ⟨1, certify 1298054391195577640625 1207180982293309166953 2147483648 934250446357466002918 1 (by decide +kernel)⟩

private def data260_12_s2 : {v : ℕ // Piece 1298054391195577640625 934250446357466002918 2147483648 1208967172936933364083 v} :=
  ⟨0, certify 1298054391195577640625 934250446357466002918 2147483648 1208967172936933364083 0 (by decide +kernel)⟩

private def data260_12_s3 : {v : ℕ // Piece 1298054391195577640625 1208967172936933364083 2147483648 661630261172223550198 v} :=
  ⟨0, certify 1298054391195577640625 1208967172936933364083 2147483648 661630261172223550198 0 (by decide +kernel)⟩

private def data260_12_s4 : {v : ℕ // Piece 1298054391195577640625 661630261172223550198 2147483648 552389126710991634763 v} :=
  ⟨1, certify 1298054391195577640625 661630261172223550198 2147483648 552389126710991634763 1 (by decide +kernel)⟩

private def data260_12_s5 : {v : ℕ // Piece 1298054391195577640625 552389126710991634763 2147483648 398451128852003490028 v} :=
  ⟨0, certify 1298054391195577640625 552389126710991634763 2147483648 398451128852003490028 0 (by decide +kernel)⟩

private def data260_12_s6 : {v : ℕ // Piece 1298054391195577640625 398451128852003490028 2147483648 956319427133258030743 v} :=
  ⟨0, certify 1298054391195577640625 398451128852003490028 2147483648 956319427133258030743 0 (by decide +kernel)⟩

private def data260_12_s7 : {v : ℕ // Piece 1298054391195577640625 956319427133258030743 889109817 1200301710211807086371 v} :=
  ⟨0, certify 1298054391195577640625 956319427133258030743 889109817 1200301710211807086371 0 (by decide +kernel)⟩

private def data260_12 : Record := (1298054391195577640625, 14325324901719117688, 15921495353, 1200301710211807086371, 0)

private def data260_12_cert : {o : Record // Valid o} :=
  ⟨data260_12, finish data260_12 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_12_s0.property data260_12_s1.property) data260_12_s2.property) data260_12_s3.property) data260_12_s4.property) data260_12_s5.property) data260_12_s6.property) data260_12_s7.property) (by decide +kernel)⟩

private def data260_13_s0 : {v : ℕ // Piece 1298054391195577640625 1194360526388833157426 2147483648 1136756343265921545581 v} :=
  ⟨1, certify 1298054391195577640625 1194360526388833157426 2147483648 1136756343265921545581 1 (by decide +kernel)⟩

private def data260_13_s1 : {v : ℕ // Piece 1298054391195577640625 1136756343265921545581 2147483648 518539457146085883386 v} :=
  ⟨0, certify 1298054391195577640625 1136756343265921545581 2147483648 518539457146085883386 0 (by decide +kernel)⟩

private def data260_13_s2 : {v : ℕ // Piece 1298054391195577640625 518539457146085883386 2147483648 953865528946630091591 v} :=
  ⟨0, certify 1298054391195577640625 518539457146085883386 2147483648 953865528946630091591 0 (by decide +kernel)⟩

private def data260_13_s3 : {v : ℕ // Piece 1298054391195577640625 953865528946630091591 2147483648 152147849062712979071 v} :=
  ⟨1, certify 1298054391195577640625 953865528946630091591 2147483648 152147849062712979071 1 (by decide +kernel)⟩

private def data260_13_s4 : {v : ℕ // Piece 1298054391195577640625 152147849062712979071 2147483648 609779360765449652201 v} :=
  ⟨1, certify 1298054391195577640625 152147849062712979071 2147483648 609779360765449652201 1 (by decide +kernel)⟩

private def data260_13_s5 : {v : ℕ // Piece 1298054391195577640625 609779360765449652201 2147483648 869184098477041892981 v} :=
  ⟨1, certify 1298054391195577640625 609779360765449652201 2147483648 869184098477041892981 1 (by decide +kernel)⟩

private def data260_13_s6 : {v : ℕ // Piece 1298054391195577640625 869184098477041892981 2147483648 96546550461961005911 v} :=
  ⟨1, certify 1298054391195577640625 869184098477041892981 2147483648 96546550461961005911 1 (by decide +kernel)⟩

private def data260_13_s7 : {v : ℕ // Piece 1298054391195577640625 96546550461961005911 889109817 265754641785531552592 v} :=
  ⟨1, certify 1298054391195577640625 96546550461961005911 889109817 265754641785531552592 1 (by decide +kernel)⟩

private def data260_13 : Record := (1298054391195577640625, 1194360526388833157426, 15921495353, 265754641785531552592, 0)

private def data260_13_cert : {o : Record // Valid o} :=
  ⟨data260_13, finish data260_13 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_13_s0.property data260_13_s1.property) data260_13_s2.property) data260_13_s3.property) data260_13_s4.property) data260_13_s5.property) data260_13_s6.property) data260_13_s7.property) (by decide +kernel)⟩

private def data260_14_s0 : {v : ℕ // Piece 1298054391195577640625 246710080379066671357 2147483648 751096978481788938442 v} :=
  ⟨0, certify 1298054391195577640625 246710080379066671357 2147483648 751096978481788938442 0 (by decide +kernel)⟩

private def data260_14_s1 : {v : ℕ // Piece 1298054391195577640625 751096978481788938442 2147483648 518640755854948759327 v} :=
  ⟨0, certify 1298054391195577640625 751096978481788938442 2147483648 518640755854948759327 0 (by decide +kernel)⟩

private def data260_14_s2 : {v : ℕ // Piece 1298054391195577640625 518640755854948759327 2147483648 571566506156423219887 v} :=
  ⟨1, certify 1298054391195577640625 518640755854948759327 2147483648 571566506156423219887 1 (by decide +kernel)⟩

private def data260_14_s3 : {v : ℕ // Piece 1298054391195577640625 571566506156423219887 2147483648 235749831366778669747 v} :=
  ⟨0, certify 1298054391195577640625 571566506156423219887 2147483648 235749831366778669747 0 (by decide +kernel)⟩

private def data260_14_s4 : {v : ℕ // Piece 1298054391195577640625 235749831366778669747 2147483648 1170252782730426041032 v} :=
  ⟨1, certify 1298054391195577640625 235749831366778669747 2147483648 1170252782730426041032 1 (by decide +kernel)⟩

private def data260_14_s5 : {v : ℕ // Piece 1298054391195577640625 1170252782730426041032 2147483648 1260422537895866870242 v} :=
  ⟨1, certify 1298054391195577640625 1170252782730426041032 2147483648 1260422537895866870242 1 (by decide +kernel)⟩

private def data260_14_s6 : {v : ℕ // Piece 1298054391195577640625 1260422537895866870242 2147483648 596789333037996851377 v} :=
  ⟨0, certify 1298054391195577640625 1260422537895866870242 2147483648 596789333037996851377 0 (by decide +kernel)⟩

private def data260_14_s7 : {v : ℕ // Piece 1298054391195577640625 596789333037996851377 889109817 427269255699721125644 v} :=
  ⟨0, certify 1298054391195577640625 596789333037996851377 889109817 427269255699721125644 0 (by decide +kernel)⟩

private def data260_14 : Record := (1298054391195577640625, 246710080379066671357, 15921495353, 427269255699721125644, 1)

private def data260_14_cert : {o : Record // Valid o} :=
  ⟨data260_14, finish data260_14 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_14_s0.property data260_14_s1.property) data260_14_s2.property) data260_14_s3.property) data260_14_s4.property) data260_14_s5.property) data260_14_s6.property) data260_14_s7.property) (by decide +kernel)⟩

private def data260_15_s0 : {v : ℕ // Piece 1298054391195577640625 1198006083594467583974 2147483648 37339547876036509694 v} :=
  ⟨1, certify 1298054391195577640625 1198006083594467583974 2147483648 37339547876036509694 1 (by decide +kernel)⟩

private def data260_15_s1 : {v : ℕ // Piece 1298054391195577640625 37339547876036509694 2147483648 2266695018308089514 v} :=
  ⟨1, certify 1298054391195577640625 37339547876036509694 2147483648 2266695018308089514 1 (by decide +kernel)⟩

private def data260_15_s2 : {v : ℕ // Piece 1298054391195577640625 2266695018308089514 2147483648 24172358145333874559 v} :=
  ⟨0, certify 1298054391195577640625 2266695018308089514 2147483648 24172358145333874559 0 (by decide +kernel)⟩

private def data260_15_s3 : {v : ℕ // Piece 1298054391195577640625 24172358145333874559 2147483648 896409079904857871579 v} :=
  ⟨1, certify 1298054391195577640625 24172358145333874559 2147483648 896409079904857871579 1 (by decide +kernel)⟩

private def data260_15_s4 : {v : ℕ // Piece 1298054391195577640625 896409079904857871579 2147483648 8671812221561008574 v} :=
  ⟨1, certify 1298054391195577640625 896409079904857871579 2147483648 8671812221561008574 1 (by decide +kernel)⟩

private def data260_15_s5 : {v : ℕ // Piece 1298054391195577640625 8671812221561008574 2147483648 9301768936295194169 v} :=
  ⟨1, certify 1298054391195577640625 8671812221561008574 2147483648 9301768936295194169 1 (by decide +kernel)⟩

private def data260_15_s6 : {v : ℕ // Piece 1298054391195577640625 9301768936295194169 2147483648 305600976804451158239 v} :=
  ⟨0, certify 1298054391195577640625 9301768936295194169 2147483648 305600976804451158239 0 (by decide +kernel)⟩

private def data260_15_s7 : {v : ℕ // Piece 1298054391195577640625 305600976804451158239 889109817 970266936072953175583 v} :=
  ⟨0, certify 1298054391195577640625 305600976804451158239 889109817 970266936072953175583 0 (by decide +kernel)⟩

private def data260_15 : Record := (1298054391195577640625, 1198006083594467583974, 15921495353, 970266936072953175583, 1)

private def data260_15_cert : {o : Record // Valid o} :=
  ⟨data260_15, finish data260_15 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_15_s0.property data260_15_s1.property) data260_15_s2.property) data260_15_s3.property) data260_15_s4.property) data260_15_s5.property) data260_15_s6.property) data260_15_s7.property) (by decide +kernel)⟩

private def data260_16_s0 : {v : ℕ // Piece 1298054391195577640625 755380943890213171873 2147483648 469351975716044144188 v} :=
  ⟨0, certify 1298054391195577640625 755380943890213171873 2147483648 469351975716044144188 0 (by decide +kernel)⟩

private def data260_16_s1 : {v : ℕ // Piece 1298054391195577640625 469351975716044144188 2147483648 1163193218176946488453 v} :=
  ⟨0, certify 1298054391195577640625 469351975716044144188 2147483648 1163193218176946488453 0 (by decide +kernel)⟩

private def data260_16_s2 : {v : ℕ // Piece 1298054391195577640625 1163193218176946488453 2147483648 810372164046699125668 v} :=
  ⟨1, certify 1298054391195577640625 1163193218176946488453 2147483648 810372164046699125668 1 (by decide +kernel)⟩

private def data260_16_s3 : {v : ℕ // Piece 1298054391195577640625 810372164046699125668 2147483648 975441080198045841208 v} :=
  ⟨1, certify 1298054391195577640625 810372164046699125668 2147483648 975441080198045841208 1 (by decide +kernel)⟩

private def data260_16_s4 : {v : ℕ // Piece 1298054391195577640625 975441080198045841208 2147483648 450828146583704325448 v} :=
  ⟨1, certify 1298054391195577640625 975441080198045841208 2147483648 450828146583704325448 1 (by decide +kernel)⟩

private def data260_16_s5 : {v : ℕ // Piece 1298054391195577640625 450828146583704325448 2147483648 1100711808045307276888 v} :=
  ⟨1, certify 1298054391195577640625 450828146583704325448 2147483648 1100711808045307276888 1 (by decide +kernel)⟩

private def data260_16_s6 : {v : ℕ // Piece 1298054391195577640625 1100711808045307276888 2147483648 263301458081379099028 v} :=
  ⟨0, certify 1298054391195577640625 1100711808045307276888 2147483648 263301458081379099028 0 (by decide +kernel)⟩

private def data260_16_s7 : {v : ℕ // Piece 1298054391195577640625 263301458081379099028 889109817 635623923033255591641 v} :=
  ⟨1, certify 1298054391195577640625 263301458081379099028 889109817 635623923033255591641 1 (by decide +kernel)⟩

private def data260_16 : Record := (1298054391195577640625, 755380943890213171873, 15921495353, 635623923033255591641, 1)

private def data260_16_cert : {o : Record // Valid o} :=
  ⟨data260_16, finish data260_16 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_16_s0.property data260_16_s1.property) data260_16_s2.property) data260_16_s3.property) data260_16_s4.property) data260_16_s5.property) data260_16_s6.property) data260_16_s7.property) (by decide +kernel)⟩

private def data260_17_s0 : {v : ℕ // Piece 1298054391195577640625 143830311461188643081 2147483648 934130657423839968386 v} :=
  ⟨1, certify 1298054391195577640625 143830311461188643081 2147483648 934130657423839968386 1 (by decide +kernel)⟩

private def data260_17_s1 : {v : ℕ // Piece 1298054391195577640625 934130657423839968386 2147483648 656130130986811132841 v} :=
  ⟨1, certify 1298054391195577640625 934130657423839968386 2147483648 656130130986811132841 1 (by decide +kernel)⟩

private def data260_17_s2 : {v : ℕ // Piece 1298054391195577640625 656130130986811132841 2147483648 1229548640285613132821 v} :=
  ⟨0, certify 1298054391195577640625 656130130986811132841 2147483648 1229548640285613132821 0 (by decide +kernel)⟩

private def data260_17_s3 : {v : ℕ // Piece 1298054391195577640625 1229548640285613132821 2147483648 110432877872495949701 v} :=
  ⟨0, certify 1298054391195577640625 1229548640285613132821 2147483648 110432877872495949701 0 (by decide +kernel)⟩

private def data260_17_s4 : {v : ℕ // Piece 1298054391195577640625 110432877872495949701 2147483648 931874352801890506106 v} :=
  ⟨1, certify 1298054391195577640625 110432877872495949701 2147483648 931874352801890506106 1 (by decide +kernel)⟩

private def data260_17_s5 : {v : ℕ // Piece 1298054391195577640625 931874352801890506106 2147483648 255877745578463481536 v} :=
  ⟨0, certify 1298054391195577640625 931874352801890506106 2147483648 255877745578463481536 0 (by decide +kernel)⟩

private def data260_17_s6 : {v : ℕ // Piece 1298054391195577640625 255877745578463481536 2147483648 92211834098148268616 v} :=
  ⟨1, certify 1298054391195577640625 255877745578463481536 2147483648 92211834098148268616 1 (by decide +kernel)⟩

private def data260_17_s7 : {v : ℕ // Piece 1298054391195577640625 92211834098148268616 889109817 1180620312752882839852 v} :=
  ⟨1, certify 1298054391195577640625 92211834098148268616 889109817 1180620312752882839852 1 (by decide +kernel)⟩

private def data260_17 : Record := (1298054391195577640625, 143830311461188643081, 15921495353, 1180620312752882839852, 1)

private def data260_17_cert : {o : Record // Valid o} :=
  ⟨data260_17, finish data260_17 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_17_s0.property data260_17_s1.property) data260_17_s2.property) data260_17_s3.property) data260_17_s4.property) data260_17_s5.property) data260_17_s6.property) data260_17_s7.property) (by decide +kernel)⟩

private def data260_18_s0 : {v : ℕ // Piece 1298054391195577640625 881247894631581846942 2147483648 46337287264295938452 v} :=
  ⟨0, certify 1298054391195577640625 881247894631581846942 2147483648 46337287264295938452 0 (by decide +kernel)⟩

private def data260_18_s1 : {v : ℕ // Piece 1298054391195577640625 46337287264295938452 2147483648 931932523204572663387 v} :=
  ⟨0, certify 1298054391195577640625 46337287264295938452 2147483648 931932523204572663387 0 (by decide +kernel)⟩

private def data260_18_s2 : {v : ℕ // Piece 1298054391195577640625 931932523204572663387 2147483648 908850831925985168247 v} :=
  ⟨0, certify 1298054391195577640625 931932523204572663387 2147483648 908850831925985168247 0 (by decide +kernel)⟩

private def data260_18_s3 : {v : ℕ // Piece 1298054391195577640625 908850831925985168247 2147483648 304992568145773760157 v} :=
  ⟨1, certify 1298054391195577640625 908850831925985168247 2147483648 304992568145773760157 1 (by decide +kernel)⟩

private def data260_18_s4 : {v : ℕ // Piece 1298054391195577640625 304992568145773760157 2147483648 542266550134872475617 v} :=
  ⟨0, certify 1298054391195577640625 304992568145773760157 2147483648 542266550134872475617 0 (by decide +kernel)⟩

private def data260_18_s5 : {v : ℕ // Piece 1298054391195577640625 542266550134872475617 2147483648 1049618323758467039877 v} :=
  ⟨1, certify 1298054391195577640625 542266550134872475617 2147483648 1049618323758467039877 1 (by decide +kernel)⟩

private def data260_18_s6 : {v : ℕ // Piece 1298054391195577640625 1049618323758467039877 2147483648 1047213350138192826312 v} :=
  ⟨0, certify 1298054391195577640625 1049618323758467039877 2147483648 1047213350138192826312 0 (by decide +kernel)⟩

private def data260_18_s7 : {v : ℕ // Piece 1298054391195577640625 1047213350138192826312 889109817 91670938653442772214 v} :=
  ⟨1, certify 1298054391195577640625 1047213350138192826312 889109817 91670938653442772214 1 (by decide +kernel)⟩

private def data260_18 : Record := (1298054391195577640625, 881247894631581846942, 15921495353, 91670938653442772214, 1)

private def data260_18_cert : {o : Record // Valid o} :=
  ⟨data260_18, finish data260_18 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_18_s0.property data260_18_s1.property) data260_18_s2.property) data260_18_s3.property) data260_18_s4.property) data260_18_s5.property) data260_18_s6.property) data260_18_s7.property) (by decide +kernel)⟩

private def data260_19_s0 : {v : ℕ // Piece 1298054391195577640625 789476874341171678694 2147483648 858156200415762578514 v} :=
  ⟨1, certify 1298054391195577640625 789476874341171678694 2147483648 858156200415762578514 1 (by decide +kernel)⟩

private def data260_19_s1 : {v : ℕ // Piece 1298054391195577640625 858156200415762578514 2147483648 367651180110323736684 v} :=
  ⟨0, certify 1298054391195577640625 858156200415762578514 2147483648 367651180110323736684 0 (by decide +kernel)⟩

private def data260_19_s2 : {v : ℕ // Piece 1298054391195577640625 367651180110323736684 2147483648 465205420187932425579 v} :=
  ⟨0, certify 1298054391195577640625 367651180110323736684 2147483648 465205420187932425579 0 (by decide +kernel)⟩

private def data260_19_s3 : {v : ℕ // Piece 1298054391195577640625 465205420187932425579 2147483648 125794525277803260699 v} :=
  ⟨1, certify 1298054391195577640625 465205420187932425579 2147483648 125794525277803260699 1 (by decide +kernel)⟩

private def data260_19_s4 : {v : ℕ // Piece 1298054391195577640625 125794525277803260699 2147483648 38440633647348010044 v} :=
  ⟨0, certify 1298054391195577640625 125794525277803260699 2147483648 38440633647348010044 0 (by decide +kernel)⟩

private def data260_19_s5 : {v : ℕ // Piece 1298054391195577640625 38440633647348010044 2147483648 155915296400754950364 v} :=
  ⟨1, certify 1298054391195577640625 38440633647348010044 2147483648 155915296400754950364 1 (by decide +kernel)⟩

private def data260_19_s6 : {v : ℕ // Piece 1298054391195577640625 155915296400754950364 2147483648 56558762796164535909 v} :=
  ⟨0, certify 1298054391195577640625 155915296400754950364 2147483648 56558762796164535909 0 (by decide +kernel)⟩

private def data260_19_s7 : {v : ℕ // Piece 1298054391195577640625 56558762796164535909 889109817 402405406904063760948 v} :=
  ⟨1, certify 1298054391195577640625 56558762796164535909 889109817 402405406904063760948 1 (by decide +kernel)⟩

private def data260_19 : Record := (1298054391195577640625, 789476874341171678694, 15921495353, 402405406904063760948, 0)

private def data260_19_cert : {o : Record // Valid o} :=
  ⟨data260_19, finish data260_19 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_19_s0.property data260_19_s1.property) data260_19_s2.property) data260_19_s3.property) data260_19_s4.property) data260_19_s5.property) data260_19_s6.property) data260_19_s7.property) (by decide +kernel)⟩

private def data260_20_s0 : {v : ℕ // Piece 1298054391195577640625 212010885754098290532 2147483648 61907891574632729742 v} :=
  ⟨0, certify 1298054391195577640625 212010885754098290532 2147483648 61907891574632729742 0 (by decide +kernel)⟩

private def data260_20_s1 : {v : ℕ // Piece 1298054391195577640625 61907891574632729742 2147483648 1262783821242713355252 v} :=
  ⟨0, certify 1298054391195577640625 61907891574632729742 2147483648 1262783821242713355252 0 (by decide +kernel)⟩

private def data260_20_s2 : {v : ℕ // Piece 1298054391195577640625 1262783821242713355252 2147483648 1200452121414011571687 v} :=
  ⟨0, certify 1298054391195577640625 1262783821242713355252 2147483648 1200452121414011571687 0 (by decide +kernel)⟩

private def data260_20_s3 : {v : ℕ // Piece 1298054391195577640625 1200452121414011571687 2147483648 625644222392908297422 v} :=
  ⟨0, certify 1298054391195577640625 1200452121414011571687 2147483648 625644222392908297422 0 (by decide +kernel)⟩

private def data260_20_s4 : {v : ℕ // Piece 1298054391195577640625 625644222392908297422 2147483648 246690740699999955207 v} :=
  ⟨0, certify 1298054391195577640625 625644222392908297422 2147483648 246690740699999955207 0 (by decide +kernel)⟩

private def data260_20_s5 : {v : ℕ // Piece 1298054391195577640625 246690740699999955207 2147483648 645302351657683259667 v} :=
  ⟨0, certify 1298054391195577640625 246690740699999955207 2147483648 645302351657683259667 0 (by decide +kernel)⟩

private def data260_20_s6 : {v : ℕ // Piece 1298054391195577640625 645302351657683259667 2147483648 382836896877617504802 v} :=
  ⟨1, certify 1298054391195577640625 645302351657683259667 2147483648 382836896877617504802 1 (by decide +kernel)⟩

private def data260_20_s7 : {v : ℕ // Piece 1298054391195577640625 382836896877617504802 889109817 73709192484719100369 v} :=
  ⟨0, certify 1298054391195577640625 382836896877617504802 889109817 73709192484719100369 0 (by decide +kernel)⟩

private def data260_20 : Record := (1298054391195577640625, 212010885754098290532, 15921495353, 73709192484719100369, 1)

private def data260_20_cert : {o : Record // Valid o} :=
  ⟨data260_20, finish data260_20 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_20_s0.property data260_20_s1.property) data260_20_s2.property) data260_20_s3.property) data260_20_s4.property) data260_20_s5.property) data260_20_s6.property) data260_20_s7.property) (by decide +kernel)⟩

private def data260_21_s0 : {v : ℕ // Piece 1298054391195577640625 653529861837062592975 2147483648 455198617373554247850 v} :=
  ⟨1, certify 1298054391195577640625 653529861837062592975 2147483648 455198617373554247850 1 (by decide +kernel)⟩

private def data260_21_s1 : {v : ℕ // Piece 1298054391195577640625 455198617373554247850 2147483648 1051325224752119017725 v} :=
  ⟨0, certify 1298054391195577640625 455198617373554247850 2147483648 1051325224752119017725 0 (by decide +kernel)⟩

private def data260_21_s2 : {v : ℕ // Piece 1298054391195577640625 1051325224752119017725 2147483648 490977041710733540100 v} :=
  ⟨1, certify 1298054391195577640625 1051325224752119017725 2147483648 490977041710733540100 1 (by decide +kernel)⟩

private def data260_21_s3 : {v : ℕ // Piece 1298054391195577640625 490977041710733540100 2147483648 835786598926658936850 v} :=
  ⟨0, certify 1298054391195577640625 490977041710733540100 2147483648 835786598926658936850 0 (by decide +kernel)⟩

private def data260_21_s4 : {v : ℕ // Piece 1298054391195577640625 835786598926658936850 2147483648 302069068654938376725 v} :=
  ⟨0, certify 1298054391195577640625 835786598926658936850 2147483648 302069068654938376725 0 (by decide +kernel)⟩

private def data260_21_s5 : {v : ℕ // Piece 1298054391195577640625 302069068654938376725 2147483648 267700299210856872225 v} :=
  ⟨1, certify 1298054391195577640625 302069068654938376725 2147483648 267700299210856872225 1 (by decide +kernel)⟩

private def data260_21_s6 : {v : ℕ // Piece 1298054391195577640625 267700299210856872225 2147483648 875355991551946029600 v} :=
  ⟨1, certify 1298054391195577640625 267700299210856872225 2147483648 875355991551946029600 1 (by decide +kernel)⟩

private def data260_21_s7 : {v : ℕ // Piece 1298054391195577640625 875355991551946029600 889109817 415272048939313081200 v} :=
  ⟨0, certify 1298054391195577640625 875355991551946029600 889109817 415272048939313081200 0 (by decide +kernel)⟩

private def data260_21 : Record := (1298054391195577640625, 653529861837062592975, 15921495353, 415272048939313081200, 0)

private def data260_21_cert : {o : Record // Valid o} :=
  ⟨data260_21, finish data260_21 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_21_s0.property data260_21_s1.property) data260_21_s2.property) data260_21_s3.property) data260_21_s4.property) data260_21_s5.property) data260_21_s6.property) data260_21_s7.property) (by decide +kernel)⟩

private def data260_22_s0 : {v : ℕ // Piece 1298054391195577640625 1186017135206940816750 2147483648 1126715482727669256750 v} :=
  ⟨0, certify 1298054391195577640625 1186017135206940816750 2147483648 1126715482727669256750 0 (by decide +kernel)⟩

private def data260_22_s1 : {v : ℕ // Piece 1298054391195577640625 1126715482727669256750 2147483648 461116064748213490500 v} :=
  ⟨1, certify 1298054391195577640625 1126715482727669256750 2147483648 461116064748213490500 1 (by decide +kernel)⟩

private def data260_22_s2 : {v : ℕ // Piece 1298054391195577640625 461116064748213490500 2147483648 101723166587675549250 v} :=
  ⟨1, certify 1298054391195577640625 461116064748213490500 2147483648 101723166587675549250 1 (by decide +kernel)⟩

private def data260_22_s3 : {v : ℕ // Piece 1298054391195577640625 101723166587675549250 2147483648 1297959320782647979875 v} :=
  ⟨0, certify 1298054391195577640625 101723166587675549250 2147483648 1297959320782647979875 0 (by decide +kernel)⟩

private def data260_22_s4 : {v : ℕ // Piece 1298054391195577640625 1297959320782647979875 2147483648 977169218339362641750 v} :=
  ⟨1, certify 1298054391195577640625 1297959320782647979875 2147483648 977169218339362641750 1 (by decide +kernel)⟩

private def data260_22_s5 : {v : ℕ // Piece 1298054391195577640625 977169218339362641750 2147483648 695603339555013738000 v} :=
  ⟨1, certify 1298054391195577640625 977169218339362641750 2147483648 695603339555013738000 1 (by decide +kernel)⟩

private def data260_22_s6 : {v : ℕ // Piece 1298054391195577640625 695603339555013738000 2147483648 518014956009489565500 v} :=
  ⟨1, certify 1298054391195577640625 695603339555013738000 2147483648 518014956009489565500 1 (by decide +kernel)⟩

private def data260_22_s7 : {v : ℕ // Piece 1298054391195577640625 518014956009489565500 889109817 678099991679435466000 v} :=
  ⟨0, certify 1298054391195577640625 518014956009489565500 889109817 678099991679435466000 0 (by decide +kernel)⟩

private def data260_22 : Record := (1298054391195577640625, 1186017135206940816750, 15921495353, 678099991679435466000, 1)

private def data260_22_cert : {o : Record // Valid o} :=
  ⟨data260_22, finish data260_22 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_22_s0.property data260_22_s1.property) data260_22_s2.property) data260_22_s3.property) data260_22_s4.property) data260_22_s5.property) data260_22_s6.property) data260_22_s7.property) (by decide +kernel)⟩

private def data260_23_s0 : {v : ℕ // Piece 1298054391195577640625 71342903129737916250 2147483648 51244513535431794375 v} :=
  ⟨1, certify 1298054391195577640625 71342903129737916250 2147483648 51244513535431794375 1 (by decide +kernel)⟩

private def data260_23_s1 : {v : ℕ // Piece 1298054391195577640625 51244513535431794375 2147483648 180660563466858641250 v} :=
  ⟨1, certify 1298054391195577640625 51244513535431794375 2147483648 180660563466858641250 1 (by decide +kernel)⟩

private def data260_23_s2 : {v : ℕ // Piece 1298054391195577640625 180660563466858641250 2147483648 705231601325471863125 v} :=
  ⟨0, certify 1298054391195577640625 180660563466858641250 2147483648 705231601325471863125 0 (by decide +kernel)⟩

private def data260_23_s3 : {v : ℕ // Piece 1298054391195577640625 705231601325471863125 2147483648 57220739809921288125 v} :=
  ⟨1, certify 1298054391195577640625 705231601325471863125 2147483648 57220739809921288125 1 (by decide +kernel)⟩

private def data260_23_s4 : {v : ℕ // Piece 1298054391195577640625 57220739809921288125 2147483648 125583759687521244375 v} :=
  ⟨1, certify 1298054391195577640625 57220739809921288125 2147483648 125583759687521244375 1 (by decide +kernel)⟩

private def data260_23_s5 : {v : ℕ // Piece 1298054391195577640625 125583759687521244375 2147483648 326447504824888794375 v} :=
  ⟨1, certify 1298054391195577640625 125583759687521244375 2147483648 326447504824888794375 1 (by decide +kernel)⟩

private def data260_23_s6 : {v : ℕ // Piece 1298054391195577640625 326447504824888794375 2147483648 1279817407770453641250 v} :=
  ⟨1, certify 1298054391195577640625 326447504824888794375 2147483648 1279817407770453641250 1 (by decide +kernel)⟩

private def data260_23_s7 : {v : ℕ // Piece 1298054391195577640625 1279817407770453641250 889109817 700428147942619451250 v} :=
  ⟨0, certify 1298054391195577640625 1279817407770453641250 889109817 700428147942619451250 0 (by decide +kernel)⟩

private def data260_23 : Record := (1298054391195577640625, 71342903129737916250, 15921495353, 700428147942619451250, 0)

private def data260_23_cert : {o : Record // Valid o} :=
  ⟨data260_23, finish data260_23 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_23_s0.property data260_23_s1.property) data260_23_s2.property) data260_23_s3.property) data260_23_s4.property) data260_23_s5.property) data260_23_s6.property) data260_23_s7.property) (by decide +kernel)⟩

private def data260_24_s0 : {v : ℕ // Piece 1298054391195577640625 391348730629070589375 2147483648 663481172674903708125 v} :=
  ⟨1, certify 1298054391195577640625 391348730629070589375 2147483648 663481172674903708125 1 (by decide +kernel)⟩

private def data260_24_s1 : {v : ℕ // Piece 1298054391195577640625 663481172674903708125 2147483648 221577581728345342500 v} :=
  ⟨0, certify 1298054391195577640625 663481172674903708125 2147483648 221577581728345342500 0 (by decide +kernel)⟩

private def data260_24_s2 : {v : ℕ // Piece 1298054391195577640625 221577581728345342500 2147483648 1271558204145659430000 v} :=
  ⟨1, certify 1298054391195577640625 221577581728345342500 2147483648 1271558204145659430000 1 (by decide +kernel)⟩

private def data260_24_s3 : {v : ℕ // Piece 1298054391195577640625 1271558204145659430000 2147483648 1163392483595187470625 v} :=
  ⟨0, certify 1298054391195577640625 1271558204145659430000 2147483648 1163392483595187470625 0 (by decide +kernel)⟩

private def data260_24_s4 : {v : ℕ // Piece 1298054391195577640625 1163392483595187470625 2147483648 1206380301383846964375 v} :=
  ⟨1, certify 1298054391195577640625 1163392483595187470625 2147483648 1206380301383846964375 1 (by decide +kernel)⟩

private def data260_24_s5 : {v : ℕ // Piece 1298054391195577640625 1206380301383846964375 2147483648 1127797997734303520625 v} :=
  ⟨1, certify 1298054391195577640625 1206380301383846964375 2147483648 1127797997734303520625 1 (by decide +kernel)⟩

private def data260_24_s6 : {v : ℕ // Piece 1298054391195577640625 1127797997734303520625 2147483648 281538801848990936250 v} :=
  ⟨1, certify 1298054391195577640625 1127797997734303520625 2147483648 281538801848990936250 1 (by decide +kernel)⟩

private def data260_24_s7 : {v : ℕ // Piece 1298054391195577640625 281538801848990936250 889109817 645764822816085472500 v} :=
  ⟨1, certify 1298054391195577640625 281538801848990936250 889109817 645764822816085472500 1 (by decide +kernel)⟩

private def data260_24 : Record := (1298054391195577640625, 391348730629070589375, 15921495353, 645764822816085472500, 0)

private def data260_24_cert : {o : Record // Valid o} :=
  ⟨data260_24, finish data260_24 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_24_s0.property data260_24_s1.property) data260_24_s2.property) data260_24_s3.property) data260_24_s4.property) data260_24_s5.property) data260_24_s6.property) data260_24_s7.property) (by decide +kernel)⟩

private def data260_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data260_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 1 (by decide +kernel)⟩

private def data260_25_s2 : {v : ℕ // Piece 1298054391195577640625 528836974190790890625 2147483648 817293505567585921875 v} :=
  ⟨0, certify 1298054391195577640625 528836974190790890625 2147483648 817293505567585921875 0 (by decide +kernel)⟩

private def data260_25_s3 : {v : ℕ // Piece 1298054391195577640625 817293505567585921875 2147483648 673065239879188406250 v} :=
  ⟨0, certify 1298054391195577640625 817293505567585921875 2147483648 673065239879188406250 0 (by decide +kernel)⟩

private def data260_25_s4 : {v : ℕ // Piece 1298054391195577640625 673065239879188406250 2147483648 96152177125598343750 v} :=
  ⟨0, certify 1298054391195577640625 673065239879188406250 2147483648 96152177125598343750 0 (by decide +kernel)⟩

private def data260_25_s5 : {v : ℕ // Piece 1298054391195577640625 96152177125598343750 2147483648 384608708502393375000 v} :=
  ⟨1, certify 1298054391195577640625 96152177125598343750 2147483648 384608708502393375000 1 (by decide +kernel)⟩

private def data260_25_s6 : {v : ℕ // Piece 1298054391195577640625 384608708502393375000 2147483648 240380442813995859375 v} :=
  ⟨0, certify 1298054391195577640625 384608708502393375000 2147483648 240380442813995859375 0 (by decide +kernel)⟩

private def data260_25_s7 : {v : ℕ // Piece 1298054391195577640625 240380442813995859375 889109817 192304354251196687500 v} :=
  ⟨1, certify 1298054391195577640625 240380442813995859375 889109817 192304354251196687500 1 (by decide +kernel)⟩

private def data260_25 : Record := (1298054391195577640625, 1249978302632778468750, 15921495353, 192304354251196687500, 0)

private def data260_25_cert : {o : Record // Valid o} :=
  ⟨data260_25, finish data260_25 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data260_25_s0.property data260_25_s1.property) data260_25_s2.property) data260_25_s3.property) data260_25_s4.property) data260_25_s5.property) data260_25_s6.property) data260_25_s7.property) (by decide +kernel)⟩


private def runs260 : List Record := [data260_0, data260_1, data260_2, data260_3, data260_4, data260_5, data260_6, data260_7, data260_8, data260_9, data260_10, data260_11, data260_12, data260_13, data260_14, data260_15, data260_16, data260_17, data260_18, data260_19, data260_20, data260_21, data260_22, data260_23, data260_24, data260_25]

private lemma cert260 : ∀ o ∈ runs260, Valid o :=
  valid_cons (o := data260_0) data260_0_cert.property (
    valid_cons (o := data260_1) data260_1_cert.property (
    valid_cons (o := data260_2) data260_2_cert.property (
    valid_cons (o := data260_3) data260_3_cert.property (
    valid_cons (o := data260_4) data260_4_cert.property (
    valid_cons (o := data260_5) data260_5_cert.property (
    valid_cons (o := data260_6) data260_6_cert.property (
    valid_cons (o := data260_7) data260_7_cert.property (
    valid_cons (o := data260_8) data260_8_cert.property (
    valid_cons (o := data260_9) data260_9_cert.property (
    valid_cons (o := data260_10) data260_10_cert.property (
    valid_cons (o := data260_11) data260_11_cert.property (
    valid_cons (o := data260_12) data260_12_cert.property (
    valid_cons (o := data260_13) data260_13_cert.property (
    valid_cons (o := data260_14) data260_14_cert.property (
    valid_cons (o := data260_15) data260_15_cert.property (
    valid_cons (o := data260_16) data260_16_cert.property (
    valid_cons (o := data260_17) data260_17_cert.property (
    valid_cons (o := data260_18) data260_18_cert.property (
    valid_cons (o := data260_19) data260_19_cert.property (
    valid_cons (o := data260_20) data260_20_cert.property (
    valid_cons (o := data260_21) data260_21_cert.property (
    valid_cons (o := data260_22) data260_22_cert.property (
    valid_cons (o := data260_23) data260_23_cert.property (
    valid_cons (o := data260_24) data260_24_cert.property (
    valid_cons (o := data260_25) data260_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row260 : Covered 260 :=
  col27 260 (by decide) runs260 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert260 (by decide +kernel)

private def data268_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data268_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data268_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data268_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data268_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 2147483648 560503442965931026 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 2147483648 560503442965931026 0 (by decide +kernel)⟩

private def data268_0_s5 : {v : ℕ // Piece 3698160658676859375 560503442965931026 2147483648 3521299293342533431 v} :=
  ⟨0, certify 3698160658676859375 560503442965931026 2147483648 3521299293342533431 0 (by decide +kernel)⟩

private def data268_0_s6 : {v : ℕ // Piece 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 v} :=
  ⟨0, certify 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 0 (by decide +kernel)⟩

private def data268_0_s7 : {v : ℕ // Piece 3698160658676859375 1163636317886716111 1378997817 1410516762464496992 v} :=
  ⟨0, certify 3698160658676859375 1163636317886716111 1378997817 1410516762464496992 0 (by decide +kernel)⟩

private def data268_0 : Record := (3698160658676859375, 1, 16411383353, 1410516762464496992, 0)

private def data268_0_cert : {o : Record // Valid o} :=
  ⟨data268_0, finish data268_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_0_s0.property data268_0_s1.property) data268_0_s2.property) data268_0_s3.property) data268_0_s4.property) data268_0_s5.property) data268_0_s6.property) data268_0_s7.property) (by decide +kernel)⟩

private def data268_1_s0 : {v : ℕ // Piece 3698160658676859375 1682054780173942907 2147483648 2647370761254000242 v} :=
  ⟨0, certify 3698160658676859375 1682054780173942907 2147483648 2647370761254000242 0 (by decide +kernel)⟩

private def data268_1_s1 : {v : ℕ // Piece 3698160658676859375 2647370761254000242 2147483648 400636570424068877 v} :=
  ⟨0, certify 3698160658676859375 2647370761254000242 2147483648 400636570424068877 0 (by decide +kernel)⟩

private def data268_1_s2 : {v : ℕ // Piece 3698160658676859375 400636570424068877 2147483648 1129948682502537812 v} :=
  ⟨1, certify 3698160658676859375 400636570424068877 2147483648 1129948682502537812 1 (by decide +kernel)⟩

private def data268_1_s3 : {v : ℕ // Piece 3698160658676859375 1129948682502537812 2147483648 884091827106028547 v} :=
  ⟨1, certify 3698160658676859375 1129948682502537812 2147483648 884091827106028547 1 (by decide +kernel)⟩

private def data268_1_s4 : {v : ℕ // Piece 3698160658676859375 884091827106028547 2147483648 111491578583432582 v} :=
  ⟨1, certify 3698160658676859375 884091827106028547 2147483648 111491578583432582 1 (by decide +kernel)⟩

private def data268_1_s5 : {v : ℕ // Piece 3698160658676859375 111491578583432582 2147483648 3138266112727464542 v} :=
  ⟨0, certify 3698160658676859375 111491578583432582 2147483648 3138266112727464542 0 (by decide +kernel)⟩

private def data268_1_s6 : {v : ℕ // Piece 3698160658676859375 3138266112727464542 2147483648 2046380193535496552 v} :=
  ⟨0, certify 3698160658676859375 3138266112727464542 2147483648 2046380193535496552 0 (by decide +kernel)⟩

private def data268_1_s7 : {v : ℕ // Piece 3698160658676859375 2046380193535496552 1378997817 2298978579715595119 v} :=
  ⟨0, certify 3698160658676859375 2046380193535496552 1378997817 2298978579715595119 0 (by decide +kernel)⟩

private def data268_1 : Record := (3698160658676859375, 1682054780173942907, 16411383353, 2298978579715595119, 1)

private def data268_1_cert : {o : Record // Valid o} :=
  ⟨data268_1, finish data268_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_1_s0.property data268_1_s1.property) data268_1_s2.property) data268_1_s3.property) data268_1_s4.property) data268_1_s5.property) data268_1_s6.property) data268_1_s7.property) (by decide +kernel)⟩

private def data268_2_s0 : {v : ℕ // Piece 3698160658676859375 2032140026786353424 2147483648 2284238392556984519 v} :=
  ⟨1, certify 3698160658676859375 2032140026786353424 2147483648 2284238392556984519 1 (by decide +kernel)⟩

private def data268_2_s1 : {v : ℕ // Piece 3698160658676859375 2284238392556984519 2147483648 1445989072419337214 v} :=
  ⟨1, certify 3698160658676859375 2284238392556984519 2147483648 1445989072419337214 1 (by decide +kernel)⟩

private def data268_2_s2 : {v : ℕ // Piece 3698160658676859375 1445989072419337214 2147483648 1788162077535300134 v} :=
  ⟨1, certify 3698160658676859375 1445989072419337214 2147483648 1788162077535300134 1 (by decide +kernel)⟩

private def data268_2_s3 : {v : ℕ // Piece 3698160658676859375 1788162077535300134 2147483648 1557119817435123779 v} :=
  ⟨0, certify 3698160658676859375 1788162077535300134 2147483648 1557119817435123779 0 (by decide +kernel)⟩

private def data268_2_s4 : {v : ℕ // Piece 3698160658676859375 1557119817435123779 2147483648 727246392783120524 v} :=
  ⟨1, certify 3698160658676859375 1557119817435123779 2147483648 727246392783120524 1 (by decide +kernel)⟩

private def data268_2_s5 : {v : ℕ // Piece 3698160658676859375 727246392783120524 2147483648 1763208831449005244 v} :=
  ⟨1, certify 3698160658676859375 727246392783120524 2147483648 1763208831449005244 1 (by decide +kernel)⟩

private def data268_2_s6 : {v : ℕ // Piece 3698160658676859375 1763208831449005244 2147483648 2738000755376829689 v} :=
  ⟨0, certify 3698160658676859375 1763208831449005244 2147483648 2738000755376829689 0 (by decide +kernel)⟩

private def data268_2_s7 : {v : ℕ // Piece 3698160658676859375 2738000755376829689 1378997817 2806990881768463108 v} :=
  ⟨1, certify 3698160658676859375 2738000755376829689 1378997817 2806990881768463108 1 (by decide +kernel)⟩

private def data268_2 : Record := (3698160658676859375, 2032140026786353424, 16411383353, 2806990881768463108, 0)

private def data268_2_cert : {o : Record // Valid o} :=
  ⟨data268_2, finish data268_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_2_s0.property data268_2_s1.property) data268_2_s2.property) data268_2_s3.property) data268_2_s4.property) data268_2_s5.property) data268_2_s6.property) data268_2_s7.property) (by decide +kernel)⟩

private def data268_3_s0 : {v : ℕ // Piece 3698160658676859375 2992010859451008268 2147483648 1613318599344239308 v} :=
  ⟨1, certify 3698160658676859375 2992010859451008268 2147483648 1613318599344239308 1 (by decide +kernel)⟩

private def data268_3_s1 : {v : ℕ // Piece 3698160658676859375 1613318599344239308 2147483648 2290478681420985298 v} :=
  ⟨1, certify 3698160658676859375 1613318599344239308 2147483648 2290478681420985298 1 (by decide +kernel)⟩

private def data268_3_s2 : {v : ℕ // Piece 3698160658676859375 2290478681420985298 2147483648 3500655835432472863 v} :=
  ⟨1, certify 3698160658676859375 2290478681420985298 2147483648 3500655835432472863 1 (by decide +kernel)⟩

private def data268_3_s3 : {v : ℕ // Piece 3698160658676859375 3500655835432472863 2147483648 1769999351104899253 v} :=
  ⟨0, certify 3698160658676859375 3500655835432472863 2147483648 1769999351104899253 0 (by decide +kernel)⟩

private def data268_3_s4 : {v : ℕ // Piece 3698160658676859375 1769999351104899253 2147483648 1739443549467769843 v} :=
  ⟨0, certify 3698160658676859375 1769999351104899253 2147483648 1739443549467769843 0 (by decide +kernel)⟩

private def data268_3_s5 : {v : ℕ // Piece 3698160658676859375 1739443549467769843 2147483648 241355741223095008 v} :=
  ⟨0, certify 3698160658676859375 1739443549467769843 2147483648 241355741223095008 0 (by decide +kernel)⟩

private def data268_3_s6 : {v : ℕ // Piece 3698160658676859375 241355741223095008 2147483648 1009873153651680748 v} :=
  ⟨0, certify 3698160658676859375 241355741223095008 2147483648 1009873153651680748 0 (by decide +kernel)⟩

private def data268_3_s7 : {v : ℕ // Piece 3698160658676859375 1009873153651680748 1378997817 2543840773473426731 v} :=
  ⟨1, certify 3698160658676859375 1009873153651680748 1378997817 2543840773473426731 1 (by decide +kernel)⟩

private def data268_3 : Record := (3698160658676859375, 2992010859451008268, 16411383353, 2543840773473426731, 0)

private def data268_3_cert : {o : Record // Valid o} :=
  ⟨data268_3, finish data268_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_3_s0.property data268_3_s1.property) data268_3_s2.property) data268_3_s3.property) data268_3_s4.property) data268_3_s5.property) data268_3_s6.property) data268_3_s7.property) (by decide +kernel)⟩

private def data268_4_s0 : {v : ℕ // Piece 3698160658676859375 1834979971806839721 2147483648 1039539482888794851 v} :=
  ⟨1, certify 3698160658676859375 1834979971806839721 2147483648 1039539482888794851 1 (by decide +kernel)⟩

private def data268_4_s1 : {v : ℕ // Piece 3698160658676859375 1039539482888794851 2147483648 3442513655217855756 v} :=
  ⟨1, certify 3698160658676859375 1039539482888794851 2147483648 3442513655217855756 1 (by decide +kernel)⟩

private def data268_4_s2 : {v : ℕ // Piece 3698160658676859375 3442513655217855756 2147483648 2536766017817376936 v} :=
  ⟨1, certify 3698160658676859375 3442513655217855756 2147483648 2536766017817376936 1 (by decide +kernel)⟩

private def data268_4_s3 : {v : ℕ // Piece 3698160658676859375 2536766017817376936 2147483648 1383319299213597891 v} :=
  ⟨0, certify 3698160658676859375 2536766017817376936 2147483648 1383319299213597891 0 (by decide +kernel)⟩

private def data268_4_s4 : {v : ℕ // Piece 3698160658676859375 1383319299213597891 2147483648 55433024692708746 v} :=
  ⟨1, certify 3698160658676859375 1383319299213597891 2147483648 55433024692708746 1 (by decide +kernel)⟩

private def data268_4_s5 : {v : ℕ // Piece 3698160658676859375 55433024692708746 2147483648 1424790249023790876 v} :=
  ⟨1, certify 3698160658676859375 55433024692708746 2147483648 1424790249023790876 1 (by decide +kernel)⟩

private def data268_4_s6 : {v : ℕ // Piece 3698160658676859375 1424790249023790876 2147483648 3127054548976960656 v} :=
  ⟨1, certify 3698160658676859375 1424790249023790876 2147483648 3127054548976960656 1 (by decide +kernel)⟩

private def data268_4_s7 : {v : ℕ // Piece 3698160658676859375 3127054548976960656 1378997817 3036825505029166107 v} :=
  ⟨1, certify 3698160658676859375 3127054548976960656 1378997817 3036825505029166107 1 (by decide +kernel)⟩

private def data268_4 : Record := (3698160658676859375, 1834979971806839721, 16411383353, 3036825505029166107, 1)

private def data268_4_cert : {o : Record // Valid o} :=
  ⟨data268_4, finish data268_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_4_s0.property data268_4_s1.property) data268_4_s2.property) data268_4_s3.property) data268_4_s4.property) data268_4_s5.property) data268_4_s6.property) data268_4_s7.property) (by decide +kernel)⟩

private def data268_5_s0 : {v : ℕ // Piece 3698160658676859375 3453741382330538997 2147483648 1423541581020581532 v} :=
  ⟨1, certify 3698160658676859375 3453741382330538997 2147483648 1423541581020581532 1 (by decide +kernel)⟩

private def data268_5_s1 : {v : ℕ // Piece 3698160658676859375 1423541581020581532 2147483648 586760031514719492 v} :=
  ⟨0, certify 3698160658676859375 1423541581020581532 2147483648 586760031514719492 0 (by decide +kernel)⟩

private def data268_5_s2 : {v : ℕ // Piece 3698160658676859375 586760031514719492 2147483648 1857217168734334377 v} :=
  ⟨1, certify 3698160658676859375 586760031514719492 2147483648 1857217168734334377 1 (by decide +kernel)⟩

private def data268_5_s3 : {v : ℕ // Piece 3698160658676859375 1857217168734334377 2147483648 3186140646535330812 v} :=
  ⟨0, certify 3698160658676859375 1857217168734334377 2147483648 3186140646535330812 0 (by decide +kernel)⟩

private def data268_5_s4 : {v : ℕ // Piece 3698160658676859375 3186140646535330812 2147483648 3481092091331767797 v} :=
  ⟨1, certify 3698160658676859375 3186140646535330812 2147483648 3481092091331767797 1 (by decide +kernel)⟩

private def data268_5_s5 : {v : ℕ // Piece 3698160658676859375 3481092091331767797 2147483648 3050576712299739957 v} :=
  ⟨0, certify 3698160658676859375 3481092091331767797 2147483648 3050576712299739957 0 (by decide +kernel)⟩

private def data268_5_s6 : {v : ℕ // Piece 3698160658676859375 3050576712299739957 2147483648 2738094795133571292 v} :=
  ⟨1, certify 3698160658676859375 3050576712299739957 2147483648 2738094795133571292 1 (by decide +kernel)⟩

private def data268_5_s7 : {v : ℕ // Piece 3698160658676859375 2738094795133571292 1378997817 1309637712483447024 v} :=
  ⟨1, certify 3698160658676859375 2738094795133571292 1378997817 1309637712483447024 1 (by decide +kernel)⟩

private def data268_5 : Record := (3698160658676859375, 3453741382330538997, 16411383353, 1309637712483447024, 1)

private def data268_5_cert : {o : Record // Valid o} :=
  ⟨data268_5, finish data268_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_5_s0.property data268_5_s1.property) data268_5_s2.property) data268_5_s3.property) data268_5_s4.property) data268_5_s5.property) data268_5_s6.property) data268_5_s7.property) (by decide +kernel)⟩

private def data268_6_s0 : {v : ℕ // Piece 3698160658676859375 2834400640540429054 2147483648 2542166998736999674 v} :=
  ⟨0, certify 3698160658676859375 2834400640540429054 2147483648 2542166998736999674 0 (by decide +kernel)⟩

private def data268_6_s1 : {v : ℕ // Piece 3698160658676859375 2542166998736999674 2147483648 2575663446006565144 v} :=
  ⟨0, certify 3698160658676859375 2542166998736999674 2147483648 2575663446006565144 0 (by decide +kernel)⟩

private def data268_6_s2 : {v : ℕ // Piece 3698160658676859375 2575663446006565144 2147483648 1547785412601570964 v} :=
  ⟨1, certify 3698160658676859375 2575663446006565144 2147483648 1547785412601570964 1 (by decide +kernel)⟩

private def data268_6_s3 : {v : ℕ // Piece 3698160658676859375 1547785412601570964 2147483648 1853450526467952634 v} :=
  ⟨1, certify 3698160658676859375 1547785412601570964 2147483648 1853450526467952634 1 (by decide +kernel)⟩

private def data268_6_s4 : {v : ℕ // Piece 3698160658676859375 1853450526467952634 2147483648 1244404214463413779 v} :=
  ⟨1, certify 3698160658676859375 1853450526467952634 2147483648 1244404214463413779 1 (by decide +kernel)⟩

private def data268_6_s5 : {v : ℕ // Piece 3698160658676859375 1244404214463413779 2147483648 634747270967501149 v} :=
  ⟨0, certify 3698160658676859375 1244404214463413779 2147483648 634747270967501149 0 (by decide +kernel)⟩

private def data268_6_s6 : {v : ℕ // Piece 3698160658676859375 634747270967501149 2147483648 484774777663038994 v} :=
  ⟨0, certify 3698160658676859375 634747270967501149 2147483648 484774777663038994 0 (by decide +kernel)⟩

private def data268_6_s7 : {v : ℕ // Piece 3698160658676859375 484774777663038994 1378997817 204976942336593068 v} :=
  ⟨1, certify 3698160658676859375 484774777663038994 1378997817 204976942336593068 1 (by decide +kernel)⟩

private def data268_6 : Record := (3698160658676859375, 2834400640540429054, 16411383353, 204976942336593068, 0)

private def data268_6_cert : {o : Record // Valid o} :=
  ⟨data268_6, finish data268_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_6_s0.property data268_6_s1.property) data268_6_s2.property) data268_6_s3.property) data268_6_s4.property) data268_6_s5.property) data268_6_s6.property) data268_6_s7.property) (by decide +kernel)⟩

private def data268_7_s0 : {v : ℕ // Piece 3698160658676859375 1514768174937256178 2147483648 3140171191392103268 v} :=
  ⟨0, certify 3698160658676859375 1514768174937256178 2147483648 3140171191392103268 0 (by decide +kernel)⟩

private def data268_7_s1 : {v : ℕ // Piece 3698160658676859375 3140171191392103268 2147483648 2396529103611403058 v} :=
  ⟨0, certify 3698160658676859375 3140171191392103268 2147483648 2396529103611403058 0 (by decide +kernel)⟩

private def data268_7_s2 : {v : ℕ // Piece 3698160658676859375 2396529103611403058 2147483648 3678569076298077173 v} :=
  ⟨0, certify 3698160658676859375 2396529103611403058 2147483648 3678569076298077173 0 (by decide +kernel)⟩

private def data268_7_s3 : {v : ℕ // Piece 3698160658676859375 3678569076298077173 2147483648 3119675827193695988 v} :=
  ⟨1, certify 3698160658676859375 3678569076298077173 2147483648 3119675827193695988 1 (by decide +kernel)⟩

private def data268_7_s4 : {v : ℕ // Piece 3698160658676859375 3119675827193695988 2147483648 273744788053988003 v} :=
  ⟨0, certify 3698160658676859375 3119675827193695988 2147483648 273744788053988003 0 (by decide +kernel)⟩

private def data268_7_s5 : {v : ℕ // Piece 3698160658676859375 273744788053988003 2147483648 183185838401583593 v} :=
  ⟨1, certify 3698160658676859375 273744788053988003 2147483648 183185838401583593 1 (by decide +kernel)⟩

private def data268_7_s6 : {v : ℕ // Piece 3698160658676859375 183185838401583593 2147483648 21264225041508758 v} :=
  ⟨1, certify 3698160658676859375 183185838401583593 2147483648 21264225041508758 1 (by decide +kernel)⟩

private def data268_7_s7 : {v : ℕ // Piece 3698160658676859375 21264225041508758 1378997817 1389159694473588451 v} :=
  ⟨0, certify 3698160658676859375 21264225041508758 1378997817 1389159694473588451 0 (by decide +kernel)⟩

private def data268_7 : Record := (3698160658676859375, 1514768174937256178, 16411383353, 1389159694473588451, 1)

private def data268_7_cert : {o : Record // Valid o} :=
  ⟨data268_7, finish data268_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_7_s0.property data268_7_s1.property) data268_7_s2.property) data268_7_s3.property) data268_7_s4.property) data268_7_s5.property) data268_7_s6.property) data268_7_s7.property) (by decide +kernel)⟩

private def data268_8_s0 : {v : ℕ // Piece 3698160658676859375 2540900460002859356 2147483648 1949194232237604161 v} :=
  ⟨1, certify 3698160658676859375 2540900460002859356 2147483648 1949194232237604161 1 (by decide +kernel)⟩

private def data268_8_s1 : {v : ℕ // Piece 3698160658676859375 1949194232237604161 2147483648 3661945128495366866 v} :=
  ⟨0, certify 3698160658676859375 1949194232237604161 2147483648 3661945128495366866 0 (by decide +kernel)⟩

private def data268_8_s2 : {v : ℕ // Piece 3698160658676859375 3661945128495366866 2147483648 617961135972021971 v} :=
  ⟨1, certify 3698160658676859375 3661945128495366866 2147483648 617961135972021971 1 (by decide +kernel)⟩

private def data268_8_s3 : {v : ℕ // Piece 3698160658676859375 617961135972021971 2147483648 1857483556169100851 v} :=
  ⟨0, certify 3698160658676859375 617961135972021971 2147483648 1857483556169100851 0 (by decide +kernel)⟩

private def data268_8_s4 : {v : ℕ // Piece 3698160658676859375 1857483556169100851 2147483648 2550190240241076131 v} :=
  ⟨1, certify 3698160658676859375 1857483556169100851 2147483648 2550190240241076131 1 (by decide +kernel)⟩

private def data268_8_s5 : {v : ℕ // Piece 3698160658676859375 2550190240241076131 2147483648 2594400636318411686 v} :=
  ⟨1, certify 3698160658676859375 2550190240241076131 2147483648 2594400636318411686 1 (by decide +kernel)⟩

private def data268_8_s6 : {v : ℕ // Piece 3698160658676859375 2594400636318411686 2147483648 3152252224680800141 v} :=
  ⟨0, certify 3698160658676859375 2594400636318411686 2147483648 3152252224680800141 0 (by decide +kernel)⟩

private def data268_8_s7 : {v : ℕ // Piece 3698160658676859375 3152252224680800141 1378997817 1087800016961947777 v} :=
  ⟨1, certify 3698160658676859375 3152252224680800141 1378997817 1087800016961947777 1 (by decide +kernel)⟩

private def data268_8 : Record := (3698160658676859375, 2540900460002859356, 16411383353, 1087800016961947777, 1)

private def data268_8_cert : {o : Record // Valid o} :=
  ⟨data268_8, finish data268_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_8_s0.property data268_8_s1.property) data268_8_s2.property) data268_8_s3.property) data268_8_s4.property) data268_8_s5.property) data268_8_s6.property) data268_8_s7.property) (by decide +kernel)⟩

private def data268_9_s0 : {v : ℕ // Piece 3698160658676859375 2496529336264995817 2147483648 641846320481928577 v} :=
  ⟨1, certify 3698160658676859375 2496529336264995817 2147483648 641846320481928577 1 (by decide +kernel)⟩

private def data268_9_s1 : {v : ℕ // Piece 3698160658676859375 641846320481928577 2147483648 3455392666063013512 v} :=
  ⟨1, certify 3698160658676859375 641846320481928577 2147483648 3455392666063013512 1 (by decide +kernel)⟩

private def data268_9_s2 : {v : ℕ // Piece 3698160658676859375 3455392666063013512 2147483648 1288695378756975247 v} :=
  ⟨0, certify 3698160658676859375 3455392666063013512 2147483648 1288695378756975247 0 (by decide +kernel)⟩

private def data268_9_s3 : {v : ℕ // Piece 3698160658676859375 1288695378756975247 2147483648 2446533907051808407 v} :=
  ⟨0, certify 3698160658676859375 1288695378756975247 2147483648 2446533907051808407 0 (by decide +kernel)⟩

private def data268_9_s4 : {v : ℕ // Piece 3698160658676859375 2446533907051808407 2147483648 3345708328232346367 v} :=
  ⟨1, certify 3698160658676859375 2446533907051808407 2147483648 3345708328232346367 1 (by decide +kernel)⟩

private def data268_9_s5 : {v : ℕ // Piece 3698160658676859375 3345708328232346367 2147483648 1177153150798205002 v} :=
  ⟨0, certify 3698160658676859375 3345708328232346367 2147483648 1177153150798205002 0 (by decide +kernel)⟩

private def data268_9_s6 : {v : ℕ // Piece 3698160658676859375 1177153150798205002 2147483648 263930174174304562 v} :=
  ⟨1, certify 3698160658676859375 1177153150798205002 2147483648 263930174174304562 1 (by decide +kernel)⟩

private def data268_9_s7 : {v : ℕ // Piece 3698160658676859375 263930174174304562 1378997817 1809977658160144964 v} :=
  ⟨1, certify 3698160658676859375 263930174174304562 1378997817 1809977658160144964 1 (by decide +kernel)⟩

private def data268_9 : Record := (3698160658676859375, 2496529336264995817, 16411383353, 1809977658160144964, 1)

private def data268_9_cert : {o : Record // Valid o} :=
  ⟨data268_9, finish data268_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_9_s0.property data268_9_s1.property) data268_9_s2.property) data268_9_s3.property) data268_9_s4.property) data268_9_s5.property) data268_9_s6.property) data268_9_s7.property) (by decide +kernel)⟩

private def data268_10_s0 : {v : ℕ // Piece 3698160658676859375 585933939358113669 2147483648 482598887878365864 v} :=
  ⟨0, certify 3698160658676859375 585933939358113669 2147483648 482598887878365864 0 (by decide +kernel)⟩

private def data268_10_s1 : {v : ℕ // Piece 3698160658676859375 482598887878365864 2147483648 668294053915916409 v} :=
  ⟨1, certify 3698160658676859375 482598887878365864 2147483648 668294053915916409 1 (by decide +kernel)⟩

private def data268_10_s2 : {v : ℕ // Piece 3698160658676859375 668294053915916409 2147483648 3586211011129159554 v} :=
  ⟨1, certify 3698160658676859375 668294053915916409 2147483648 3586211011129159554 1 (by decide +kernel)⟩

private def data268_10_s3 : {v : ℕ // Piece 3698160658676859375 3586211011129159554 2147483648 1293899785787848299 v} :=
  ⟨0, certify 3698160658676859375 3586211011129159554 2147483648 1293899785787848299 0 (by decide +kernel)⟩

private def data268_10_s4 : {v : ℕ // Piece 3698160658676859375 1293899785787848299 2147483648 788885338470653769 v} :=
  ⟨0, certify 3698160658676859375 1293899785787848299 2147483648 788885338470653769 0 (by decide +kernel)⟩

private def data268_10_s5 : {v : ℕ // Piece 3698160658676859375 788885338470653769 2147483648 3665034910920365214 v} :=
  ⟨1, certify 3698160658676859375 788885338470653769 2147483648 3665034910920365214 1 (by decide +kernel)⟩

private def data268_10_s6 : {v : ℕ // Piece 3698160658676859375 3665034910920365214 2147483648 2872875076625855634 v} :=
  ⟨0, certify 3698160658676859375 3665034910920365214 2147483648 2872875076625855634 0 (by decide +kernel)⟩

private def data268_10_s7 : {v : ℕ // Piece 3698160658676859375 2872875076625855634 1378997817 1077568317380911773 v} :=
  ⟨1, certify 3698160658676859375 2872875076625855634 1378997817 1077568317380911773 1 (by decide +kernel)⟩

private def data268_10 : Record := (3698160658676859375, 585933939358113669, 16411383353, 1077568317380911773, 0)

private def data268_10_cert : {o : Record // Valid o} :=
  ⟨data268_10, finish data268_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_10_s0.property data268_10_s1.property) data268_10_s2.property) data268_10_s3.property) data268_10_s4.property) data268_10_s5.property) data268_10_s6.property) data268_10_s7.property) (by decide +kernel)⟩

private def data268_11_s0 : {v : ℕ // Piece 3698160658676859375 1175631998996228358 2147483648 935103102657586473 v} :=
  ⟨1, certify 3698160658676859375 1175631998996228358 2147483648 935103102657586473 1 (by decide +kernel)⟩

private def data268_11_s1 : {v : ℕ // Piece 3698160658676859375 935103102657586473 2147483648 298653711831253038 v} :=
  ⟨1, certify 3698160658676859375 935103102657586473 2147483648 298653711831253038 1 (by decide +kernel)⟩

private def data268_11_s2 : {v : ℕ // Piece 3698160658676859375 298653711831253038 2147483648 1177187414446978428 v} :=
  ⟨0, certify 3698160658676859375 298653711831253038 2147483648 1177187414446978428 0 (by decide +kernel)⟩

private def data268_11_s3 : {v : ℕ // Piece 3698160658676859375 1177187414446978428 2147483648 2273862434171633643 v} :=
  ⟨1, certify 3698160658676859375 1177187414446978428 2147483648 2273862434171633643 1 (by decide +kernel)⟩

private def data268_11_s4 : {v : ℕ // Piece 3698160658676859375 2273862434171633643 2147483648 643864387191141558 v} :=
  ⟨0, certify 3698160658676859375 2273862434171633643 2147483648 643864387191141558 0 (by decide +kernel)⟩

private def data268_11_s5 : {v : ℕ // Piece 3698160658676859375 643864387191141558 2147483648 1008457498103439423 v} :=
  ⟨0, certify 3698160658676859375 643864387191141558 2147483648 1008457498103439423 0 (by decide +kernel)⟩

private def data268_11_s6 : {v : ℕ // Piece 3698160658676859375 1008457498103439423 2147483648 2399510385324441363 v} :=
  ⟨0, certify 3698160658676859375 1008457498103439423 2147483648 2399510385324441363 0 (by decide +kernel)⟩

private def data268_11_s7 : {v : ℕ // Piece 3698160658676859375 2399510385324441363 1378997817 1273693917268161636 v} :=
  ⟨0, certify 3698160658676859375 2399510385324441363 1378997817 1273693917268161636 0 (by decide +kernel)⟩

private def data268_11 : Record := (3698160658676859375, 1175631998996228358, 16411383353, 1273693917268161636, 1)

private def data268_11_cert : {o : Record // Valid o} :=
  ⟨data268_11, finish data268_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_11_s0.property data268_11_s1.property) data268_11_s2.property) data268_11_s3.property) data268_11_s4.property) data268_11_s5.property) data268_11_s6.property) data268_11_s7.property) (by decide +kernel)⟩

private def data268_12_s0 : {v : ℕ // Piece 3698160658676859375 983107493381392846 2147483648 2757206634549410476 v} :=
  ⟨0, certify 3698160658676859375 983107493381392846 2147483648 2757206634549410476 0 (by decide +kernel)⟩

private def data268_12_s1 : {v : ℕ // Piece 3698160658676859375 2757206634549410476 2147483648 523133387025768256 v} :=
  ⟨0, certify 3698160658676859375 2757206634549410476 2147483648 523133387025768256 0 (by decide +kernel)⟩

private def data268_12_s2 : {v : ℕ // Piece 3698160658676859375 523133387025768256 2147483648 2235095115392711311 v} :=
  ⟨0, certify 3698160658676859375 523133387025768256 2147483648 2235095115392711311 0 (by decide +kernel)⟩

private def data268_12_s3 : {v : ℕ // Piece 3698160658676859375 2235095115392711311 2147483648 1280516266790526016 v} :=
  ⟨0, certify 3698160658676859375 2235095115392711311 2147483648 1280516266790526016 0 (by decide +kernel)⟩

private def data268_12_s4 : {v : ℕ // Piece 3698160658676859375 1280516266790526016 2147483648 2267655826878496246 v} :=
  ⟨0, certify 3698160658676859375 1280516266790526016 2147483648 2267655826878496246 0 (by decide +kernel)⟩

private def data268_12_s5 : {v : ℕ // Piece 3698160658676859375 2267655826878496246 2147483648 542609513501328376 v} :=
  ⟨1, certify 3698160658676859375 2267655826878496246 2147483648 542609513501328376 1 (by decide +kernel)⟩

private def data268_12_s6 : {v : ℕ // Piece 3698160658676859375 542609513501328376 2147483648 1152234931390732531 v} :=
  ⟨1, certify 3698160658676859375 542609513501328376 2147483648 1152234931390732531 1 (by decide +kernel)⟩

private def data268_12_s7 : {v : ℕ // Piece 3698160658676859375 1152234931390732531 1378997817 89746539747178607 v} :=
  ⟨0, certify 3698160658676859375 1152234931390732531 1378997817 89746539747178607 0 (by decide +kernel)⟩

private def data268_12 : Record := (3698160658676859375, 983107493381392846, 16411383353, 89746539747178607, 0)

private def data268_12_cert : {o : Record // Valid o} :=
  ⟨data268_12, finish data268_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_12_s0.property data268_12_s1.property) data268_12_s2.property) data268_12_s3.property) data268_12_s4.property) data268_12_s5.property) data268_12_s6.property) data268_12_s7.property) (by decide +kernel)⟩

private def data268_13_s0 : {v : ℕ // Piece 3698160658676859375 1539532029428895497 2147483648 2941881714234398657 v} :=
  ⟨0, certify 3698160658676859375 1539532029428895497 2147483648 2941881714234398657 0 (by decide +kernel)⟩

private def data268_13_s1 : {v : ℕ // Piece 3698160658676859375 2941881714234398657 2147483648 368827484668862867 v} :=
  ⟨1, certify 3698160658676859375 2941881714234398657 2147483648 368827484668862867 1 (by decide +kernel)⟩

private def data268_13_s2 : {v : ℕ // Piece 3698160658676859375 368827484668862867 2147483648 3595027148383825877 v} :=
  ⟨1, certify 3698160658676859375 368827484668862867 2147483648 3595027148383825877 1 (by decide +kernel)⟩

private def data268_13_s3 : {v : ℕ // Piece 3698160658676859375 3595027148383825877 2147483648 2178031309456161062 v} :=
  ⟨1, certify 3698160658676859375 3595027148383825877 2147483648 2178031309456161062 1 (by decide +kernel)⟩

private def data268_13_s4 : {v : ℕ // Piece 3698160658676859375 2178031309456161062 2147483648 2798031193405677422 v} :=
  ⟨0, certify 3698160658676859375 2178031309456161062 2147483648 2798031193405677422 0 (by decide +kernel)⟩

private def data268_13_s5 : {v : ℕ // Piece 3698160658676859375 2798031193405677422 2147483648 3494107051493782082 v} :=
  ⟨1, certify 3698160658676859375 2798031193405677422 2147483648 3494107051493782082 1 (by decide +kernel)⟩

private def data268_13_s6 : {v : ℕ // Piece 3698160658676859375 3494107051493782082 2147483648 580150395612767792 v} :=
  ⟨0, certify 3698160658676859375 3494107051493782082 2147483648 580150395612767792 0 (by decide +kernel)⟩

private def data268_13_s7 : {v : ℕ // Piece 3698160658676859375 580150395612767792 1378997817 987453521867985649 v} :=
  ⟨0, certify 3698160658676859375 580150395612767792 1378997817 987453521867985649 0 (by decide +kernel)⟩

private def data268_13 : Record := (3698160658676859375, 1539532029428895497, 16411383353, 987453521867985649, 0)

private def data268_13_cert : {o : Record // Valid o} :=
  ⟨data268_13, finish data268_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_13_s0.property data268_13_s1.property) data268_13_s2.property) data268_13_s3.property) data268_13_s4.property) data268_13_s5.property) data268_13_s6.property) data268_13_s7.property) (by decide +kernel)⟩

private def data268_14_s0 : {v : ℕ // Piece 3698160658676859375 859930972558223054 2147483648 1243361549600660549 v} :=
  ⟨1, certify 3698160658676859375 859930972558223054 2147483648 1243361549600660549 1 (by decide +kernel)⟩

private def data268_14_s1 : {v : ℕ // Piece 3698160658676859375 1243361549600660549 2147483648 2000096438571786644 v} :=
  ⟨0, certify 3698160658676859375 1243361549600660549 2147483648 2000096438571786644 0 (by decide +kernel)⟩

private def data268_14_s2 : {v : ℕ // Piece 3698160658676859375 2000096438571786644 2147483648 851758758475953089 v} :=
  ⟨1, certify 3698160658676859375 2000096438571786644 2147483648 851758758475953089 1 (by decide +kernel)⟩

private def data268_14_s3 : {v : ℕ // Piece 3698160658676859375 851758758475953089 2147483648 2315050872723095384 v} :=
  ⟨1, certify 3698160658676859375 851758758475953089 2147483648 2315050872723095384 1 (by decide +kernel)⟩

private def data268_14_s4 : {v : ℕ // Piece 3698160658676859375 2315050872723095384 2147483648 2502768984084479654 v} :=
  ⟨0, certify 3698160658676859375 2315050872723095384 2147483648 2502768984084479654 0 (by decide +kernel)⟩

private def data268_14_s5 : {v : ℕ // Piece 3698160658676859375 2502768984084479654 2147483648 1695317757918558899 v} :=
  ⟨0, certify 3698160658676859375 2502768984084479654 2147483648 1695317757918558899 0 (by decide +kernel)⟩

private def data268_14_s6 : {v : ℕ // Piece 3698160658676859375 1695317757918558899 2147483648 618546790899688619 v} :=
  ⟨1, certify 3698160658676859375 1695317757918558899 2147483648 618546790899688619 1 (by decide +kernel)⟩

private def data268_14_s7 : {v : ℕ // Piece 3698160658676859375 618546790899688619 1378997817 1652254968173506693 v} :=
  ⟨1, certify 3698160658676859375 618546790899688619 1378997817 1652254968173506693 1 (by decide +kernel)⟩

private def data268_14 : Record := (3698160658676859375, 859930972558223054, 16411383353, 1652254968173506693, 1)

private def data268_14_cert : {o : Record // Valid o} :=
  ⟨data268_14, finish data268_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_14_s0.property data268_14_s1.property) data268_14_s2.property) data268_14_s3.property) data268_14_s4.property) data268_14_s5.property) data268_14_s6.property) data268_14_s7.property) (by decide +kernel)⟩

private def data268_15_s0 : {v : ℕ // Piece 3698160658676859375 2968974744922541053 2147483648 1772698061503496893 v} :=
  ⟨1, certify 3698160658676859375 2968974744922541053 2147483648 1772698061503496893 1 (by decide +kernel)⟩

private def data268_15_s1 : {v : ℕ // Piece 3698160658676859375 1772698061503496893 2147483648 2130911976734824183 v} :=
  ⟨0, certify 3698160658676859375 1772698061503496893 2147483648 2130911976734824183 0 (by decide +kernel)⟩

private def data268_15_s2 : {v : ℕ // Piece 3698160658676859375 2130911976734824183 2147483648 3177352703816163298 v} :=
  ⟨1, certify 3698160658676859375 2130911976734824183 2147483648 3177352703816163298 1 (by decide +kernel)⟩

private def data268_15_s3 : {v : ℕ // Piece 3698160658676859375 3177352703816163298 2147483648 1794554042043178363 v} :=
  ⟨1, certify 3698160658676859375 3177352703816163298 2147483648 1794554042043178363 1 (by decide +kernel)⟩

private def data268_15_s4 : {v : ℕ // Piece 3698160658676859375 1794554042043178363 2147483648 1772399569512254128 v} :=
  ⟨0, certify 3698160658676859375 1794554042043178363 2147483648 1772399569512254128 0 (by decide +kernel)⟩

private def data268_15_s5 : {v : ℕ // Piece 3698160658676859375 1772399569512254128 2147483648 1291608466779161593 v} :=
  ⟨1, certify 3698160658676859375 1772399569512254128 2147483648 1291608466779161593 1 (by decide +kernel)⟩

private def data268_15_s6 : {v : ℕ // Piece 3698160658676859375 1291608466779161593 2147483648 1930521390072176758 v} :=
  ⟨1, certify 3698160658676859375 1291608466779161593 2147483648 1930521390072176758 1 (by decide +kernel)⟩

private def data268_15_s7 : {v : ℕ // Piece 3698160658676859375 1930521390072176758 1378997817 1552873385654059451 v} :=
  ⟨1, certify 3698160658676859375 1930521390072176758 1378997817 1552873385654059451 1 (by decide +kernel)⟩

private def data268_15 : Record := (3698160658676859375, 2968974744922541053, 16411383353, 1552873385654059451, 0)

private def data268_15_cert : {o : Record // Valid o} :=
  ⟨data268_15, finish data268_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_15_s0.property data268_15_s1.property) data268_15_s2.property) data268_15_s3.property) data268_15_s4.property) data268_15_s5.property) data268_15_s6.property) data268_15_s7.property) (by decide +kernel)⟩

private def data268_16_s0 : {v : ℕ // Piece 3698160658676859375 554409417744235476 2147483648 2908732741713124506 v} :=
  ⟨0, certify 3698160658676859375 554409417744235476 2147483648 2908732741713124506 0 (by decide +kernel)⟩

private def data268_16_s1 : {v : ℕ // Piece 3698160658676859375 2908732741713124506 2147483648 3303688222828645686 v} :=
  ⟨1, certify 3698160658676859375 2908732741713124506 2147483648 3303688222828645686 1 (by decide +kernel)⟩

private def data268_16_s2 : {v : ℕ // Piece 3698160658676859375 3303688222828645686 2147483648 2193300021036194766 v} :=
  ⟨1, certify 3698160658676859375 3303688222828645686 2147483648 2193300021036194766 1 (by decide +kernel)⟩

private def data268_16_s3 : {v : ℕ // Piece 3698160658676859375 2193300021036194766 2147483648 2114778899853743121 v} :=
  ⟨0, certify 3698160658676859375 2193300021036194766 2147483648 2114778899853743121 0 (by decide +kernel)⟩

private def data268_16_s4 : {v : ℕ // Piece 3698160658676859375 2114778899853743121 2147483648 4207993008231501 v} :=
  ⟨1, certify 3698160658676859375 2114778899853743121 2147483648 4207993008231501 1 (by decide +kernel)⟩

private def data268_16_s5 : {v : ℕ // Piece 3698160658676859375 4207993008231501 2147483648 959332675793213781 v} :=
  ⟨0, certify 3698160658676859375 4207993008231501 2147483648 959332675793213781 0 (by decide +kernel)⟩

private def data268_16_s6 : {v : ℕ // Piece 3698160658676859375 959332675793213781 2147483648 3358035148737516336 v} :=
  ⟨0, certify 3698160658676859375 959332675793213781 2147483648 3358035148737516336 0 (by decide +kernel)⟩

private def data268_16_s7 : {v : ℕ // Piece 3698160658676859375 3358035148737516336 1378997817 1865973377775813192 v} :=
  ⟨0, certify 3698160658676859375 3358035148737516336 1378997817 1865973377775813192 0 (by decide +kernel)⟩

private def data268_16 : Record := (3698160658676859375, 554409417744235476, 16411383353, 1865973377775813192, 1)

private def data268_16_cert : {o : Record // Valid o} :=
  ⟨data268_16, finish data268_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_16_s0.property data268_16_s1.property) data268_16_s2.property) data268_16_s3.property) data268_16_s4.property) data268_16_s5.property) data268_16_s6.property) data268_16_s7.property) (by decide +kernel)⟩

private def data268_17_s0 : {v : ℕ // Piece 3698160658676859375 228682866477276657 2147483648 1735688849686221492 v} :=
  ⟨1, certify 3698160658676859375 228682866477276657 2147483648 1735688849686221492 1 (by decide +kernel)⟩

private def data268_17_s1 : {v : ℕ // Piece 3698160658676859375 1735688849686221492 2147483648 2699039752268755752 v} :=
  ⟨0, certify 3698160658676859375 1735688849686221492 2147483648 2699039752268755752 0 (by decide +kernel)⟩

private def data268_17_s2 : {v : ℕ // Piece 3698160658676859375 2699039752268755752 2147483648 2382715374762737187 v} :=
  ⟨0, certify 3698160658676859375 2699039752268755752 2147483648 2382715374762737187 0 (by decide +kernel)⟩

private def data268_17_s3 : {v : ℕ // Piece 3698160658676859375 2382715374762737187 2147483648 1891293392097162297 v} :=
  ⟨1, certify 3698160658676859375 2382715374762737187 2147483648 1891293392097162297 1 (by decide +kernel)⟩

private def data268_17_s4 : {v : ℕ // Piece 3698160658676859375 1891293392097162297 2147483648 294176343421891332 v} :=
  ⟨1, certify 3698160658676859375 1891293392097162297 2147483648 294176343421891332 1 (by decide +kernel)⟩

private def data268_17_s5 : {v : ℕ // Piece 3698160658676859375 294176343421891332 2147483648 2012471710483467042 v} :=
  ⟨1, certify 3698160658676859375 294176343421891332 2147483648 2012471710483467042 1 (by decide +kernel)⟩

private def data268_17_s6 : {v : ℕ // Piece 3698160658676859375 2012471710483467042 2147483648 1581588496819480302 v} :=
  ⟨0, certify 3698160658676859375 2012471710483467042 2147483648 1581588496819480302 0 (by decide +kernel)⟩

private def data268_17_s7 : {v : ℕ // Piece 3698160658676859375 1581588496819480302 1378997817 2092192267474909494 v} :=
  ⟨1, certify 3698160658676859375 1581588496819480302 1378997817 2092192267474909494 1 (by decide +kernel)⟩

private def data268_17 : Record := (3698160658676859375, 228682866477276657, 16411383353, 2092192267474909494, 1)

private def data268_17_cert : {o : Record // Valid o} :=
  ⟨data268_17, finish data268_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_17_s0.property data268_17_s1.property) data268_17_s2.property) data268_17_s3.property) data268_17_s4.property) data268_17_s5.property) data268_17_s6.property) data268_17_s7.property) (by decide +kernel)⟩

private def data268_18_s0 : {v : ℕ // Piece 3698160658676859375 1285423833890124549 2147483648 2979654123962217519 v} :=
  ⟨1, certify 3698160658676859375 1285423833890124549 2147483648 2979654123962217519 1 (by decide +kernel)⟩

private def data268_18_s1 : {v : ℕ // Piece 3698160658676859375 2979654123962217519 2147483648 3570229386706497714 v} :=
  ⟨1, certify 3698160658676859375 2979654123962217519 2147483648 3570229386706497714 1 (by decide +kernel)⟩

private def data268_18_s2 : {v : ℕ // Piece 3698160658676859375 3570229386706497714 2147483648 2168280337570588134 v} :=
  ⟨0, certify 3698160658676859375 3570229386706497714 2147483648 2168280337570588134 0 (by decide +kernel)⟩

private def data268_18_s3 : {v : ℕ // Piece 3698160658676859375 2168280337570588134 2147483648 195291681446129904 v} :=
  ⟨1, certify 3698160658676859375 2168280337570588134 2147483648 195291681446129904 1 (by decide +kernel)⟩

private def data268_18_s4 : {v : ℕ // Piece 3698160658676859375 195291681446129904 2147483648 2717074668232044774 v} :=
  ⟨1, certify 3698160658676859375 195291681446129904 2147483648 2717074668232044774 1 (by decide +kernel)⟩

private def data268_18_s5 : {v : ℕ // Piece 3698160658676859375 2717074668232044774 2147483648 1150514509220063244 v} :=
  ⟨1, certify 3698160658676859375 2717074668232044774 2147483648 1150514509220063244 1 (by decide +kernel)⟩

private def data268_18_s6 : {v : ℕ // Piece 3698160658676859375 1150514509220063244 2147483648 855145318723908939 v} :=
  ⟨0, certify 3698160658676859375 1150514509220063244 2147483648 855145318723908939 0 (by decide +kernel)⟩

private def data268_18_s7 : {v : ℕ // Piece 3698160658676859375 855145318723908939 1378997817 3658620364629247233 v} :=
  ⟨0, certify 3698160658676859375 855145318723908939 1378997817 3658620364629247233 0 (by decide +kernel)⟩

private def data268_18 : Record := (3698160658676859375, 1285423833890124549, 16411383353, 3658620364629247233, 1)

private def data268_18_cert : {o : Record // Valid o} :=
  ⟨data268_18, finish data268_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_18_s0.property data268_18_s1.property) data268_18_s2.property) data268_18_s3.property) data268_18_s4.property) data268_18_s5.property) data268_18_s6.property) data268_18_s7.property) (by decide +kernel)⟩

private def data268_19_s0 : {v : ℕ // Piece 3698160658676859375 1609996706902666143 2147483648 1091790877869149058 v} :=
  ⟨0, certify 3698160658676859375 1609996706902666143 2147483648 1091790877869149058 0 (by decide +kernel)⟩

private def data268_19_s1 : {v : ℕ // Piece 3698160658676859375 1091790877869149058 2147483648 511380076611750048 v} :=
  ⟨1, certify 3698160658676859375 1091790877869149058 2147483648 511380076611750048 1 (by decide +kernel)⟩

private def data268_19_s2 : {v : ℕ // Piece 3698160658676859375 511380076611750048 2147483648 2830546069472070738 v} :=
  ⟨1, certify 3698160658676859375 511380076611750048 2147483648 2830546069472070738 1 (by decide +kernel)⟩

private def data268_19_s3 : {v : ℕ // Piece 3698160658676859375 2830546069472070738 2147483648 656627451739730253 v} :=
  ⟨1, certify 3698160658676859375 2830546069472070738 2147483648 656627451739730253 1 (by decide +kernel)⟩

private def data268_19_s4 : {v : ℕ // Piece 3698160658676859375 656627451739730253 2147483648 1561298501041624593 v} :=
  ⟨0, certify 3698160658676859375 656627451739730253 2147483648 1561298501041624593 0 (by decide +kernel)⟩

private def data268_19_s5 : {v : ℕ // Piece 3698160658676859375 1561298501041624593 2147483648 3279607576316404758 v} :=
  ⟨0, certify 3698160658676859375 1561298501041624593 2147483648 3279607576316404758 0 (by decide +kernel)⟩

private def data268_19_s6 : {v : ℕ // Piece 3698160658676859375 3279607576316404758 2147483648 1469928049222189248 v} :=
  ⟨0, certify 3698160658676859375 3279607576316404758 2147483648 1469928049222189248 0 (by decide +kernel)⟩

private def data268_19_s7 : {v : ℕ // Piece 3698160658676859375 1469928049222189248 1378997817 2428008623919398106 v} :=
  ⟨0, certify 3698160658676859375 1469928049222189248 1378997817 2428008623919398106 0 (by decide +kernel)⟩

private def data268_19 : Record := (3698160658676859375, 1609996706902666143, 16411383353, 2428008623919398106, 1)

private def data268_19_cert : {o : Record // Valid o} :=
  ⟨data268_19, finish data268_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_19_s0.property data268_19_s1.property) data268_19_s2.property) data268_19_s3.property) data268_19_s4.property) data268_19_s5.property) data268_19_s6.property) data268_19_s7.property) (by decide +kernel)⟩

private def data268_20_s0 : {v : ℕ // Piece 3698160658676859375 1065152877810087600 2147483648 1210847998111534350 v} :=
  ⟨1, certify 3698160658676859375 1065152877810087600 2147483648 1210847998111534350 1 (by decide +kernel)⟩

private def data268_20_s1 : {v : ℕ // Piece 3698160658676859375 1210847998111534350 2147483648 1887634507445649225 v} :=
  ⟨1, certify 3698160658676859375 1210847998111534350 2147483648 1887634507445649225 1 (by decide +kernel)⟩

private def data268_20_s2 : {v : ℕ // Piece 3698160658676859375 1887634507445649225 2147483648 1562892010238147850 v} :=
  ⟨1, certify 3698160658676859375 1887634507445649225 2147483648 1562892010238147850 1 (by decide +kernel)⟩

private def data268_20_s3 : {v : ℕ // Piece 3698160658676859375 1562892010238147850 2147483648 1521066916733214600 v} :=
  ⟨1, certify 3698160658676859375 1562892010238147850 2147483648 1521066916733214600 1 (by decide +kernel)⟩

private def data268_20_s4 : {v : ℕ // Piece 3698160658676859375 1521066916733214600 2147483648 904968163419486975 v} :=
  ⟨0, certify 3698160658676859375 1521066916733214600 2147483648 904968163419486975 0 (by decide +kernel)⟩

private def data268_20_s5 : {v : ℕ // Piece 3698160658676859375 904968163419486975 2147483648 1015218427419649350 v} :=
  ⟨1, certify 3698160658676859375 904968163419486975 2147483648 1015218427419649350 1 (by decide +kernel)⟩

private def data268_20_s6 : {v : ℕ // Piece 3698160658676859375 1015218427419649350 2147483648 410113244547948600 v} :=
  ⟨0, certify 3698160658676859375 1015218427419649350 2147483648 410113244547948600 0 (by decide +kernel)⟩

private def data268_20_s7 : {v : ℕ // Piece 3698160658676859375 410113244547948600 1378997817 1374242033467671075 v} :=
  ⟨0, certify 3698160658676859375 410113244547948600 1378997817 1374242033467671075 0 (by decide +kernel)⟩

private def data268_20 : Record := (3698160658676859375, 1065152877810087600, 16411383353, 1374242033467671075, 1)

private def data268_20_cert : {o : Record // Valid o} :=
  ⟨data268_20, finish data268_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_20_s0.property data268_20_s1.property) data268_20_s2.property) data268_20_s3.property) data268_20_s4.property) data268_20_s5.property) data268_20_s6.property) data268_20_s7.property) (by decide +kernel)⟩

private def data268_21_s0 : {v : ℕ // Piece 3698160658676859375 514345150059552000 2147483648 3039728386939783875 v} :=
  ⟨1, certify 3698160658676859375 514345150059552000 2147483648 3039728386939783875 1 (by decide +kernel)⟩

private def data268_21_s1 : {v : ℕ // Piece 3698160658676859375 3039728386939783875 2147483648 1608454454931268875 v} :=
  ⟨1, certify 3698160658676859375 3039728386939783875 2147483648 1608454454931268875 1 (by decide +kernel)⟩

private def data268_21_s2 : {v : ℕ // Piece 3698160658676859375 1608454454931268875 2147483648 2349520932363507000 v} :=
  ⟨1, certify 3698160658676859375 1608454454931268875 2147483648 2349520932363507000 1 (by decide +kernel)⟩

private def data268_21_s3 : {v : ℕ // Piece 3698160658676859375 2349520932363507000 2147483648 1185764966103154500 v} :=
  ⟨0, certify 3698160658676859375 2349520932363507000 2147483648 1185764966103154500 0 (by decide +kernel)⟩

private def data268_21_s4 : {v : ℕ // Piece 3698160658676859375 1185764966103154500 2147483648 456857041026148875 v} :=
  ⟨1, certify 3698160658676859375 1185764966103154500 2147483648 456857041026148875 1 (by decide +kernel)⟩

private def data268_21_s5 : {v : ℕ // Piece 3698160658676859375 456857041026148875 2147483648 2106349587757146375 v} :=
  ⟨1, certify 3698160658676859375 456857041026148875 2147483648 2106349587757146375 1 (by decide +kernel)⟩

private def data268_21_s6 : {v : ℕ // Piece 3698160658676859375 2106349587757146375 2147483648 2705823251493287625 v} :=
  ⟨0, certify 3698160658676859375 2106349587757146375 2147483648 2705823251493287625 0 (by decide +kernel)⟩

private def data268_21_s7 : {v : ℕ // Piece 3698160658676859375 2705823251493287625 1378997817 2898370222653693375 v} :=
  ⟨1, certify 3698160658676859375 2705823251493287625 1378997817 2898370222653693375 1 (by decide +kernel)⟩

private def data268_21 : Record := (3698160658676859375, 514345150059552000, 16411383353, 2898370222653693375, 0)

private def data268_21_cert : {o : Record // Valid o} :=
  ⟨data268_21, finish data268_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_21_s0.property data268_21_s1.property) data268_21_s2.property) data268_21_s3.property) data268_21_s4.property) data268_21_s5.property) data268_21_s6.property) data268_21_s7.property) (by decide +kernel)⟩

private def data268_22_s0 : {v : ℕ // Piece 3698160658676859375 1785179643903810000 2147483648 3029264503631375625 v} :=
  ⟨0, certify 3698160658676859375 1785179643903810000 2147483648 3029264503631375625 0 (by decide +kernel)⟩

private def data268_22_s1 : {v : ℕ // Piece 3698160658676859375 3029264503631375625 2147483648 2466121333530566250 v} :=
  ⟨1, certify 3698160658676859375 3029264503631375625 2147483648 2466121333530566250 1 (by decide +kernel)⟩

private def data268_22_s2 : {v : ℕ // Piece 3698160658676859375 2466121333530566250 2147483648 2199693678206928750 v} :=
  ⟨1, certify 3698160658676859375 2466121333530566250 2147483648 2199693678206928750 1 (by decide +kernel)⟩

private def data268_22_s3 : {v : ℕ // Piece 3698160658676859375 2199693678206928750 2147483648 2939099238560244375 v} :=
  ⟨1, certify 3698160658676859375 2199693678206928750 2147483648 2939099238560244375 1 (by decide +kernel)⟩

private def data268_22_s4 : {v : ℕ // Piece 3698160658676859375 2939099238560244375 2147483648 2038220988542825625 v} :=
  ⟨0, certify 3698160658676859375 2939099238560244375 2147483648 2038220988542825625 0 (by decide +kernel)⟩

private def data268_22_s5 : {v : ℕ // Piece 3698160658676859375 2038220988542825625 2147483648 1765638707617063125 v} :=
  ⟨0, certify 3698160658676859375 2038220988542825625 2147483648 1765638707617063125 0 (by decide +kernel)⟩

private def data268_22_s6 : {v : ℕ // Piece 3698160658676859375 1765638707617063125 2147483648 2816622189077956875 v} :=
  ⟨0, certify 3698160658676859375 1765638707617063125 2147483648 2816622189077956875 0 (by decide +kernel)⟩

private def data268_22_s7 : {v : ℕ // Piece 3698160658676859375 2816622189077956875 1378997817 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 2816622189077956875 1378997817 1682138752218973125 0 (by decide +kernel)⟩

private def data268_22 : Record := (3698160658676859375, 1785179643903810000, 16411383353, 1682138752218973125, 1)

private def data268_22_cert : {o : Record // Valid o} :=
  ⟨data268_22, finish data268_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_22_s0.property data268_22_s1.property) data268_22_s2.property) data268_22_s3.property) data268_22_s4.property) data268_22_s5.property) data268_22_s6.property) data268_22_s7.property) (by decide +kernel)⟩

private def data268_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data268_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data268_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data268_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data268_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 2147483648 443779279041223125 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 2147483648 443779279041223125 1 (by decide +kernel)⟩

private def data268_23_s5 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data268_23_s6 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data268_23_s7 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 1378997817 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 1378997817 147926426347074375 0 (by decide +kernel)⟩

private def data268_23 : Record := (3698160658676859375, 443779279041223125, 16411383353, 147926426347074375, 0)

private def data268_23_cert : {o : Record // Valid o} :=
  ⟨data268_23, finish data268_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_23_s0.property data268_23_s1.property) data268_23_s2.property) data268_23_s3.property) data268_23_s4.property) data268_23_s5.property) data268_23_s6.property) data268_23_s7.property) (by decide +kernel)⟩


private def runs268 : List Record := [data268_0, data268_1, data268_2, data268_3, data268_4, data268_5, data268_6, data268_7, data268_8, data268_9, data268_10, data268_11, data268_12, data268_13, data268_14, data268_15, data268_16, data268_17, data268_18, data268_19, data268_20, data268_21, data268_22, data268_23]

private lemma cert268 : ∀ o ∈ runs268, Valid o :=
  valid_cons (o := data268_0) data268_0_cert.property (
    valid_cons (o := data268_1) data268_1_cert.property (
    valid_cons (o := data268_2) data268_2_cert.property (
    valid_cons (o := data268_3) data268_3_cert.property (
    valid_cons (o := data268_4) data268_4_cert.property (
    valid_cons (o := data268_5) data268_5_cert.property (
    valid_cons (o := data268_6) data268_6_cert.property (
    valid_cons (o := data268_7) data268_7_cert.property (
    valid_cons (o := data268_8) data268_8_cert.property (
    valid_cons (o := data268_9) data268_9_cert.property (
    valid_cons (o := data268_10) data268_10_cert.property (
    valid_cons (o := data268_11) data268_11_cert.property (
    valid_cons (o := data268_12) data268_12_cert.property (
    valid_cons (o := data268_13) data268_13_cert.property (
    valid_cons (o := data268_14) data268_14_cert.property (
    valid_cons (o := data268_15) data268_15_cert.property (
    valid_cons (o := data268_16) data268_16_cert.property (
    valid_cons (o := data268_17) data268_17_cert.property (
    valid_cons (o := data268_18) data268_18_cert.property (
    valid_cons (o := data268_19) data268_19_cert.property (
    valid_cons (o := data268_20) data268_20_cert.property (
    valid_cons (o := data268_21) data268_21_cert.property (
    valid_cons (o := data268_22) data268_22_cert.property (
    valid_cons (o := data268_23) data268_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row268 : Covered 268 :=
  col25 268 (by decide) runs268 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert268 (by decide +kernel)

private def data277_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data277_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 0 (by decide +kernel)⟩

private def data277_0_s2 : {v : ℕ // Piece 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 v} :=
  ⟨0, certify 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 0 (by decide +kernel)⟩

private def data277_0_s3 : {v : ℕ // Piece 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 v} :=
  ⟨1, certify 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 1 (by decide +kernel)⟩

private def data277_0_s4 : {v : ℕ // Piece 48076088562799171875 28644356956565001271 2147483648 26447628053703946651 v} :=
  ⟨0, certify 48076088562799171875 28644356956565001271 2147483648 26447628053703946651 0 (by decide +kernel)⟩

private def data277_0_s5 : {v : ℕ // Piece 48076088562799171875 26447628053703946651 2147483648 44201066538787986556 v} :=
  ⟨1, certify 48076088562799171875 26447628053703946651 2147483648 44201066538787986556 1 (by decide +kernel)⟩

private def data277_0_s6 : {v : ℕ // Piece 48076088562799171875 44201066538787986556 2147483648 38145242904655309861 v} :=
  ⟨1, certify 48076088562799171875 44201066538787986556 2147483648 38145242904655309861 1 (by decide +kernel)⟩

private def data277_0_s7 : {v : ℕ // Piece 48076088562799171875 38145242904655309861 1930121817 8887608748523817617 v} :=
  ⟨0, certify 48076088562799171875 38145242904655309861 1930121817 8887608748523817617 0 (by decide +kernel)⟩

private def data277_0 : Record := (48076088562799171875, 1, 16962507353, 8887608748523817617, 0)

private def data277_0_cert : {o : Record // Valid o} :=
  ⟨data277_0, finish data277_0 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_0_s0.property data277_0_s1.property) data277_0_s2.property) data277_0_s3.property) data277_0_s4.property) data277_0_s5.property) data277_0_s6.property) data277_0_s7.property) (by decide +kernel)⟩

private def data277_1_s0 : {v : ℕ // Piece 48076088562799171875 14316107558253801007 2147483648 36366882537192732592 v} :=
  ⟨0, certify 48076088562799171875 14316107558253801007 2147483648 36366882537192732592 0 (by decide +kernel)⟩

private def data277_1_s1 : {v : ℕ // Piece 48076088562799171875 36366882537192732592 2147483648 6380064138477621727 v} :=
  ⟨0, certify 48076088562799171875 36366882537192732592 2147483648 6380064138477621727 0 (by decide +kernel)⟩

private def data277_1_s2 : {v : ℕ // Piece 48076088562799171875 6380064138477621727 2147483648 44623585148031526162 v} :=
  ⟨1, certify 48076088562799171875 6380064138477621727 2147483648 44623585148031526162 1 (by decide +kernel)⟩

private def data277_1_s3 : {v : ℕ // Piece 48076088562799171875 44623585148031526162 2147483648 32314973637698001772 v} :=
  ⟨0, certify 48076088562799171875 44623585148031526162 2147483648 32314973637698001772 0 (by decide +kernel)⟩

private def data277_1_s4 : {v : ℕ // Piece 48076088562799171875 32314973637698001772 2147483648 18119589313094327557 v} :=
  ⟨0, certify 48076088562799171875 32314973637698001772 2147483648 18119589313094327557 0 (by decide +kernel)⟩

private def data277_1_s5 : {v : ℕ // Piece 48076088562799171875 18119589313094327557 2147483648 6193464570091574392 v} :=
  ⟨0, certify 48076088562799171875 18119589313094327557 2147483648 6193464570091574392 0 (by decide +kernel)⟩

private def data277_1_s6 : {v : ℕ // Piece 48076088562799171875 6193464570091574392 2147483648 8425406069709111277 v} :=
  ⟨1, certify 48076088562799171875 6193464570091574392 2147483648 8425406069709111277 1 (by decide +kernel)⟩

private def data277_1_s7 : {v : ℕ // Piece 48076088562799171875 8425406069709111277 1930121817 9788383746580784069 v} :=
  ⟨1, certify 48076088562799171875 8425406069709111277 1930121817 9788383746580784069 1 (by decide +kernel)⟩

private def data277_1 : Record := (48076088562799171875, 14316107558253801007, 16962507353, 9788383746580784069, 1)

private def data277_1_cert : {o : Record // Valid o} :=
  ⟨data277_1, finish data277_1 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_1_s0.property data277_1_s1.property) data277_1_s2.property) data277_1_s3.property) data277_1_s4.property) data277_1_s5.property) data277_1_s6.property) data277_1_s7.property) (by decide +kernel)⟩

private def data277_2_s0 : {v : ℕ // Piece 48076088562799171875 6916547638319810124 2147483648 23804470043290889094 v} :=
  ⟨0, certify 48076088562799171875 6916547638319810124 2147483648 23804470043290889094 0 (by decide +kernel)⟩

private def data277_2_s1 : {v : ℕ // Piece 48076088562799171875 23804470043290889094 2147483648 5594426888093266539 v} :=
  ⟨1, certify 48076088562799171875 23804470043290889094 2147483648 5594426888093266539 1 (by decide +kernel)⟩

private def data277_2_s2 : {v : ℕ // Piece 48076088562799171875 5594426888093266539 2147483648 17703794222216996709 v} :=
  ⟨0, certify 48076088562799171875 5594426888093266539 2147483648 17703794222216996709 0 (by decide +kernel)⟩

private def data277_2_s3 : {v : ℕ // Piece 48076088562799171875 17703794222216996709 2147483648 27362438619047698854 v} :=
  ⟨1, certify 48076088562799171875 17703794222216996709 2147483648 27362438619047698854 1 (by decide +kernel)⟩

private def data277_2_s4 : {v : ℕ // Piece 48076088562799171875 27362438619047698854 2147483648 47103818416077194724 v} :=
  ⟨1, certify 48076088562799171875 27362438619047698854 2147483648 47103818416077194724 1 (by decide +kernel)⟩

private def data277_2_s5 : {v : ℕ // Piece 48076088562799171875 47103818416077194724 2147483648 5130751548630302319 v} :=
  ⟨1, certify 48076088562799171875 47103818416077194724 2147483648 5130751548630302319 1 (by decide +kernel)⟩

private def data277_2_s6 : {v : ℕ // Piece 48076088562799171875 5130751548630302319 2147483648 38373804531999410889 v} :=
  ⟨0, certify 48076088562799171875 5130751548630302319 2147483648 38373804531999410889 0 (by decide +kernel)⟩

private def data277_2_s7 : {v : ℕ // Piece 48076088562799171875 38373804531999410889 1930121817 12793074278651748258 v} :=
  ⟨0, certify 48076088562799171875 38373804531999410889 1930121817 12793074278651748258 0 (by decide +kernel)⟩

private def data277_2 : Record := (48076088562799171875, 6916547638319810124, 16962507353, 12793074278651748258, 0)

private def data277_2_cert : {o : Record // Valid o} :=
  ⟨data277_2, finish data277_2 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_2_s0.property data277_2_s1.property) data277_2_s2.property) data277_2_s3.property) data277_2_s4.property) data277_2_s5.property) data277_2_s6.property) data277_2_s7.property) (by decide +kernel)⟩

private def data277_3_s0 : {v : ℕ // Piece 48076088562799171875 39537269115912113918 2147483648 10865349460183539458 v} :=
  ⟨1, certify 48076088562799171875 39537269115912113918 2147483648 10865349460183539458 1 (by decide +kernel)⟩

private def data277_3_s1 : {v : ℕ // Piece 48076088562799171875 10865349460183539458 2147483648 47242939484597893073 v} :=
  ⟨0, certify 48076088562799171875 10865349460183539458 2147483648 47242939484597893073 0 (by decide +kernel)⟩

private def data277_3_s2 : {v : ℕ // Piece 48076088562799171875 47242939484597893073 2147483648 46630655051897467013 v} :=
  ⟨1, certify 48076088562799171875 47242939484597893073 2147483648 46630655051897467013 1 (by decide +kernel)⟩

private def data277_3_s3 : {v : ℕ // Piece 48076088562799171875 46630655051897467013 2147483648 5186799609459711653 v} :=
  ⟨0, certify 48076088562799171875 46630655051897467013 2147483648 5186799609459711653 0 (by decide +kernel)⟩

private def data277_3_s4 : {v : ℕ // Piece 48076088562799171875 5186799609459711653 2147483648 21659487052263197993 v} :=
  ⟨1, certify 48076088562799171875 5186799609459711653 2147483648 21659487052263197993 1 (by decide +kernel)⟩

private def data277_3_s5 : {v : ℕ // Piece 48076088562799171875 21659487052263197993 2147483648 14135096807295705158 v} :=
  ⟨0, certify 48076088562799171875 21659487052263197993 2147483648 14135096807295705158 0 (by decide +kernel)⟩

private def data277_3_s6 : {v : ℕ // Piece 48076088562799171875 14135096807295705158 2147483648 28202015155825761023 v} :=
  ⟨0, certify 48076088562799171875 14135096807295705158 2147483648 28202015155825761023 0 (by decide +kernel)⟩

private def data277_3_s7 : {v : ℕ // Piece 48076088562799171875 28202015155825761023 1930121817 36619110963794418406 v} :=
  ⟨0, certify 48076088562799171875 28202015155825761023 1930121817 36619110963794418406 0 (by decide +kernel)⟩

private def data277_3 : Record := (48076088562799171875, 39537269115912113918, 16962507353, 36619110963794418406, 1)

private def data277_3_cert : {o : Record // Valid o} :=
  ⟨data277_3, finish data277_3 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_3_s0.property data277_3_s1.property) data277_3_s2.property) data277_3_s3.property) data277_3_s4.property) data277_3_s5.property) data277_3_s6.property) data277_3_s7.property) (by decide +kernel)⟩

private def data277_4_s0 : {v : ℕ // Piece 48076088562799171875 26294426416221199271 2147483648 40080169570169178401 v} :=
  ⟨1, certify 48076088562799171875 26294426416221199271 2147483648 40080169570169178401 1 (by decide +kernel)⟩

private def data277_4_s1 : {v : ℕ // Piece 48076088562799171875 40080169570169178401 2147483648 38329188148881842681 v} :=
  ⟨0, certify 48076088562799171875 40080169570169178401 2147483648 38329188148881842681 0 (by decide +kernel)⟩

private def data277_4_s2 : {v : ℕ // Piece 48076088562799171875 38329188148881842681 2147483648 23842683726356787236 v} :=
  ⟨1, certify 48076088562799171875 38329188148881842681 2147483648 23842683726356787236 1 (by decide +kernel)⟩

private def data277_4_s3 : {v : ℕ // Piece 48076088562799171875 23842683726356787236 2147483648 24933003282041367191 v} :=
  ⟨0, certify 48076088562799171875 23842683726356787236 2147483648 24933003282041367191 0 (by decide +kernel)⟩

private def data277_4_s4 : {v : ℕ // Piece 48076088562799171875 24933003282041367191 2147483648 17147679925446841421 v} :=
  ⟨1, certify 48076088562799171875 24933003282041367191 2147483648 17147679925446841421 1 (by decide +kernel)⟩

private def data277_4_s5 : {v : ℕ // Piece 48076088562799171875 17147679925446841421 2147483648 45776425011381250676 v} :=
  ⟨1, certify 48076088562799171875 17147679925446841421 2147483648 45776425011381250676 1 (by decide +kernel)⟩

private def data277_4_s6 : {v : ℕ // Piece 48076088562799171875 45776425011381250676 2147483648 20643491981250905081 v} :=
  ⟨1, certify 48076088562799171875 45776425011381250676 2147483648 20643491981250905081 1 (by decide +kernel)⟩

private def data277_4_s7 : {v : ℕ // Piece 48076088562799171875 20643491981250905081 1930121817 38558193985672779082 v} :=
  ⟨0, certify 48076088562799171875 20643491981250905081 1930121817 38558193985672779082 0 (by decide +kernel)⟩

private def data277_4 : Record := (48076088562799171875, 26294426416221199271, 16962507353, 38558193985672779082, 1)

private def data277_4_cert : {o : Record // Valid o} :=
  ⟨data277_4, finish data277_4 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_4_s0.property data277_4_s1.property) data277_4_s2.property) data277_4_s3.property) data277_4_s4.property) data277_4_s5.property) data277_4_s6.property) data277_4_s7.property) (by decide +kernel)⟩

private def data277_5_s0 : {v : ℕ // Piece 48076088562799171875 23120839260446155347 2147483648 45633285374266538382 v} :=
  ⟨0, certify 48076088562799171875 23120839260446155347 2147483648 45633285374266538382 0 (by decide +kernel)⟩

private def data277_5_s1 : {v : ℕ // Piece 48076088562799171875 45633285374266538382 2147483648 37304523060374919342 v} :=
  ⟨0, certify 48076088562799171875 45633285374266538382 2147483648 37304523060374919342 0 (by decide +kernel)⟩

private def data277_5_s2 : {v : ℕ // Piece 48076088562799171875 37304523060374919342 2147483648 29486740376393317227 v} :=
  ⟨0, certify 48076088562799171875 37304523060374919342 2147483648 29486740376393317227 0 (by decide +kernel)⟩

private def data277_5_s3 : {v : ℕ // Piece 48076088562799171875 29486740376393317227 2147483648 23833339567293211662 v} :=
  ⟨0, certify 48076088562799171875 29486740376393317227 2147483648 23833339567293211662 0 (by decide +kernel)⟩

private def data277_5_s4 : {v : ℕ // Piece 48076088562799171875 23833339567293211662 2147483648 35754584179949846022 v} :=
  ⟨0, certify 48076088562799171875 23833339567293211662 2147483648 35754584179949846022 0 (by decide +kernel)⟩

private def data277_5_s5 : {v : ℕ // Piece 48076088562799171875 35754584179949846022 2147483648 9950271267042749307 v} :=
  ⟨0, certify 48076088562799171875 35754584179949846022 2147483648 9950271267042749307 0 (by decide +kernel)⟩

private def data277_5_s6 : {v : ℕ // Piece 48076088562799171875 9950271267042749307 2147483648 25383070947748586142 v} :=
  ⟨1, certify 48076088562799171875 9950271267042749307 2147483648 25383070947748586142 1 (by decide +kernel)⟩

private def data277_5_s7 : {v : ℕ // Piece 48076088562799171875 25383070947748586142 1930121817 8746836002787723099 v} :=
  ⟨0, certify 48076088562799171875 25383070947748586142 1930121817 8746836002787723099 0 (by decide +kernel)⟩

private def data277_5 : Record := (48076088562799171875, 23120839260446155347, 16962507353, 8746836002787723099, 1)

private def data277_5_cert : {o : Record // Valid o} :=
  ⟨data277_5, finish data277_5 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_5_s0.property data277_5_s1.property) data277_5_s2.property) data277_5_s3.property) data277_5_s4.property) data277_5_s5.property) data277_5_s6.property) data277_5_s7.property) (by decide +kernel)⟩

private def data277_6_s0 : {v : ℕ // Piece 48076088562799171875 38900109175073614129 2147483648 22265164232458093249 v} :=
  ⟨0, certify 48076088562799171875 38900109175073614129 2147483648 22265164232458093249 0 (by decide +kernel)⟩

private def data277_6_s1 : {v : ℕ // Piece 48076088562799171875 22265164232458093249 2147483648 33227945197587744094 v} :=
  ⟨1, certify 48076088562799171875 22265164232458093249 2147483648 33227945197587744094 1 (by decide +kernel)⟩

private def data277_6_s2 : {v : ℕ // Piece 48076088562799171875 33227945197587744094 2147483648 17496535282873365289 v} :=
  ⟨0, certify 48076088562799171875 33227945197587744094 2147483648 17496535282873365289 0 (by decide +kernel)⟩

private def data277_6_s3 : {v : ℕ // Piece 48076088562799171875 17496535282873365289 2147483648 8634489598426120459 v} :=
  ⟨0, certify 48076088562799171875 17496535282873365289 2147483648 8634489598426120459 0 (by decide +kernel)⟩

private def data277_6_s4 : {v : ℕ // Piece 48076088562799171875 8634489598426120459 2147483648 7982827375704738229 v} :=
  ⟨1, certify 48076088562799171875 8634489598426120459 2147483648 7982827375704738229 1 (by decide +kernel)⟩

private def data277_6_s5 : {v : ℕ // Piece 48076088562799171875 7982827375704738229 2147483648 1939740000708868474 v} :=
  ⟨0, certify 48076088562799171875 7982827375704738229 2147483648 1939740000708868474 0 (by decide +kernel)⟩

private def data277_6_s6 : {v : ℕ // Piece 48076088562799171875 1939740000708868474 2147483648 14610933329293829194 v} :=
  ⟨1, certify 48076088562799171875 1939740000708868474 2147483648 14610933329293829194 1 (by decide +kernel)⟩

private def data277_6_s7 : {v : ℕ // Piece 48076088562799171875 14610933329293829194 1930121817 41029324381643357468 v} :=
  ⟨0, certify 48076088562799171875 14610933329293829194 1930121817 41029324381643357468 0 (by decide +kernel)⟩

private def data277_6 : Record := (48076088562799171875, 38900109175073614129, 16962507353, 41029324381643357468, 1)

private def data277_6_cert : {o : Record // Valid o} :=
  ⟨data277_6, finish data277_6 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_6_s0.property data277_6_s1.property) data277_6_s2.property) data277_6_s3.property) data277_6_s4.property) data277_6_s5.property) data277_6_s6.property) data277_6_s7.property) (by decide +kernel)⟩

private def data277_7_s0 : {v : ℕ // Piece 48076088562799171875 31984020100925504203 2147483648 13978204385616988918 v} :=
  ⟨1, certify 48076088562799171875 31984020100925504203 2147483648 13978204385616988918 1 (by decide +kernel)⟩

private def data277_7_s1 : {v : ℕ // Piece 48076088562799171875 13978204385616988918 2147483648 21779745961702383208 v} :=
  ⟨1, certify 48076088562799171875 13978204385616988918 2147483648 21779745961702383208 1 (by decide +kernel)⟩

private def data277_7_s2 : {v : ℕ // Piece 48076088562799171875 21779745961702383208 2147483648 35321738346897393073 v} :=
  ⟨1, certify 48076088562799171875 21779745961702383208 2147483648 35321738346897393073 1 (by decide +kernel)⟩

private def data277_7_s3 : {v : ℕ // Piece 48076088562799171875 35321738346897393073 2147483648 28307719163194560763 v} :=
  ⟨1, certify 48076088562799171875 35321738346897393073 2147483648 28307719163194560763 1 (by decide +kernel)⟩

private def data277_7_s4 : {v : ℕ // Piece 48076088562799171875 28307719163194560763 2147483648 11276396943179149153 v} :=
  ⟨1, certify 48076088562799171875 28307719163194560763 2147483648 11276396943179149153 1 (by decide +kernel)⟩

private def data277_7_s5 : {v : ℕ // Piece 48076088562799171875 11276396943179149153 2147483648 47428470714998479243 v} :=
  ⟨1, certify 48076088562799171875 11276396943179149153 2147483648 47428470714998479243 1 (by decide +kernel)⟩

private def data277_7_s6 : {v : ℕ // Piece 48076088562799171875 47428470714998479243 2147483648 33960053061612548908 v} :=
  ⟨0, certify 48076088562799171875 47428470714998479243 2147483648 33960053061612548908 0 (by decide +kernel)⟩

private def data277_7_s7 : {v : ℕ // Piece 48076088562799171875 33960053061612548908 1930121817 22864179529342147376 v} :=
  ⟨1, certify 48076088562799171875 33960053061612548908 1930121817 22864179529342147376 1 (by decide +kernel)⟩

private def data277_7 : Record := (48076088562799171875, 31984020100925504203, 16962507353, 22864179529342147376, 1)

private def data277_7_cert : {o : Record // Valid o} :=
  ⟨data277_7, finish data277_7 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_7_s0.property data277_7_s1.property) data277_7_s2.property) data277_7_s3.property) data277_7_s4.property) data277_7_s5.property) data277_7_s6.property) data277_7_s7.property) (by decide +kernel)⟩

private def data277_8_s0 : {v : ℕ // Piece 48076088562799171875 35549670180502834281 2147483648 41763336164300392461 v} :=
  ⟨1, certify 48076088562799171875 35549670180502834281 2147483648 41763336164300392461 1 (by decide +kernel)⟩

private def data277_8_s1 : {v : ℕ // Piece 48076088562799171875 41763336164300392461 2147483648 27653154546290729166 v} :=
  ⟨0, certify 48076088562799171875 41763336164300392461 2147483648 27653154546290729166 0 (by decide +kernel)⟩

private def data277_8_s2 : {v : ℕ // Piece 48076088562799171875 27653154546290729166 2147483648 31472594032105037646 v} :=
  ⟨0, certify 48076088562799171875 27653154546290729166 2147483648 31472594032105037646 0 (by decide +kernel)⟩

private def data277_8_s3 : {v : ℕ // Piece 48076088562799171875 31472594032105037646 2147483648 35319755659142058651 v} :=
  ⟨0, certify 48076088562799171875 31472594032105037646 2147483648 35319755659142058651 0 (by decide +kernel)⟩

private def data277_8_s4 : {v : ℕ // Piece 48076088562799171875 35319755659142058651 2147483648 25123799360079083556 v} :=
  ⟨1, certify 48076088562799171875 35319755659142058651 2147483648 25123799360079083556 1 (by decide +kernel)⟩

private def data277_8_s5 : {v : ℕ // Piece 48076088562799171875 25123799360079083556 2147483648 13358926499676113736 v} :=
  ⟨1, certify 48076088562799171875 25123799360079083556 2147483648 13358926499676113736 1 (by decide +kernel)⟩

private def data277_8_s6 : {v : ℕ // Piece 48076088562799171875 13358926499676113736 2147483648 37047828583183426191 v} :=
  ⟨0, certify 48076088562799171875 13358926499676113736 2147483648 37047828583183426191 0 (by decide +kernel)⟩

private def data277_8_s7 : {v : ℕ // Piece 48076088562799171875 37047828583183426191 1930121817 40503525133827234627 v} :=
  ⟨1, certify 48076088562799171875 37047828583183426191 1930121817 40503525133827234627 1 (by decide +kernel)⟩

private def data277_8 : Record := (48076088562799171875, 35549670180502834281, 16962507353, 40503525133827234627, 0)

private def data277_8_cert : {o : Record // Valid o} :=
  ⟨data277_8, finish data277_8 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_8_s0.property data277_8_s1.property) data277_8_s2.property) data277_8_s3.property) data277_8_s4.property) data277_8_s5.property) data277_8_s6.property) data277_8_s7.property) (by decide +kernel)⟩

private def data277_9_s0 : {v : ℕ // Piece 48076088562799171875 185405074593035042 2147483648 34119157628001963302 v} :=
  ⟨0, certify 48076088562799171875 185405074593035042 2147483648 34119157628001963302 0 (by decide +kernel)⟩

private def data277_9_s1 : {v : ℕ // Piece 48076088562799171875 34119157628001963302 2147483648 28407219671705096237 v} :=
  ⟨0, certify 48076088562799171875 34119157628001963302 2147483648 28407219671705096237 0 (by decide +kernel)⟩

private def data277_9_s2 : {v : ℕ // Piece 48076088562799171875 28407219671705096237 2147483648 7604981674356452222 v} :=
  ⟨0, certify 48076088562799171875 28407219671705096237 2147483648 7604981674356452222 0 (by decide +kernel)⟩

private def data277_9_s3 : {v : ℕ // Piece 48076088562799171875 7604981674356452222 2147483648 14776412779311257132 v} :=
  ⟨1, certify 48076088562799171875 7604981674356452222 2147483648 14776412779311257132 1 (by decide +kernel)⟩

private def data277_9_s4 : {v : ℕ // Piece 48076088562799171875 14776412779311257132 2147483648 42883273266791341217 v} :=
  ⟨1, certify 48076088562799171875 14776412779311257132 2147483648 42883273266791341217 1 (by decide +kernel)⟩

private def data277_9_s5 : {v : ℕ // Piece 48076088562799171875 42883273266791341217 2147483648 9336327564554301602 v} :=
  ⟨0, certify 48076088562799171875 42883273266791341217 2147483648 9336327564554301602 0 (by decide +kernel)⟩

private def data277_9_s6 : {v : ℕ // Piece 48076088562799171875 9336327564554301602 2147483648 19696975901589852287 v} :=
  ⟨1, certify 48076088562799171875 9336327564554301602 2147483648 19696975901589852287 1 (by decide +kernel)⟩

private def data277_9_s7 : {v : ℕ // Piece 48076088562799171875 19696975901589852287 1930121817 9266178798246856789 v} :=
  ⟨1, certify 48076088562799171875 19696975901589852287 1930121817 9266178798246856789 1 (by decide +kernel)⟩

private def data277_9 : Record := (48076088562799171875, 185405074593035042, 16962507353, 9266178798246856789, 0)

private def data277_9_cert : {o : Record // Valid o} :=
  ⟨data277_9, finish data277_9 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_9_s0.property data277_9_s1.property) data277_9_s2.property) data277_9_s3.property) data277_9_s4.property) data277_9_s5.property) data277_9_s6.property) data277_9_s7.property) (by decide +kernel)⟩

private def data277_10_s0 : {v : ℕ // Piece 48076088562799171875 11910390639563968244 2147483648 4042330443485167064 v} :=
  ⟨0, certify 48076088562799171875 11910390639563968244 2147483648 4042330443485167064 0 (by decide +kernel)⟩

private def data277_10_s1 : {v : ℕ // Piece 48076088562799171875 4042330443485167064 2147483648 2456731954926906734 v} :=
  ⟨1, certify 48076088562799171875 4042330443485167064 2147483648 2456731954926906734 1 (by decide +kernel)⟩

private def data277_10_s2 : {v : ℕ // Piece 48076088562799171875 2456731954926906734 2147483648 16778313658854684629 v} :=
  ⟨1, certify 48076088562799171875 2456731954926906734 2147483648 16778313658854684629 1 (by decide +kernel)⟩

private def data277_10_s3 : {v : ℕ // Piece 48076088562799171875 16778313658854684629 2147483648 9815091545238247499 v} :=
  ⟨1, certify 48076088562799171875 16778313658854684629 2147483648 9815091545238247499 1 (by decide +kernel)⟩

private def data277_10_s4 : {v : ℕ // Piece 48076088562799171875 9815091545238247499 2147483648 19045016106187338344 v} :=
  ⟨1, certify 48076088562799171875 9815091545238247499 2147483648 19045016106187338344 1 (by decide +kernel)⟩

private def data277_10_s5 : {v : ℕ // Piece 48076088562799171875 19045016106187338344 2147483648 10334514049800287039 v} :=
  ⟨1, certify 48076088562799171875 19045016106187338344 2147483648 10334514049800287039 1 (by decide +kernel)⟩

private def data277_10_s6 : {v : ℕ // Piece 48076088562799171875 10334514049800287039 2147483648 24680086244561475959 v} :=
  ⟨0, certify 48076088562799171875 10334514049800287039 2147483648 24680086244561475959 0 (by decide +kernel)⟩

private def data277_10_s7 : {v : ℕ // Piece 48076088562799171875 24680086244561475959 1930121817 31908583997979207673 v} :=
  ⟨1, certify 48076088562799171875 24680086244561475959 1930121817 31908583997979207673 1 (by decide +kernel)⟩

private def data277_10 : Record := (48076088562799171875, 11910390639563968244, 16962507353, 31908583997979207673, 0)

private def data277_10_cert : {o : Record // Valid o} :=
  ⟨data277_10, finish data277_10 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_10_s0.property data277_10_s1.property) data277_10_s2.property) data277_10_s3.property) data277_10_s4.property) data277_10_s5.property) data277_10_s6.property) data277_10_s7.property) (by decide +kernel)⟩

private def data277_11_s0 : {v : ℕ // Piece 48076088562799171875 45420794790071191008 2147483648 11040134214743906748 v} :=
  ⟨0, certify 48076088562799171875 45420794790071191008 2147483648 11040134214743906748 0 (by decide +kernel)⟩

private def data277_11_s1 : {v : ℕ // Piece 48076088562799171875 11040134214743906748 2147483648 14593457181696847188 v} :=
  ⟨1, certify 48076088562799171875 11040134214743906748 2147483648 14593457181696847188 1 (by decide +kernel)⟩

private def data277_11_s2 : {v : ℕ // Piece 48076088562799171875 14593457181696847188 2147483648 47848768364901109578 v} :=
  ⟨1, certify 48076088562799171875 14593457181696847188 2147483648 47848768364901109578 1 (by decide +kernel)⟩

private def data277_11_s3 : {v : ℕ // Piece 48076088562799171875 47848768364901109578 2147483648 29712365719228521168 v} :=
  ⟨0, certify 48076088562799171875 47848768364901109578 2147483648 29712365719228521168 0 (by decide +kernel)⟩

private def data277_11_s4 : {v : ℕ // Piece 48076088562799171875 29712365719228521168 2147483648 33153959026438382958 v} :=
  ⟨1, certify 48076088562799171875 29712365719228521168 2147483648 33153959026438382958 1 (by decide +kernel)⟩

private def data277_11_s5 : {v : ℕ // Piece 48076088562799171875 33153959026438382958 2147483648 4757793122358104073 v} :=
  ⟨1, certify 48076088562799171875 33153959026438382958 2147483648 4757793122358104073 1 (by decide +kernel)⟩

private def data277_11_s6 : {v : ℕ // Piece 48076088562799171875 4757793122358104073 2147483648 47303611754410742388 v} :=
  ⟨0, certify 48076088562799171875 4757793122358104073 2147483648 47303611754410742388 0 (by decide +kernel)⟩

private def data277_11_s7 : {v : ℕ // Piece 48076088562799171875 47303611754410742388 1930121817 7164547019695419186 v} :=
  ⟨1, certify 48076088562799171875 47303611754410742388 1930121817 7164547019695419186 1 (by decide +kernel)⟩

private def data277_11 : Record := (48076088562799171875, 45420794790071191008, 16962507353, 7164547019695419186, 1)

private def data277_11_cert : {o : Record // Valid o} :=
  ⟨data277_11, finish data277_11 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_11_s0.property data277_11_s1.property) data277_11_s2.property) data277_11_s3.property) data277_11_s4.property) data277_11_s5.property) data277_11_s6.property) data277_11_s7.property) (by decide +kernel)⟩

private def data277_12_s0 : {v : ℕ // Piece 48076088562799171875 19080532620726742021 2147483648 32285419395019894276 v} :=
  ⟨0, certify 48076088562799171875 19080532620726742021 2147483648 32285419395019894276 0 (by decide +kernel)⟩

private def data277_12_s1 : {v : ℕ // Piece 48076088562799171875 32285419395019894276 2147483648 12765585498966987931 v} :=
  ⟨1, certify 48076088562799171875 32285419395019894276 2147483648 12765585498966987931 1 (by decide +kernel)⟩

private def data277_12_s2 : {v : ℕ // Piece 48076088562799171875 12765585498966987931 2147483648 10947374282722336861 v} :=
  ⟨0, certify 48076088562799171875 12765585498966987931 2147483648 10947374282722336861 0 (by decide +kernel)⟩

private def data277_12_s3 : {v : ℕ // Piece 48076088562799171875 10947374282722336861 2147483648 34388591610881639941 v} :=
  ⟨1, certify 48076088562799171875 10947374282722336861 2147483648 34388591610881639941 1 (by decide +kernel)⟩

private def data277_12_s4 : {v : ℕ // Piece 48076088562799171875 34388591610881639941 2147483648 37885740573553140421 v} :=
  ⟨1, certify 48076088562799171875 34388591610881639941 2147483648 37885740573553140421 1 (by decide +kernel)⟩

private def data277_12_s5 : {v : ℕ // Piece 48076088562799171875 37885740573553140421 2147483648 45142839684633988426 v} :=
  ⟨0, certify 48076088562799171875 37885740573553140421 2147483648 45142839684633988426 0 (by decide +kernel)⟩

private def data277_12_s6 : {v : ℕ // Piece 48076088562799171875 45142839684633988426 2147483648 35893100710589962831 v} :=
  ⟨1, certify 48076088562799171875 45142839684633988426 2147483648 35893100710589962831 1 (by decide +kernel)⟩

private def data277_12_s7 : {v : ℕ // Piece 48076088562799171875 35893100710589962831 1930121817 43180444495479749582 v} :=
  ⟨1, certify 48076088562799171875 35893100710589962831 1930121817 43180444495479749582 1 (by decide +kernel)⟩

private def data277_12 : Record := (48076088562799171875, 19080532620726742021, 16962507353, 43180444495479749582, 1)

private def data277_12_cert : {o : Record // Valid o} :=
  ⟨data277_12, finish data277_12 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_12_s0.property data277_12_s1.property) data277_12_s2.property) data277_12_s3.property) data277_12_s4.property) data277_12_s5.property) data277_12_s6.property) data277_12_s7.property) (by decide +kernel)⟩

private def data277_13_s0 : {v : ℕ // Piece 48076088562799171875 15196858370180001847 2147483648 28009813580804029882 v} :=
  ⟨1, certify 48076088562799171875 15196858370180001847 2147483648 28009813580804029882 1 (by decide +kernel)⟩

private def data277_13_s1 : {v : ℕ // Piece 48076088562799171875 28009813580804029882 2147483648 3915802705437999592 v} :=
  ⟨0, certify 48076088562799171875 28009813580804029882 2147483648 3915802705437999592 0 (by decide +kernel)⟩

private def data277_13_s2 : {v : ℕ // Piece 48076088562799171875 3915802705437999592 2147483648 37577816355116523727 v} :=
  ⟨0, certify 48076088562799171875 3915802705437999592 2147483648 37577816355116523727 0 (by decide +kernel)⟩

private def data277_13_s3 : {v : ℕ // Piece 48076088562799171875 37577816355116523727 2147483648 37410757399601113162 v} :=
  ⟨0, certify 48076088562799171875 37577816355116523727 2147483648 37410757399601113162 0 (by decide +kernel)⟩

private def data277_13_s4 : {v : ℕ // Piece 48076088562799171875 37410757399601113162 2147483648 16155018838141933147 v} :=
  ⟨0, certify 48076088562799171875 37410757399601113162 2147483648 16155018838141933147 0 (by decide +kernel)⟩

private def data277_13_s5 : {v : ℕ // Piece 48076088562799171875 16155018838141933147 2147483648 41065055210780872057 v} :=
  ⟨0, certify 48076088562799171875 16155018838141933147 2147483648 41065055210780872057 0 (by decide +kernel)⟩

private def data277_13_s6 : {v : ℕ // Piece 48076088562799171875 41065055210780872057 2147483648 46237900911284703892 v} :=
  ⟨0, certify 48076088562799171875 41065055210780872057 2147483648 46237900911284703892 0 (by decide +kernel)⟩

private def data277_13_s7 : {v : ℕ // Piece 48076088562799171875 46237900911284703892 1930121817 12795213516987466724 v} :=
  ⟨0, certify 48076088562799171875 46237900911284703892 1930121817 12795213516987466724 0 (by decide +kernel)⟩

private def data277_13 : Record := (48076088562799171875, 15196858370180001847, 16962507353, 12795213516987466724, 1)

private def data277_13_cert : {o : Record // Valid o} :=
  ⟨data277_13, finish data277_13 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_13_s0.property data277_13_s1.property) data277_13_s2.property) data277_13_s3.property) data277_13_s4.property) data277_13_s5.property) data277_13_s6.property) data277_13_s7.property) (by decide +kernel)⟩

private def data277_14_s0 : {v : ℕ // Piece 48076088562799171875 24753482191441769379 2147483648 18834867465269702874 v} :=
  ⟨1, certify 48076088562799171875 24753482191441769379 2147483648 18834867465269702874 1 (by decide +kernel)⟩

private def data277_14_s1 : {v : ℕ // Piece 48076088562799171875 18834867465269702874 2147483648 34679172831115751844 v} :=
  ⟨1, certify 48076088562799171875 18834867465269702874 2147483648 34679172831115751844 1 (by decide +kernel)⟩

private def data277_14_s2 : {v : ℕ // Piece 48076088562799171875 34679172831115751844 2147483648 33081034055746761789 v} :=
  ⟨0, certify 48076088562799171875 34679172831115751844 2147483648 33081034055746761789 0 (by decide +kernel)⟩

private def data277_14_s3 : {v : ℕ // Piece 48076088562799171875 33081034055746761789 2147483648 39599200128693990084 v} :=
  ⟨1, certify 48076088562799171875 33081034055746761789 2147483648 39599200128693990084 1 (by decide +kernel)⟩

private def data277_14_s4 : {v : ℕ // Piece 48076088562799171875 39599200128693990084 2147483648 29687363318319212229 v} :=
  ⟨0, certify 48076088562799171875 39599200128693990084 2147483648 29687363318319212229 0 (by decide +kernel)⟩

private def data277_14_s5 : {v : ℕ // Piece 48076088562799171875 29687363318319212229 2147483648 7663334730142156224 v} :=
  ⟨0, certify 48076088562799171875 29687363318319212229 2147483648 7663334730142156224 0 (by decide +kernel)⟩

private def data277_14_s6 : {v : ℕ // Piece 48076088562799171875 7663334730142156224 2147483648 10856003751264577569 v} :=
  ⟨0, certify 48076088562799171875 7663334730142156224 2147483648 10856003751264577569 0 (by decide +kernel)⟩

private def data277_14_s7 : {v : ℕ // Piece 48076088562799171875 10856003751264577569 1930121817 14191840163841099843 v} :=
  ⟨0, certify 48076088562799171875 10856003751264577569 1930121817 14191840163841099843 0 (by decide +kernel)⟩

private def data277_14 : Record := (48076088562799171875, 24753482191441769379, 16962507353, 14191840163841099843, 1)

private def data277_14_cert : {o : Record // Valid o} :=
  ⟨data277_14, finish data277_14 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_14_s0.property data277_14_s1.property) data277_14_s2.property) data277_14_s3.property) data277_14_s4.property) data277_14_s5.property) data277_14_s6.property) data277_14_s7.property) (by decide +kernel)⟩

private def data277_15_s0 : {v : ℕ // Piece 48076088562799171875 12630470814239745953 2147483648 12623420669622889418 v} :=
  ⟨1, certify 48076088562799171875 12630470814239745953 2147483648 12623420669622889418 1 (by decide +kernel)⟩

private def data277_15_s1 : {v : ℕ // Piece 48076088562799171875 12623420669622889418 2147483648 45568136807930517458 v} :=
  ⟨1, certify 48076088562799171875 12623420669622889418 2147483648 45568136807930517458 1 (by decide +kernel)⟩

private def data277_15_s2 : {v : ℕ // Piece 48076088562799171875 45568136807930517458 2147483648 14402557055059476698 v} :=
  ⟨0, certify 48076088562799171875 45568136807930517458 2147483648 14402557055059476698 0 (by decide +kernel)⟩

private def data277_15_s3 : {v : ℕ // Piece 48076088562799171875 14402557055059476698 2147483648 15496797784736762513 v} :=
  ⟨1, certify 48076088562799171875 14402557055059476698 2147483648 15496797784736762513 1 (by decide +kernel)⟩

private def data277_15_s4 : {v : ℕ // Piece 48076088562799171875 15496797784736762513 2147483648 5644776230969044028 v} :=
  ⟨1, certify 48076088562799171875 15496797784736762513 2147483648 5644776230969044028 1 (by decide +kernel)⟩

private def data277_15_s5 : {v : ℕ // Piece 48076088562799171875 5644776230969044028 2147483648 12535126334445017243 v} :=
  ⟨0, certify 48076088562799171875 5644776230969044028 2147483648 12535126334445017243 0 (by decide +kernel)⟩

private def data277_15_s6 : {v : ℕ // Piece 48076088562799171875 12535126334445017243 2147483648 8332148205386508158 v} :=
  ⟨0, certify 48076088562799171875 12535126334445017243 2147483648 8332148205386508158 0 (by decide +kernel)⟩

private def data277_15_s7 : {v : ℕ // Piece 48076088562799171875 8332148205386508158 1930121817 24086315998648572751 v} :=
  ⟨0, certify 48076088562799171875 8332148205386508158 1930121817 24086315998648572751 0 (by decide +kernel)⟩

private def data277_15 : Record := (48076088562799171875, 12630470814239745953, 16962507353, 24086315998648572751, 0)

private def data277_15_cert : {o : Record // Valid o} :=
  ⟨data277_15, finish data277_15 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_15_s0.property data277_15_s1.property) data277_15_s2.property) data277_15_s3.property) data277_15_s4.property) data277_15_s5.property) data277_15_s6.property) data277_15_s7.property) (by decide +kernel)⟩

private def data277_16_s0 : {v : ℕ // Piece 48076088562799171875 30153844433138111651 2147483648 40003103635667804681 v} :=
  ⟨0, certify 48076088562799171875 30153844433138111651 2147483648 40003103635667804681 0 (by decide +kernel)⟩

private def data277_16_s1 : {v : ℕ // Piece 48076088562799171875 40003103635667804681 2147483648 25642174433248827986 v} :=
  ⟨1, certify 48076088562799171875 40003103635667804681 2147483648 25642174433248827986 1 (by decide +kernel)⟩

private def data277_16_s2 : {v : ℕ // Piece 48076088562799171875 25642174433248827986 2147483648 46240544774716552316 v} :=
  ⟨1, certify 48076088562799171875 25642174433248827986 2147483648 46240544774716552316 1 (by decide +kernel)⟩

private def data277_16_s3 : {v : ℕ // Piece 48076088562799171875 46240544774716552316 2147483648 23896418670058033421 v} :=
  ⟨1, certify 48076088562799171875 46240544774716552316 2147483648 23896418670058033421 1 (by decide +kernel)⟩

private def data277_16_s4 : {v : ℕ // Piece 48076088562799171875 23896418670058033421 2147483648 1220309650045187051 v} :=
  ⟨1, certify 48076088562799171875 23896418670058033421 2147483648 1220309650045187051 1 (by decide +kernel)⟩

private def data277_16_s5 : {v : ℕ // Piece 48076088562799171875 1220309650045187051 2147483648 42477892642688323331 v} :=
  ⟨1, certify 48076088562799171875 1220309650045187051 2147483648 42477892642688323331 1 (by decide +kernel)⟩

private def data277_16_s6 : {v : ℕ // Piece 48076088562799171875 42477892642688323331 2147483648 40973850090497524886 v} :=
  ⟨1, certify 48076088562799171875 42477892642688323331 2147483648 40973850090497524886 1 (by decide +kernel)⟩

private def data277_16_s7 : {v : ℕ // Piece 48076088562799171875 40973850090497524886 1930121817 46642114954969240042 v} :=
  ⟨0, certify 48076088562799171875 40973850090497524886 1930121817 46642114954969240042 0 (by decide +kernel)⟩

private def data277_16 : Record := (48076088562799171875, 30153844433138111651, 16962507353, 46642114954969240042, 0)

private def data277_16_cert : {o : Record // Valid o} :=
  ⟨data277_16, finish data277_16 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_16_s0.property data277_16_s1.property) data277_16_s2.property) data277_16_s3.property) data277_16_s4.property) data277_16_s5.property) data277_16_s6.property) data277_16_s7.property) (by decide +kernel)⟩

private def data277_17_s0 : {v : ℕ // Piece 48076088562799171875 27322099903772549757 2147483648 4116467993040053217 v} :=
  ⟨0, certify 48076088562799171875 27322099903772549757 2147483648 4116467993040053217 0 (by decide +kernel)⟩

private def data277_17_s1 : {v : ℕ // Piece 48076088562799171875 4116467993040053217 2147483648 23734182170790186102 v} :=
  ⟨0, certify 48076088562799171875 4116467993040053217 2147483648 23734182170790186102 0 (by decide +kernel)⟩

private def data277_17_s2 : {v : ℕ // Piece 48076088562799171875 23734182170790186102 2147483648 6807570004838724912 v} :=
  ⟨0, certify 48076088562799171875 23734182170790186102 2147483648 6807570004838724912 0 (by decide +kernel)⟩

private def data277_17_s3 : {v : ℕ // Piece 48076088562799171875 6807570004838724912 2147483648 35072151647076647397 v} :=
  ⟨1, certify 48076088562799171875 6807570004838724912 2147483648 35072151647076647397 1 (by decide +kernel)⟩

private def data277_17_s4 : {v : ℕ // Piece 48076088562799171875 35072151647076647397 2147483648 36273001299493076307 v} :=
  ⟨0, certify 48076088562799171875 35072151647076647397 2147483648 36273001299493076307 0 (by decide +kernel)⟩

private def data277_17_s5 : {v : ℕ // Piece 48076088562799171875 36273001299493076307 2147483648 44744223679368895017 v} :=
  ⟨0, certify 48076088562799171875 36273001299493076307 2147483648 44744223679368895017 0 (by decide +kernel)⟩

private def data277_17_s6 : {v : ℕ // Piece 48076088562799171875 44744223679368895017 2147483648 6212745771138753777 v} :=
  ⟨1, certify 48076088562799171875 44744223679368895017 2147483648 6212745771138753777 1 (by decide +kernel)⟩

private def data277_17_s7 : {v : ℕ // Piece 48076088562799171875 6212745771138753777 1930121817 25957405671366622194 v} :=
  ⟨1, certify 48076088562799171875 6212745771138753777 1930121817 25957405671366622194 1 (by decide +kernel)⟩

private def data277_17 : Record := (48076088562799171875, 27322099903772549757, 16962507353, 25957405671366622194, 1)

private def data277_17_cert : {o : Record // Valid o} :=
  ⟨data277_17, finish data277_17 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_17_s0.property data277_17_s1.property) data277_17_s2.property) data277_17_s3.property) data277_17_s4.property) data277_17_s5.property) data277_17_s6.property) data277_17_s7.property) (by decide +kernel)⟩

private def data277_18_s0 : {v : ℕ // Piece 48076088562799171875 30574710802625381874 2147483648 3985156699562113344 v} :=
  ⟨0, certify 48076088562799171875 30574710802625381874 2147483648 3985156699562113344 0 (by decide +kernel)⟩

private def data277_18_s1 : {v : ℕ // Piece 48076088562799171875 3985156699562113344 2147483648 171770415040718289 v} :=
  ⟨1, certify 48076088562799171875 3985156699562113344 2147483648 171770415040718289 1 (by decide +kernel)⟩

private def data277_18_s2 : {v : ℕ // Piece 48076088562799171875 171770415040718289 2147483648 48012132577758110334 v} :=
  ⟨1, certify 48076088562799171875 171770415040718289 2147483648 48012132577758110334 1 (by decide +kernel)⟩

private def data277_18_s3 : {v : ℕ // Piece 48076088562799171875 48012132577758110334 2147483648 20531621496669971229 v} :=
  ⟨1, certify 48076088562799171875 48012132577758110334 2147483648 20531621496669971229 1 (by decide +kernel)⟩

private def data277_18_s4 : {v : ℕ // Piece 48076088562799171875 20531621496669971229 2147483648 21341837515463700849 v} :=
  ⟨0, certify 48076088562799171875 20531621496669971229 2147483648 21341837515463700849 0 (by decide +kernel)⟩

private def data277_18_s5 : {v : ℕ // Piece 48076088562799171875 21341837515463700849 2147483648 44185391922903648444 v} :=
  ⟨1, certify 48076088562799171875 21341837515463700849 2147483648 44185391922903648444 1 (by decide +kernel)⟩

private def data277_18_s6 : {v : ℕ // Piece 48076088562799171875 44185391922903648444 2147483648 10393595620768343889 v} :=
  ⟨0, certify 48076088562799171875 44185391922903648444 2147483648 10393595620768343889 0 (by decide +kernel)⟩

private def data277_18_s7 : {v : ℕ // Piece 48076088562799171875 10393595620768343889 1930121817 40280231746080596133 v} :=
  ⟨0, certify 48076088562799171875 10393595620768343889 1930121817 40280231746080596133 0 (by decide +kernel)⟩

private def data277_18 : Record := (48076088562799171875, 30574710802625381874, 16962507353, 40280231746080596133, 0)

private def data277_18_cert : {o : Record // Valid o} :=
  ⟨data277_18, finish data277_18 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_18_s0.property data277_18_s1.property) data277_18_s2.property) data277_18_s3.property) data277_18_s4.property) data277_18_s5.property) data277_18_s6.property) data277_18_s7.property) (by decide +kernel)⟩

private def data277_19_s0 : {v : ℕ // Piece 48076088562799171875 10628768869919441793 2147483648 2112409731191922333 v} :=
  ⟨0, certify 48076088562799171875 10628768869919441793 2147483648 2112409731191922333 0 (by decide +kernel)⟩

private def data277_19_s1 : {v : ℕ // Piece 48076088562799171875 2112409731191922333 2147483648 42435062930650605948 v} :=
  ⟨1, certify 48076088562799171875 2112409731191922333 2147483648 42435062930650605948 1 (by decide +kernel)⟩

private def data277_19_s2 : {v : ℕ // Piece 48076088562799171875 42435062930650605948 2147483648 47568609119310581763 v} :=
  ⟨1, certify 48076088562799171875 42435062930650605948 2147483648 47568609119310581763 1 (by decide +kernel)⟩

private def data277_19_s3 : {v : ℕ // Piece 48076088562799171875 47568609119310581763 2147483648 8747925699652143903 v} :=
  ⟨0, certify 48076088562799171875 47568609119310581763 2147483648 8747925699652143903 0 (by decide +kernel)⟩

private def data277_19_s4 : {v : ℕ // Piece 48076088562799171875 8747925699652143903 2147483648 21555601675486082118 v} :=
  ⟨1, certify 48076088562799171875 8747925699652143903 2147483648 21555601675486082118 1 (by decide +kernel)⟩

private def data277_19_s5 : {v : ℕ // Piece 48076088562799171875 21555601675486082118 2147483648 7809963440130503658 v} :=
  ⟨0, certify 48076088562799171875 21555601675486082118 2147483648 7809963440130503658 0 (by decide +kernel)⟩

private def data277_19_s6 : {v : ℕ // Piece 48076088562799171875 7809963440130503658 2147483648 20057073002789686398 v} :=
  ⟨0, certify 48076088562799171875 7809963440130503658 2147483648 20057073002789686398 0 (by decide +kernel)⟩

private def data277_19_s7 : {v : ℕ // Piece 48076088562799171875 20057073002789686398 1930121817 5132997093930920406 v} :=
  ⟨0, certify 48076088562799171875 20057073002789686398 1930121817 5132997093930920406 0 (by decide +kernel)⟩

private def data277_19 : Record := (48076088562799171875, 10628768869919441793, 16962507353, 5132997093930920406, 1)

private def data277_19_cert : {o : Record // Valid o} :=
  ⟨data277_19, finish data277_19 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_19_s0.property data277_19_s1.property) data277_19_s2.property) data277_19_s3.property) data277_19_s4.property) data277_19_s5.property) data277_19_s6.property) data277_19_s7.property) (by decide +kernel)⟩

private def data277_20_s0 : {v : ℕ // Piece 48076088562799171875 229567465280543400 2147483648 34412638695384667275 v} :=
  ⟨1, certify 48076088562799171875 229567465280543400 2147483648 34412638695384667275 1 (by decide +kernel)⟩

private def data277_20_s1 : {v : ℕ // Piece 48076088562799171875 34412638695384667275 2147483648 20966618470610507400 v} :=
  ⟨0, certify 48076088562799171875 34412638695384667275 2147483648 20966618470610507400 0 (by decide +kernel)⟩

private def data277_20_s2 : {v : ℕ // Piece 48076088562799171875 20966618470610507400 2147483648 23288755741598691900 v} :=
  ⟨1, certify 48076088562799171875 20966618470610507400 2147483648 23288755741598691900 1 (by decide +kernel)⟩

private def data277_20_s3 : {v : ℕ // Piece 48076088562799171875 23288755741598691900 2147483648 6091554886200114525 v} :=
  ⟨0, certify 48076088562799171875 23288755741598691900 2147483648 6091554886200114525 0 (by decide +kernel)⟩

private def data277_20_s4 : {v : ℕ // Piece 48076088562799171875 6091554886200114525 2147483648 8499399678934825275 v} :=
  ⟨0, certify 48076088562799171875 6091554886200114525 2147483648 8499399678934825275 0 (by decide +kernel)⟩

private def data277_20_s5 : {v : ℕ // Piece 48076088562799171875 8499399678934825275 2147483648 12069999448263624150 v} :=
  ⟨0, certify 48076088562799171875 8499399678934825275 2147483648 12069999448263624150 0 (by decide +kernel)⟩

private def data277_20_s6 : {v : ℕ // Piece 48076088562799171875 12069999448263624150 2147483648 33265012564539279900 v} :=
  ⟨0, certify 48076088562799171875 12069999448263624150 2147483648 33265012564539279900 0 (by decide +kernel)⟩

private def data277_20_s7 : {v : ℕ // Piece 48076088562799171875 33265012564539279900 1930121817 37185369926576499675 v} :=
  ⟨1, certify 48076088562799171875 33265012564539279900 1930121817 37185369926576499675 1 (by decide +kernel)⟩

private def data277_20 : Record := (48076088562799171875, 229567465280543400, 16962507353, 37185369926576499675, 1)

private def data277_20_cert : {o : Record // Valid o} :=
  ⟨data277_20, finish data277_20 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_20_s0.property data277_20_s1.property) data277_20_s2.property) data277_20_s3.property) data277_20_s4.property) data277_20_s5.property) data277_20_s6.property) data277_20_s7.property) (by decide +kernel)⟩

private def data277_21_s0 : {v : ℕ // Piece 48076088562799171875 25098052936060877625 2147483648 2460310707288784500 v} :=
  ⟨0, certify 48076088562799171875 25098052936060877625 2147483648 2460310707288784500 0 (by decide +kernel)⟩

private def data277_21_s1 : {v : ℕ // Piece 48076088562799171875 2460310707288784500 2147483648 21074275216347366375 v} :=
  ⟨1, certify 48076088562799171875 2460310707288784500 2147483648 21074275216347366375 1 (by decide +kernel)⟩

private def data277_21_s2 : {v : ℕ // Piece 48076088562799171875 21074275216347366375 2147483648 21798368310186763875 v} :=
  ⟨1, certify 48076088562799171875 21074275216347366375 2147483648 21798368310186763875 1 (by decide +kernel)⟩

private def data277_21_s3 : {v : ℕ // Piece 48076088562799171875 21798368310186763875 2147483648 31498845789454086375 v} :=
  ⟨1, certify 48076088562799171875 21798368310186763875 2147483648 31498845789454086375 1 (by decide +kernel)⟩

private def data277_21_s4 : {v : ℕ // Piece 48076088562799171875 31498845789454086375 2147483648 1733921673334193250 v} :=
  ⟨0, certify 48076088562799171875 31498845789454086375 2147483648 1733921673334193250 0 (by decide +kernel)⟩

private def data277_21_s5 : {v : ℕ // Piece 48076088562799171875 1733921673334193250 2147483648 8117446881875865750 v} :=
  ⟨0, certify 48076088562799171875 1733921673334193250 2147483648 8117446881875865750 0 (by decide +kernel)⟩

private def data277_21_s6 : {v : ℕ // Piece 48076088562799171875 8117446881875865750 2147483648 3040047213735666375 v} :=
  ⟨0, certify 48076088562799171875 8117446881875865750 2147483648 3040047213735666375 0 (by decide +kernel)⟩

private def data277_21_s7 : {v : ℕ // Piece 48076088562799171875 3040047213735666375 1930121817 3989116213200588375 v} :=
  ⟨1, certify 48076088562799171875 3040047213735666375 1930121817 3989116213200588375 1 (by decide +kernel)⟩

private def data277_21 : Record := (48076088562799171875, 25098052936060877625, 16962507353, 3989116213200588375, 0)

private def data277_21_cert : {o : Record // Valid o} :=
  ⟨data277_21, finish data277_21 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_21_s0.property data277_21_s1.property) data277_21_s2.property) data277_21_s3.property) data277_21_s4.property) data277_21_s5.property) data277_21_s6.property) data277_21_s7.property) (by decide +kernel)⟩

private def data277_22_s0 : {v : ℕ // Piece 48076088562799171875 25878923007573510000 2147483648 42234490209711200625 v} :=
  ⟨1, certify 48076088562799171875 25878923007573510000 2147483648 42234490209711200625 1 (by decide +kernel)⟩

private def data277_22_s1 : {v : ℕ // Piece 48076088562799171875 42234490209711200625 2147483648 25664328882542188125 v} :=
  ⟨0, certify 48076088562799171875 42234490209711200625 2147483648 25664328882542188125 0 (by decide +kernel)⟩

private def data277_22_s2 : {v : ℕ // Piece 48076088562799171875 25664328882542188125 2147483648 7148966771708488125 v} :=
  ⟨1, certify 48076088562799171875 25664328882542188125 2147483648 7148966771708488125 1 (by decide +kernel)⟩

private def data277_22_s3 : {v : ℕ // Piece 48076088562799171875 7148966771708488125 2147483648 5818324752210678750 v} :=
  ⟨1, certify 48076088562799171875 7148966771708488125 2147483648 5818324752210678750 1 (by decide +kernel)⟩

private def data277_22_s4 : {v : ℕ // Piece 48076088562799171875 5818324752210678750 2147483648 12454945255629135000 v} :=
  ⟨1, certify 48076088562799171875 5818324752210678750 2147483648 12454945255629135000 1 (by decide +kernel)⟩

private def data277_22_s5 : {v : ℕ // Piece 48076088562799171875 12454945255629135000 2147483648 26037411055650106875 v} :=
  ⟨0, certify 48076088562799171875 12454945255629135000 2147483648 26037411055650106875 0 (by decide +kernel)⟩

private def data277_22_s6 : {v : ℕ // Piece 48076088562799171875 26037411055650106875 2147483648 8227985455370047500 v} :=
  ⟨0, certify 48076088562799171875 26037411055650106875 2147483648 8227985455370047500 0 (by decide +kernel)⟩

private def data277_22_s7 : {v : ℕ // Piece 48076088562799171875 8227985455370047500 1930121817 8492152956645841875 v} :=
  ⟨1, certify 48076088562799171875 8227985455370047500 1930121817 8492152956645841875 1 (by decide +kernel)⟩

private def data277_22 : Record := (48076088562799171875, 25878923007573510000, 16962507353, 8492152956645841875, 1)

private def data277_22_cert : {o : Record // Valid o} :=
  ⟨data277_22, finish data277_22 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_22_s0.property data277_22_s1.property) data277_22_s2.property) data277_22_s3.property) data277_22_s4.property) data277_22_s5.property) data277_22_s6.property) data277_22_s7.property) (by decide +kernel)⟩

private def data277_23_s0 : {v : ℕ // Piece 48076088562799171875 10965118873887832500 2147483648 7004280823509729375 v} :=
  ⟨0, certify 48076088562799171875 10965118873887832500 2147483648 7004280823509729375 0 (by decide +kernel)⟩

private def data277_23_s1 : {v : ℕ // Piece 48076088562799171875 7004280823509729375 2147483648 12046484901349985625 v} :=
  ⟨0, certify 48076088562799171875 7004280823509729375 2147483648 12046484901349985625 0 (by decide +kernel)⟩

private def data277_23_s2 : {v : ℕ // Piece 48076088562799171875 12046484901349985625 2147483648 12886592986871257500 v} :=
  ⟨1, certify 48076088562799171875 12046484901349985625 2147483648 12886592986871257500 1 (by decide +kernel)⟩

private def data277_23_s3 : {v : ℕ // Piece 48076088562799171875 12886592986871257500 2147483648 42123805434355404375 v} :=
  ⟨0, certify 48076088562799171875 12886592986871257500 2147483648 42123805434355404375 0 (by decide +kernel)⟩

private def data277_23_s4 : {v : ℕ // Piece 48076088562799171875 42123805434355404375 2147483648 12196196169121676250 v} :=
  ⟨1, certify 48076088562799171875 42123805434355404375 2147483648 12196196169121676250 1 (by decide +kernel)⟩

private def data277_23_s5 : {v : ℕ // Piece 48076088562799171875 12196196169121676250 2147483648 2256477512521010625 v} :=
  ⟨1, certify 48076088562799171875 12196196169121676250 2147483648 2256477512521010625 1 (by decide +kernel)⟩

private def data277_23_s6 : {v : ℕ // Piece 48076088562799171875 2256477512521010625 2147483648 9554757673030329375 v} :=
  ⟨0, certify 48076088562799171875 2256477512521010625 2147483648 9554757673030329375 0 (by decide +kernel)⟩

private def data277_23_s7 : {v : ℕ // Piece 48076088562799171875 9554757673030329375 1930121817 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 9554757673030329375 1930121817 9868706842348777500 1 (by decide +kernel)⟩

private def data277_23 : Record := (48076088562799171875, 10965118873887832500, 16962507353, 9868706842348777500, 0)

private def data277_23_cert : {o : Record // Valid o} :=
  ⟨data277_23, finish data277_23 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_23_s0.property data277_23_s1.property) data277_23_s2.property) data277_23_s3.property) data277_23_s4.property) data277_23_s5.property) data277_23_s6.property) data277_23_s7.property) (by decide +kernel)⟩

private def data277_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data277_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data277_24_s2 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data277_24_s3 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data277_24_s4 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data277_24_s5 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data277_24_s6 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data277_24_s7 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 1930121817 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 1930121817 36981606586768593750 0 (by decide +kernel)⟩

private def data277_24 : Record := (48076088562799171875, 22188963952061156250, 16962507353, 36981606586768593750, 1)

private def data277_24_cert : {o : Record // Valid o} :=
  ⟨data277_24, finish data277_24 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data277_24_s0.property data277_24_s1.property) data277_24_s2.property) data277_24_s3.property) data277_24_s4.property) data277_24_s5.property) data277_24_s6.property) data277_24_s7.property) (by decide +kernel)⟩


private def runs277 : List Record := [data277_0, data277_1, data277_2, data277_3, data277_4, data277_5, data277_6, data277_7, data277_8, data277_9, data277_10, data277_11, data277_12, data277_13, data277_14, data277_15, data277_16, data277_17, data277_18, data277_19, data277_20, data277_21, data277_22, data277_23, data277_24]

private lemma cert277 : ∀ o ∈ runs277, Valid o :=
  valid_cons (o := data277_0) data277_0_cert.property (
    valid_cons (o := data277_1) data277_1_cert.property (
    valid_cons (o := data277_2) data277_2_cert.property (
    valid_cons (o := data277_3) data277_3_cert.property (
    valid_cons (o := data277_4) data277_4_cert.property (
    valid_cons (o := data277_5) data277_5_cert.property (
    valid_cons (o := data277_6) data277_6_cert.property (
    valid_cons (o := data277_7) data277_7_cert.property (
    valid_cons (o := data277_8) data277_8_cert.property (
    valid_cons (o := data277_9) data277_9_cert.property (
    valid_cons (o := data277_10) data277_10_cert.property (
    valid_cons (o := data277_11) data277_11_cert.property (
    valid_cons (o := data277_12) data277_12_cert.property (
    valid_cons (o := data277_13) data277_13_cert.property (
    valid_cons (o := data277_14) data277_14_cert.property (
    valid_cons (o := data277_15) data277_15_cert.property (
    valid_cons (o := data277_16) data277_16_cert.property (
    valid_cons (o := data277_17) data277_17_cert.property (
    valid_cons (o := data277_18) data277_18_cert.property (
    valid_cons (o := data277_19) data277_19_cert.property (
    valid_cons (o := data277_20) data277_20_cert.property (
    valid_cons (o := data277_21) data277_21_cert.property (
    valid_cons (o := data277_22) data277_22_cert.property (
    valid_cons (o := data277_23) data277_23_cert.property (
    valid_cons (o := data277_24) data277_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row277 : Covered 277 :=
  col26 277 (by decide) runs277 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert277 (by decide +kernel)

private def data293_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data293_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data293_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data293_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data293_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 2147483648 560503442965931026 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 2147483648 560503442965931026 0 (by decide +kernel)⟩

private def data293_0_s5 : {v : ℕ // Piece 3698160658676859375 560503442965931026 2147483648 3521299293342533431 v} :=
  ⟨0, certify 3698160658676859375 560503442965931026 2147483648 3521299293342533431 0 (by decide +kernel)⟩

private def data293_0_s6 : {v : ℕ // Piece 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 v} :=
  ⟨0, certify 3698160658676859375 3521299293342533431 2147483648 1163636317886716111 0 (by decide +kernel)⟩

private def data293_0_s7 : {v : ℕ // Piece 3698160658676859375 1163636317886716111 2147483648 548009436790240441 v} :=
  ⟨1, certify 3698160658676859375 1163636317886716111 2147483648 548009436790240441 1 (by decide +kernel)⟩

private def data293_0_s8 : {v : ℕ // Piece 3698160658676859375 548009436790240441 762414169 3028389544505637617 v} :=
  ⟨0, certify 3698160658676859375 548009436790240441 762414169 3028389544505637617 0 (by decide +kernel)⟩

private def data293_0 : Record := (3698160658676859375, 1, 17942283353, 3028389544505637617, 1)

private def data293_0_cert : {o : Record // Valid o} :=
  ⟨data293_0, finish data293_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_0_s0.property data293_0_s1.property) data293_0_s2.property) data293_0_s3.property) data293_0_s4.property) data293_0_s5.property) data293_0_s6.property) data293_0_s7.property) data293_0_s8.property) (by decide +kernel)⟩

private def data293_1_s0 : {v : ℕ // Piece 3698160658676859375 420332108620849157 2147483648 3315819274814953367 v} :=
  ⟨1, certify 3698160658676859375 420332108620849157 2147483648 3315819274814953367 1 (by decide +kernel)⟩

private def data293_1_s1 : {v : ℕ // Piece 3698160658676859375 3315819274814953367 2147483648 1729644930603568877 v} :=
  ⟨0, certify 3698160658676859375 3315819274814953367 2147483648 1729644930603568877 0 (by decide +kernel)⟩

private def data293_1_s2 : {v : ℕ // Piece 3698160658676859375 1729644930603568877 2147483648 2411625041027600312 v} :=
  ⟨1, certify 3698160658676859375 1729644930603568877 2147483648 2411625041027600312 1 (by decide +kernel)⟩

private def data293_1_s3 : {v : ℕ // Piece 3698160658676859375 2411625041027600312 2147483648 1304047331981184797 v} :=
  ⟨0, certify 3698160658676859375 2411625041027600312 2147483648 1304047331981184797 0 (by decide +kernel)⟩

private def data293_1_s4 : {v : ℕ // Piece 3698160658676859375 1304047331981184797 2147483648 2463706445116213832 v} :=
  ⟨1, certify 3698160658676859375 1304047331981184797 2147483648 2463706445116213832 1 (by decide +kernel)⟩

private def data293_1_s5 : {v : ℕ // Piece 3698160658676859375 2463706445116213832 2147483648 3469822143924480167 v} :=
  ⟨1, certify 3698160658676859375 2463706445116213832 2147483648 3469822143924480167 1 (by decide +kernel)⟩

private def data293_1_s6 : {v : ℕ // Piece 3698160658676859375 3469822143924480167 2147483648 2027818624259246552 v} :=
  ⟨0, certify 3698160658676859375 3469822143924480167 2147483648 2027818624259246552 0 (by decide +kernel)⟩

private def data293_1_s7 : {v : ℕ // Piece 3698160658676859375 2027818624259246552 2147483648 3434845470475189487 v} :=
  ⟨0, certify 3698160658676859375 2027818624259246552 2147483648 3434845470475189487 0 (by decide +kernel)⟩

private def data293_1_s8 : {v : ℕ // Piece 3698160658676859375 3434845470475189487 762414169 426812298589829494 v} :=
  ⟨1, certify 3698160658676859375 3434845470475189487 762414169 426812298589829494 1 (by decide +kernel)⟩

private def data293_1 : Record := (3698160658676859375, 420332108620849157, 17942283353, 426812298589829494, 1)

private def data293_1_cert : {o : Record // Valid o} :=
  ⟨data293_1, finish data293_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_1_s0.property data293_1_s1.property) data293_1_s2.property) data293_1_s3.property) data293_1_s4.property) data293_1_s5.property) data293_1_s6.property) data293_1_s7.property) data293_1_s8.property) (by decide +kernel)⟩

private def data293_2_s0 : {v : ℕ // Piece 3698160658676859375 2659521068323603424 2147483648 2104191170577359519 v} :=
  ⟨1, certify 3698160658676859375 2659521068323603424 2147483648 2104191170577359519 1 (by decide +kernel)⟩

private def data293_2_s1 : {v : ℕ // Piece 3698160658676859375 2104191170577359519 2147483648 53407337468680964 v} :=
  ⟨0, certify 3698160658676859375 2104191170577359519 2147483648 53407337468680964 0 (by decide +kernel)⟩

private def data293_2_s2 : {v : ℕ // Piece 3698160658676859375 53407337468680964 2147483648 1596977913989925134 v} :=
  ⟨0, certify 3698160658676859375 53407337468680964 2147483648 1596977913989925134 0 (by decide +kernel)⟩

private def data293_2_s3 : {v : ℕ // Piece 3698160658676859375 1596977913989925134 2147483648 2137168857317936279 v} :=
  ⟨1, certify 3698160658676859375 1596977913989925134 2147483648 2137168857317936279 1 (by decide +kernel)⟩

private def data293_2_s4 : {v : ℕ // Piece 3698160658676859375 2137168857317936279 2147483648 3383638975830448649 v} :=
  ⟨1, certify 3698160658676859375 2137168857317936279 2147483648 3383638975830448649 1 (by decide +kernel)⟩

private def data293_2_s5 : {v : ℕ // Piece 3698160658676859375 3383638975830448649 2147483648 2302886458155973994 v} :=
  ⟨1, certify 3698160658676859375 3383638975830448649 2147483648 2302886458155973994 1 (by decide +kernel)⟩

private def data293_2_s6 : {v : ℕ // Piece 3698160658676859375 2302886458155973994 2147483648 526157756495689064 v} :=
  ⟨1, certify 3698160658676859375 2302886458155973994 2147483648 526157756495689064 1 (by decide +kernel)⟩

private def data293_2_s7 : {v : ℕ // Piece 3698160658676859375 526157756495689064 2147483648 1954736331474869984 v} :=
  ⟨1, certify 3698160658676859375 526157756495689064 2147483648 1954736331474869984 1 (by decide +kernel)⟩

private def data293_2_s8 : {v : ℕ // Piece 3698160658676859375 1954736331474869984 762414169 2077057169979931858 v} :=
  ⟨1, certify 3698160658676859375 1954736331474869984 762414169 2077057169979931858 1 (by decide +kernel)⟩

private def data293_2 : Record := (3698160658676859375, 2659521068323603424, 17942283353, 2077057169979931858, 1)

private def data293_2_cert : {o : Record // Valid o} :=
  ⟨data293_2, finish data293_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_2_s0.property data293_2_s1.property) data293_2_s2.property) data293_2_s3.property) data293_2_s4.property) data293_2_s5.property) data293_2_s6.property) data293_2_s7.property) data293_2_s8.property) (by decide +kernel)⟩

private def data293_3_s0 : {v : ℕ // Piece 3698160658676859375 1940497959951445768 2147483648 1105427660022848683 v} :=
  ⟨0, certify 3698160658676859375 1940497959951445768 2147483648 1105427660022848683 0 (by decide +kernel)⟩

private def data293_3_s1 : {v : ℕ // Piece 3698160658676859375 1105427660022848683 2147483648 258914924135422798 v} :=
  ⟨1, certify 3698160658676859375 1105427660022848683 2147483648 258914924135422798 1 (by decide +kernel)⟩

private def data293_3_s2 : {v : ℕ // Piece 3698160658676859375 258914924135422798 2147483648 2770722123643941613 v} :=
  ⟨1, certify 3698160658676859375 258914924135422798 2147483648 2770722123643941613 1 (by decide +kernel)⟩

private def data293_3_s3 : {v : ℕ // Piece 3698160658676859375 2770722123643941613 2147483648 2548425162627633628 v} :=
  ⟨0, certify 3698160658676859375 2770722123643941613 2147483648 2548425162627633628 0 (by decide +kernel)⟩

private def data293_3_s4 : {v : ℕ // Piece 3698160658676859375 2548425162627633628 2147483648 1154986136881847968 v} :=
  ⟨0, certify 3698160658676859375 2548425162627633628 2147483648 1154986136881847968 0 (by decide +kernel)⟩

private def data293_3_s5 : {v : ℕ // Piece 3698160658676859375 1154986136881847968 2147483648 1601686749556266883 v} :=
  ⟨0, certify 3698160658676859375 1154986136881847968 2147483648 1601686749556266883 0 (by decide +kernel)⟩

private def data293_3_s6 : {v : ℕ // Piece 3698160658676859375 1601686749556266883 2147483648 2753036528307508873 v} :=
  ⟨1, certify 3698160658676859375 1601686749556266883 2147483648 2753036528307508873 1 (by decide +kernel)⟩

private def data293_3_s7 : {v : ℕ // Piece 3698160658676859375 2753036528307508873 2147483648 240022501091591188 v} :=
  ⟨0, certify 3698160658676859375 2753036528307508873 2147483648 240022501091591188 0 (by decide +kernel)⟩

private def data293_3_s8 : {v : ℕ // Piece 3698160658676859375 240022501091591188 762414169 661697648861676731 v} :=
  ⟨0, certify 3698160658676859375 240022501091591188 762414169 661697648861676731 0 (by decide +kernel)⟩

private def data293_3 : Record := (3698160658676859375, 1940497959951445768, 17942283353, 661697648861676731, 1)

private def data293_3_cert : {o : Record // Valid o} :=
  ⟨data293_3, finish data293_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_3_s0.property data293_3_s1.property) data293_3_s2.property) data293_3_s3.property) data293_3_s4.property) data293_3_s5.property) data293_3_s6.property) data293_3_s7.property) data293_3_s8.property) (by decide +kernel)⟩

private def data293_4_s0 : {v : ℕ // Piece 3698160658676859375 3402504497186152221 2147483648 2602887655180951101 v} :=
  ⟨0, certify 3698160658676859375 3402504497186152221 2147483648 2602887655180951101 0 (by decide +kernel)⟩

private def data293_4_s1 : {v : ℕ // Piece 3698160658676859375 2602887655180951101 2147483648 2971977874064918256 v} :=
  ⟨1, certify 3698160658676859375 2602887655180951101 2147483648 2971977874064918256 1 (by decide +kernel)⟩

private def data293_4_s2 : {v : ℕ // Piece 3698160658676859375 2971977874064918256 2147483648 2671801434302095686 v} :=
  ⟨1, certify 3698160658676859375 2971977874064918256 2147483648 2671801434302095686 1 (by decide +kernel)⟩

private def data293_4_s3 : {v : ℕ // Piece 3698160658676859375 2671801434302095686 2147483648 578675271088160391 v} :=
  ⟨0, certify 3698160658676859375 2671801434302095686 2147483648 578675271088160391 0 (by decide +kernel)⟩

private def data293_4_s4 : {v : ℕ // Piece 3698160658676859375 578675271088160391 2147483648 198821147351739996 v} :=
  ⟨1, certify 3698160658676859375 578675271088160391 2147483648 198821147351739996 1 (by decide +kernel)⟩

private def data293_4_s5 : {v : ℕ // Piece 3698160658676859375 198821147351739996 2147483648 989753469111681501 v} :=
  ⟨1, certify 3698160658676859375 198821147351739996 2147483648 989753469111681501 1 (by decide +kernel)⟩

private def data293_4_s6 : {v : ℕ // Piece 3698160658676859375 989753469111681501 2147483648 2059300276360679406 v} :=
  ⟨0, certify 3698160658676859375 989753469111681501 2147483648 2059300276360679406 0 (by decide +kernel)⟩

private def data293_4_s7 : {v : ℕ // Piece 3698160658676859375 2059300276360679406 2147483648 2944300314004950711 v} :=
  ⟨0, certify 3698160658676859375 2059300276360679406 2147483648 2944300314004950711 0 (by decide +kernel)⟩

private def data293_4_s8 : {v : ℕ // Piece 3698160658676859375 2944300314004950711 762414169 1540995040979369232 v} :=
  ⟨1, certify 3698160658676859375 2944300314004950711 762414169 1540995040979369232 1 (by decide +kernel)⟩

private def data293_4 : Record := (3698160658676859375, 3402504497186152221, 17942283353, 1540995040979369232, 1)

private def data293_4_cert : {o : Record // Valid o} :=
  ⟨data293_4, finish data293_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_4_s0.property data293_4_s1.property) data293_4_s2.property) data293_4_s3.property) data293_4_s4.property) data293_4_s5.property) data293_4_s6.property) data293_4_s7.property) data293_4_s8.property) (by decide +kernel)⟩

private def data293_5_s0 : {v : ℕ // Piece 3698160658676859375 525421809386148372 2147483648 2821923806370065907 v} :=
  ⟨1, certify 3698160658676859375 525421809386148372 2147483648 2821923806370065907 1 (by decide +kernel)⟩

private def data293_5_s1 : {v : ℕ // Piece 3698160658676859375 2821923806370065907 2147483648 1137342580171485117 v} :=
  ⟨0, certify 3698160658676859375 2821923806370065907 2147483648 1137342580171485117 0 (by decide +kernel)⟩

private def data293_5_s2 : {v : ℕ // Piece 3698160658676859375 1137342580171485117 2147483648 25190281168459377 v} :=
  ⟨0, certify 3698160658676859375 1137342580171485117 2147483648 25190281168459377 0 (by decide +kernel)⟩

private def data293_5_s3 : {v : ℕ // Piece 3698160658676859375 25190281168459377 2147483648 2245765143077315187 v} :=
  ⟨1, certify 3698160658676859375 25190281168459377 2147483648 2245765143077315187 1 (by decide +kernel)⟩

private def data293_5_s4 : {v : ℕ // Piece 3698160658676859375 2245765143077315187 2147483648 391982924531861547 v} :=
  ⟨1, certify 3698160658676859375 2245765143077315187 2147483648 391982924531861547 1 (by decide +kernel)⟩

private def data293_5_s5 : {v : ℕ // Piece 3698160658676859375 391982924531861547 2147483648 107639903550302457 v} :=
  ⟨1, certify 3698160658676859375 391982924531861547 2147483648 107639903550302457 1 (by decide +kernel)⟩

private def data293_5_s6 : {v : ℕ // Piece 3698160658676859375 107639903550302457 2147483648 716043842102086917 v} :=
  ⟨0, certify 3698160658676859375 107639903550302457 2147483648 716043842102086917 0 (by decide +kernel)⟩

private def data293_5_s7 : {v : ℕ // Piece 3698160658676859375 716043842102086917 2147483648 2592575084619540177 v} :=
  ⟨0, certify 3698160658676859375 716043842102086917 2147483648 2592575084619540177 0 (by decide +kernel)⟩

private def data293_5_s8 : {v : ℕ // Piece 3698160658676859375 2592575084619540177 762414169 3587838321527181399 v} :=
  ⟨0, certify 3698160658676859375 2592575084619540177 762414169 3587838321527181399 0 (by decide +kernel)⟩

private def data293_5 : Record := (3698160658676859375, 525421809386148372, 17942283353, 3587838321527181399, 0)

private def data293_5_cert : {o : Record // Valid o} :=
  ⟨data293_5, finish data293_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_5_s0.property data293_5_s1.property) data293_5_s2.property) data293_5_s3.property) data293_5_s4.property) data293_5_s5.property) data293_5_s6.property) data293_5_s7.property) data293_5_s8.property) (by decide +kernel)⟩

private def data293_6_s0 : {v : ℕ // Piece 3698160658676859375 668961564849913429 2147483648 1949124860360812174 v} :=
  ⟨1, certify 3698160658676859375 668961564849913429 2147483648 1949124860360812174 1 (by decide +kernel)⟩

private def data293_6_s1 : {v : ℕ // Piece 3698160658676859375 1949124860360812174 2147483648 2220673433598283894 v} :=
  ⟨0, certify 3698160658676859375 1949124860360812174 2147483648 2220673433598283894 0 (by decide +kernel)⟩

private def data293_6_s2 : {v : ℕ // Piece 3698160658676859375 2220673433598283894 2147483648 2481200327580992839 v} :=
  ⟨1, certify 3698160658676859375 2220673433598283894 2147483648 2481200327580992839 1 (by decide +kernel)⟩

private def data293_6_s3 : {v : ℕ // Piece 3698160658676859375 2481200327580992839 2147483648 1552753104192702634 v} :=
  ⟨0, certify 3698160658676859375 2481200327580992839 2147483648 1552753104192702634 0 (by decide +kernel)⟩

private def data293_6_s4 : {v : ℕ // Piece 3698160658676859375 1552753104192702634 2147483648 2731185913491038779 v} :=
  ⟨0, certify 3698160658676859375 1552753104192702634 2147483648 2731185913491038779 0 (by decide +kernel)⟩

private def data293_6_s5 : {v : ℕ // Piece 3698160658676859375 2731185913491038779 2147483648 3556106255433298024 v} :=
  ⟨0, certify 3698160658676859375 2731185913491038779 2147483648 3556106255433298024 0 (by decide +kernel)⟩

private def data293_6_s6 : {v : ℕ // Piece 3698160658676859375 3556106255433298024 2147483648 3092907280592117119 v} :=
  ⟨0, certify 3698160658676859375 3556106255433298024 2147483648 3092907280592117119 0 (by decide +kernel)⟩

private def data293_6_s7 : {v : ℕ // Piece 3698160658676859375 3092907280592117119 2147483648 824475118422016564 v} :=
  ⟨1, certify 3698160658676859375 3092907280592117119 2147483648 824475118422016564 1 (by decide +kernel)⟩

private def data293_6_s8 : {v : ℕ // Piece 3698160658676859375 824475118422016564 762414169 1743499015721764943 v} :=
  ⟨1, certify 3698160658676859375 824475118422016564 762414169 1743499015721764943 1 (by decide +kernel)⟩

private def data293_6 : Record := (3698160658676859375, 668961564849913429, 17942283353, 1743499015721764943, 0)

private def data293_6_cert : {o : Record // Valid o} :=
  ⟨data293_6, finish data293_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_6_s0.property data293_6_s1.property) data293_6_s2.property) data293_6_s3.property) data293_6_s4.property) data293_6_s5.property) data293_6_s6.property) data293_6_s7.property) data293_6_s8.property) (by decide +kernel)⟩

private def data293_7_s0 : {v : ℕ // Piece 3698160658676859375 1796207969088396803 2147483648 903966132835884518 v} :=
  ⟨0, certify 3698160658676859375 1796207969088396803 2147483648 903966132835884518 0 (by decide +kernel)⟩

private def data293_7_s1 : {v : ℕ // Piece 3698160658676859375 903966132835884518 2147483648 1856619457288481183 v} :=
  ⟨1, certify 3698160658676859375 903966132835884518 2147483648 1856619457288481183 1 (by decide +kernel)⟩

private def data293_7_s2 : {v : ℕ // Piece 3698160658676859375 1856619457288481183 2147483648 846537643974233423 v} :=
  ⟨1, certify 3698160658676859375 1856619457288481183 2147483648 846537643974233423 1 (by decide +kernel)⟩

private def data293_7_s3 : {v : ℕ // Piece 3698160658676859375 846537643974233423 2147483648 868853532832430363 v} :=
  ⟨0, certify 3698160658676859375 846537643974233423 2147483648 868853532832430363 0 (by decide +kernel)⟩

private def data293_7_s4 : {v : ℕ // Piece 3698160658676859375 868853532832430363 2147483648 11562622026956753 v} :=
  ⟨0, certify 3698160658676859375 868853532832430363 2147483648 11562622026956753 0 (by decide +kernel)⟩

private def data293_7_s5 : {v : ℕ // Piece 3698160658676859375 11562622026956753 2147483648 3168814256486396093 v} :=
  ⟨0, certify 3698160658676859375 11562622026956753 2147483648 3168814256486396093 0 (by decide +kernel)⟩

private def data293_7_s6 : {v : ℕ // Piece 3698160658676859375 3168814256486396093 2147483648 1877885191898415008 v} :=
  ⟨0, certify 3698160658676859375 3168814256486396093 2147483648 1877885191898415008 0 (by decide +kernel)⟩

private def data293_7_s7 : {v : ℕ // Piece 3698160658676859375 1877885191898415008 2147483648 199887448247585123 v} :=
  ⟨0, certify 3698160658676859375 1877885191898415008 2147483648 199887448247585123 0 (by decide +kernel)⟩

private def data293_7_s8 : {v : ℕ // Piece 3698160658676859375 199887448247585123 762414169 1294031651932807201 v} :=
  ⟨1, certify 3698160658676859375 199887448247585123 762414169 1294031651932807201 1 (by decide +kernel)⟩

private def data293_7 : Record := (3698160658676859375, 1796207969088396803, 17942283353, 1294031651932807201, 1)

private def data293_7_cert : {o : Record // Valid o} :=
  ⟨data293_7, finish data293_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_7_s0.property data293_7_s1.property) data293_7_s2.property) data293_7_s3.property) data293_7_s4.property) data293_7_s5.property) data293_7_s6.property) data293_7_s7.property) data293_7_s8.property) (by decide +kernel)⟩

private def data293_8_s0 : {v : ℕ // Piece 3698160658676859375 238569810899999981 2147483648 2489567917792432286 v} :=
  ⟨1, certify 3698160658676859375 238569810899999981 2147483648 2489567917792432286 1 (by decide +kernel)⟩

private def data293_8_s1 : {v : ℕ // Piece 3698160658676859375 2489567917792432286 2147483648 1789082788521741866 v} :=
  ⟨0, certify 3698160658676859375 2489567917792432286 2147483648 1789082788521741866 0 (by decide +kernel)⟩

private def data293_8_s2 : {v : ℕ // Piece 3698160658676859375 1789082788521741866 2147483648 3212404481559865721 v} :=
  ⟨0, certify 3698160658676859375 1789082788521741866 2147483648 3212404481559865721 0 (by decide +kernel)⟩

private def data293_8_s3 : {v : ℕ // Piece 3698160658676859375 3212404481559865721 2147483648 1813167809522053976 v} :=
  ⟨0, certify 3698160658676859375 3212404481559865721 2147483648 1813167809522053976 0 (by decide +kernel)⟩

private def data293_8_s4 : {v : ℕ // Piece 3698160658676859375 1813167809522053976 2147483648 691945136072498006 v} :=
  ⟨1, certify 3698160658676859375 1813167809522053976 2147483648 691945136072498006 1 (by decide +kernel)⟩

private def data293_8_s5 : {v : ℕ // Piece 3698160658676859375 691945136072498006 2147483648 1212955842933505436 v} :=
  ⟨1, certify 3698160658676859375 691945136072498006 2147483648 1212955842933505436 1 (by decide +kernel)⟩

private def data293_8_s6 : {v : ℕ // Piece 3698160658676859375 1212955842933505436 2147483648 988437286301956391 v} :=
  ⟨1, certify 3698160658676859375 1212955842933505436 2147483648 988437286301956391 1 (by decide +kernel)⟩

private def data293_8_s7 : {v : ℕ // Piece 3698160658676859375 988437286301956391 2147483648 2458706165104509746 v} :=
  ⟨1, certify 3698160658676859375 988437286301956391 2147483648 2458706165104509746 1 (by decide +kernel)⟩

private def data293_8_s8 : {v : ℕ // Piece 3698160658676859375 2458706165104509746 762414169 1321907809458650902 v} :=
  ⟨1, certify 3698160658676859375 2458706165104509746 762414169 1321907809458650902 1 (by decide +kernel)⟩

private def data293_8 : Record := (3698160658676859375, 238569810899999981, 17942283353, 1321907809458650902, 0)

private def data293_8_cert : {o : Record // Valid o} :=
  ⟨data293_8, finish data293_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_8_s0.property data293_8_s1.property) data293_8_s2.property) data293_8_s3.property) data293_8_s4.property) data293_8_s5.property) data293_8_s6.property) data293_8_s7.property) data293_8_s8.property) (by decide +kernel)⟩

private def data293_9_s0 : {v : ℕ // Piece 3698160658676859375 2452909648465808317 2147483648 2820742533897725452 v} :=
  ⟨0, certify 3698160658676859375 2452909648465808317 2147483648 2820742533897725452 0 (by decide +kernel)⟩

private def data293_9_s1 : {v : ℕ // Piece 3698160658676859375 2820742533897725452 2147483648 740299120179544762 v} :=
  ⟨1, certify 3698160658676859375 2820742533897725452 2147483648 740299120179544762 1 (by decide +kernel)⟩

private def data293_9_s2 : {v : ℕ // Piece 3698160658676859375 740299120179544762 2147483648 514213900705443997 v} :=
  ⟨1, certify 3698160658676859375 740299120179544762 2147483648 514213900705443997 1 (by decide +kernel)⟩

private def data293_9_s3 : {v : ℕ // Piece 3698160658676859375 514213900705443997 2147483648 21000841877839657 v} :=
  ⟨1, certify 3698160658676859375 514213900705443997 2147483648 21000841877839657 1 (by decide +kernel)⟩

private def data293_9_s4 : {v : ℕ // Piece 3698160658676859375 21000841877839657 2147483648 3057075925986658867 v} :=
  ⟨1, certify 3698160658676859375 21000841877839657 2147483648 3057075925986658867 1 (by decide +kernel)⟩

private def data293_9_s5 : {v : ℕ // Piece 3698160658676859375 3057075925986658867 2147483648 2375998506428001877 v} :=
  ⟨0, certify 3698160658676859375 3057075925986658867 2147483648 2375998506428001877 0 (by decide +kernel)⟩

private def data293_9_s6 : {v : ℕ // Piece 3698160658676859375 2375998506428001877 2147483648 1024954514500554562 v} :=
  ⟨1, certify 3698160658676859375 2375998506428001877 2147483648 1024954514500554562 1 (by decide +kernel)⟩

private def data293_9_s7 : {v : ℕ // Piece 3698160658676859375 1024954514500554562 2147483648 2413122921195094672 v} :=
  ⟨0, certify 3698160658676859375 1024954514500554562 2147483648 2413122921195094672 0 (by decide +kernel)⟩

private def data293_9_s8 : {v : ℕ // Piece 3698160658676859375 2413122921195094672 762414169 3136665822180113714 v} :=
  ⟨0, certify 3698160658676859375 2413122921195094672 762414169 3136665822180113714 0 (by decide +kernel)⟩

private def data293_9 : Record := (3698160658676859375, 2452909648465808317, 17942283353, 3136665822180113714, 1)

private def data293_9_cert : {o : Record // Valid o} :=
  ⟨data293_9, finish data293_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_9_s0.property data293_9_s1.property) data293_9_s2.property) data293_9_s3.property) data293_9_s4.property) data293_9_s5.property) data293_9_s6.property) data293_9_s7.property) data293_9_s8.property) (by decide +kernel)⟩

private def data293_10_s0 : {v : ℕ // Piece 3698160658676859375 2424225356554723044 2147483648 775639662827162739 v} :=
  ⟨1, certify 3698160658676859375 2424225356554723044 2147483648 775639662827162739 1 (by decide +kernel)⟩

private def data293_10_s1 : {v : ℕ // Piece 3698160658676859375 775639662827162739 2147483648 2849046424259338284 v} :=
  ⟨0, certify 3698160658676859375 775639662827162739 2147483648 2849046424259338284 0 (by decide +kernel)⟩

private def data293_10_s2 : {v : ℕ // Piece 3698160658676859375 2849046424259338284 2147483648 542345669440112679 v} :=
  ⟨1, certify 3698160658676859375 2849046424259338284 2147483648 542345669440112679 1 (by decide +kernel)⟩

private def data293_10_s3 : {v : ℕ // Piece 3698160658676859375 542345669440112679 2147483648 1893902512642629549 v} :=
  ⟨1, certify 3698160658676859375 542345669440112679 2147483648 1893902512642629549 1 (by decide +kernel)⟩

private def data293_10_s4 : {v : ℕ // Piece 3698160658676859375 1893902512642629549 2147483648 835521281277231894 v} :=
  ⟨0, certify 3698160658676859375 1893902512642629549 2147483648 835521281277231894 0 (by decide +kernel)⟩

private def data293_10_s5 : {v : ℕ // Piece 3698160658676859375 835521281277231894 2147483648 489614446985896464 v} :=
  ⟨1, certify 3698160658676859375 835521281277231894 2147483648 489614446985896464 1 (by decide +kernel)⟩

private def data293_10_s6 : {v : ℕ // Piece 3698160658676859375 489614446985896464 2147483648 2274264467466793134 v} :=
  ⟨0, certify 3698160658676859375 489614446985896464 2147483648 2274264467466793134 0 (by decide +kernel)⟩

private def data293_10_s7 : {v : ℕ // Piece 3698160658676859375 2274264467466793134 2147483648 1837040961827938029 v} :=
  ⟨0, certify 3698160658676859375 2274264467466793134 2147483648 1837040961827938029 0 (by decide +kernel)⟩

private def data293_10_s8 : {v : ℕ // Piece 3698160658676859375 1837040961827938029 762414169 589631065031489898 v} :=
  ⟨0, certify 3698160658676859375 1837040961827938029 762414169 589631065031489898 0 (by decide +kernel)⟩

private def data293_10 : Record := (3698160658676859375, 2424225356554723044, 17942283353, 589631065031489898, 0)

private def data293_10_cert : {o : Record // Valid o} :=
  ⟨data293_10, finish data293_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_10_s0.property data293_10_s1.property) data293_10_s2.property) data293_10_s3.property) data293_10_s4.property) data293_10_s5.property) data293_10_s6.property) data293_10_s7.property) data293_10_s8.property) (by decide +kernel)⟩

private def data293_11_s0 : {v : ℕ // Piece 3698160658676859375 2003245969101025233 2147483648 883594747915992723 v} :=
  ⟨0, certify 3698160658676859375 2003245969101025233 2147483648 883594747915992723 0 (by decide +kernel)⟩

private def data293_11_s1 : {v : ℕ // Piece 3698160658676859375 883594747915992723 2147483648 1101209563413112413 v} :=
  ⟨1, certify 3698160658676859375 883594747915992723 2147483648 1101209563413112413 1 (by decide +kernel)⟩

private def data293_11_s2 : {v : ℕ // Piece 3698160658676859375 1101209563413112413 2147483648 16857315065400303 v} :=
  ⟨0, certify 3698160658676859375 1101209563413112413 2147483648 16857315065400303 0 (by decide +kernel)⟩

private def data293_11_s3 : {v : ℕ // Piece 3698160658676859375 16857315065400303 2147483648 3011684812902571143 v} :=
  ⟨1, certify 3698160658676859375 16857315065400303 2147483648 3011684812902571143 1 (by decide +kernel)⟩

private def data293_11_s4 : {v : ℕ // Piece 3698160658676859375 3011684812902571143 2147483648 1241778937502344683 v} :=
  ⟨0, certify 3698160658676859375 3011684812902571143 2147483648 1241778937502344683 0 (by decide +kernel)⟩

private def data293_11_s5 : {v : ℕ // Piece 3698160658676859375 1241778937502344683 2147483648 38151464187470673 v} :=
  ⟨1, certify 3698160658676859375 1241778937502344683 2147483648 38151464187470673 1 (by decide +kernel)⟩

private def data293_11_s6 : {v : ℕ // Piece 3698160658676859375 38151464187470673 2147483648 3225036178885660113 v} :=
  ⟨1, certify 3698160658676859375 38151464187470673 2147483648 3225036178885660113 1 (by decide +kernel)⟩

private def data293_11_s7 : {v : ℕ // Piece 3698160658676859375 3225036178885660113 2147483648 2251448438713000878 v} :=
  ⟨1, certify 3698160658676859375 3225036178885660113 2147483648 2251448438713000878 1 (by decide +kernel)⟩

private def data293_11_s8 : {v : ℕ // Piece 3698160658676859375 2251448438713000878 762414169 607565599866739761 v} :=
  ⟨1, certify 3698160658676859375 2251448438713000878 762414169 607565599866739761 1 (by decide +kernel)⟩

private def data293_11 : Record := (3698160658676859375, 2003245969101025233, 17942283353, 607565599866739761, 0)

private def data293_11_cert : {o : Record // Valid o} :=
  ⟨data293_11, finish data293_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_11_s0.property data293_11_s1.property) data293_11_s2.property) data293_11_s3.property) data293_11_s4.property) data293_11_s5.property) data293_11_s6.property) data293_11_s7.property) data293_11_s8.property) (by decide +kernel)⟩

private def data293_12_s0 : {v : ℕ // Piece 3698160658676859375 799347957546517846 2147483648 2022168491209910476 v} :=
  ⟨1, certify 3698160658676859375 799347957546517846 2147483648 2022168491209910476 1 (by decide +kernel)⟩

private def data293_12_s1 : {v : ℕ // Piece 3698160658676859375 2022168491209910476 2147483648 1281141472344627631 v} :=
  ⟨0, certify 3698160658676859375 2022168491209910476 2147483648 1281141472344627631 0 (by decide +kernel)⟩

private def data293_12_s2 : {v : ℕ // Piece 3698160658676859375 1281141472344627631 2147483648 1568966797991289436 v} :=
  ⟨0, certify 3698160658676859375 1281141472344627631 2147483648 1568966797991289436 0 (by decide +kernel)⟩

private def data293_12_s3 : {v : ℕ // Piece 3698160658676859375 1568966797991289436 2147483648 2314163655861697891 v} :=
  ⟨1, certify 3698160658676859375 1568966797991289436 2147483648 2314163655861697891 1 (by decide +kernel)⟩

private def data293_12_s4 : {v : ℕ // Piece 3698160658676859375 2314163655861697891 2147483648 2704084724486324371 v} :=
  ⟨1, certify 3698160658676859375 2314163655861697891 2147483648 2704084724486324371 1 (by decide +kernel)⟩

private def data293_12_s5 : {v : ℕ // Piece 3698160658676859375 2704084724486324371 2147483648 2288325103932640876 v} :=
  ⟨0, certify 3698160658676859375 2704084724486324371 2147483648 2288325103932640876 0 (by decide +kernel)⟩

private def data293_12_s6 : {v : ℕ // Piece 3698160658676859375 2288325103932640876 2147483648 738775975762263781 v} :=
  ⟨0, certify 3698160658676859375 2288325103932640876 2147483648 738775975762263781 0 (by decide +kernel)⟩

private def data293_12_s7 : {v : ℕ // Piece 3698160658676859375 738775975762263781 2147483648 1396356568020035086 v} :=
  ⟨1, certify 3698160658676859375 738775975762263781 2147483648 1396356568020035086 1 (by decide +kernel)⟩

private def data293_12_s8 : {v : ℕ // Piece 3698160658676859375 1396356568020035086 762414169 2155881219809756732 v} :=
  ⟨0, certify 3698160658676859375 1396356568020035086 762414169 2155881219809756732 0 (by decide +kernel)⟩

private def data293_12 : Record := (3698160658676859375, 799347957546517846, 17942283353, 2155881219809756732, 0)

private def data293_12_cert : {o : Record // Valid o} :=
  ⟨data293_12, finish data293_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_12_s0.property data293_12_s1.property) data293_12_s2.property) data293_12_s3.property) data293_12_s4.property) data293_12_s5.property) data293_12_s6.property) data293_12_s7.property) data293_12_s8.property) (by decide +kernel)⟩

private def data293_13_s0 : {v : ℕ // Piece 3698160658676859375 2070856949961551747 2147483648 360431467139929907 v} :=
  ⟨1, certify 3698160658676859375 2070856949961551747 2147483648 360431467139929907 1 (by decide +kernel)⟩

private def data293_13_s1 : {v : ℕ // Piece 3698160658676859375 360431467139929907 2147483648 1809901319353722242 v} :=
  ⟨1, certify 3698160658676859375 360431467139929907 2147483648 1809901319353722242 1 (by decide +kernel)⟩

private def data293_13_s2 : {v : ℕ // Piece 3698160658676859375 1809901319353722242 2147483648 282019052189154002 v} :=
  ⟨1, certify 3698160658676859375 1809901319353722242 2147483648 282019052189154002 1 (by decide +kernel)⟩

private def data293_13_s3 : {v : ℕ // Piece 3698160658676859375 282019052189154002 2147483648 2373855865320598562 v} :=
  ⟨1, certify 3698160658676859375 282019052189154002 2147483648 2373855865320598562 1 (by decide +kernel)⟩

private def data293_13_s4 : {v : ℕ // Piece 3698160658676859375 2373855865320598562 2147483648 3245132993347349297 v} :=
  ⟨0, certify 3698160658676859375 2373855865320598562 2147483648 3245132993347349297 0 (by decide +kernel)⟩

private def data293_13_s5 : {v : ℕ // Piece 3698160658676859375 3245132993347349297 2147483648 575764322035375832 v} :=
  ⟨1, certify 3698160658676859375 3245132993347349297 2147483648 575764322035375832 1 (by decide +kernel)⟩

private def data293_13_s6 : {v : ℕ // Piece 3698160658676859375 575764322035375832 2147483648 673654300841877167 v} :=
  ⟨0, certify 3698160658676859375 575764322035375832 2147483648 673654300841877167 0 (by decide +kernel)⟩

private def data293_13_s7 : {v : ℕ // Piece 3698160658676859375 673654300841877167 2147483648 2703932511561287927 v} :=
  ⟨0, certify 3698160658676859375 673654300841877167 2147483648 2703932511561287927 0 (by decide +kernel)⟩

private def data293_13_s8 : {v : ℕ // Piece 3698160658676859375 2703932511561287927 762414169 897893950110079399 v} :=
  ⟨0, certify 3698160658676859375 2703932511561287927 762414169 897893950110079399 0 (by decide +kernel)⟩

private def data293_13 : Record := (3698160658676859375, 2070856949961551747, 17942283353, 897893950110079399, 1)

private def data293_13_cert : {o : Record // Valid o} :=
  ⟨data293_13, finish data293_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_13_s0.property data293_13_s1.property) data293_13_s2.property) data293_13_s3.property) data293_13_s4.property) data293_13_s5.property) data293_13_s6.property) data293_13_s7.property) data293_13_s8.property) (by decide +kernel)⟩

private def data293_14_s0 : {v : ℕ // Piece 3698160658676859375 784988636605363679 2147483648 2960770746885691799 v} :=
  ⟨0, certify 3698160658676859375 784988636605363679 2147483648 2960770746885691799 0 (by decide +kernel)⟩

private def data293_14_s1 : {v : ℕ // Piece 3698160658676859375 2960770746885691799 2147483648 128626216293880394 v} :=
  ⟨0, certify 3698160658676859375 2960770746885691799 2147483648 128626216293880394 0 (by decide +kernel)⟩

private def data293_14_s2 : {v : ℕ // Piece 3698160658676859375 128626216293880394 2147483648 426002763201968714 v} :=
  ⟨1, certify 3698160658676859375 128626216293880394 2147483648 426002763201968714 1 (by decide +kernel)⟩

private def data293_14_s3 : {v : ℕ // Piece 3698160658676859375 426002763201968714 2147483648 3301598279755782884 v} :=
  ⟨0, certify 3698160658676859375 426002763201968714 2147483648 3301598279755782884 0 (by decide +kernel)⟩

private def data293_14_s4 : {v : ℕ // Piece 3698160658676859375 3301598279755782884 2147483648 3423190800570526529 v} :=
  ⟨0, certify 3698160658676859375 3301598279755782884 2147483648 3423190800570526529 0 (by decide +kernel)⟩

private def data293_14_s5 : {v : ℕ // Piece 3698160658676859375 3423190800570526529 2147483648 3696022906282355774 v} :=
  ⟨0, certify 3698160658676859375 3423190800570526529 2147483648 3696022906282355774 0 (by decide +kernel)⟩

private def data293_14_s6 : {v : ℕ // Piece 3698160658676859375 3696022906282355774 2147483648 3578421031613704244 v} :=
  ⟨1, certify 3698160658676859375 3696022906282355774 2147483648 3578421031613704244 1 (by decide +kernel)⟩

private def data293_14_s7 : {v : ℕ // Piece 3698160658676859375 3578421031613704244 2147483648 1738225864485358064 v} :=
  ⟨1, certify 3698160658676859375 3578421031613704244 2147483648 1738225864485358064 1 (by decide +kernel)⟩

private def data293_14_s8 : {v : ℕ // Piece 3698160658676859375 1738225864485358064 762414169 949467551451491068 v} :=
  ⟨1, certify 3698160658676859375 1738225864485358064 762414169 949467551451491068 1 (by decide +kernel)⟩

private def data293_14 : Record := (3698160658676859375, 784988636605363679, 17942283353, 949467551451491068, 0)

private def data293_14_cert : {o : Record // Valid o} :=
  ⟨data293_14, finish data293_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_14_s0.property data293_14_s1.property) data293_14_s2.property) data293_14_s3.property) data293_14_s4.property) data293_14_s5.property) data293_14_s6.property) data293_14_s7.property) data293_14_s8.property) (by decide +kernel)⟩

private def data293_15_s0 : {v : ℕ // Piece 3698160658676859375 1681497895998650428 2147483648 993344171516950018 v} :=
  ⟨1, certify 3698160658676859375 1681497895998650428 2147483648 993344171516950018 1 (by decide +kernel)⟩

private def data293_15_s1 : {v : ℕ // Piece 3698160658676859375 993344171516950018 2147483648 1030674957885105433 v} :=
  ⟨1, certify 3698160658676859375 993344171516950018 2147483648 1030674957885105433 1 (by decide +kernel)⟩

private def data293_15_s2 : {v : ℕ // Piece 3698160658676859375 1030674957885105433 2147483648 1129779593029835173 v} :=
  ⟨0, certify 3698160658676859375 1030674957885105433 2147483648 1129779593029835173 0 (by decide +kernel)⟩

private def data293_15_s3 : {v : ℕ // Piece 3698160658676859375 1129779593029835173 2147483648 664386492735506488 v} :=
  ⟨0, certify 3698160658676859375 1129779593029835173 2147483648 664386492735506488 0 (by decide +kernel)⟩

private def data293_15_s4 : {v : ℕ // Piece 3698160658676859375 664386492735506488 2147483648 3639461419087051003 v} :=
  ⟨0, certify 3698160658676859375 664386492735506488 2147483648 3639461419087051003 0 (by decide +kernel)⟩

private def data293_15_s5 : {v : ℕ // Piece 3698160658676859375 3639461419087051003 2147483648 2035927394756786593 v} :=
  ⟨0, certify 3698160658676859375 3639461419087051003 2147483648 2035927394756786593 0 (by decide +kernel)⟩

private def data293_15_s6 : {v : ℕ // Piece 3698160658676859375 2035927394756786593 2147483648 3226814984402286133 v} :=
  ⟨0, certify 3698160658676859375 2035927394756786593 2147483648 3226814984402286133 0 (by decide +kernel)⟩

private def data293_15_s7 : {v : ℕ // Piece 3698160658676859375 3226814984402286133 2147483648 1661507294524402498 v} :=
  ⟨0, certify 3698160658676859375 3226814984402286133 2147483648 1661507294524402498 0 (by decide +kernel)⟩

private def data293_15_s8 : {v : ℕ // Piece 3698160658676859375 1661507294524402498 762414169 2634548835227528201 v} :=
  ⟨0, certify 3698160658676859375 1661507294524402498 762414169 2634548835227528201 0 (by decide +kernel)⟩

private def data293_15 : Record := (3698160658676859375, 1681497895998650428, 17942283353, 2634548835227528201, 0)

private def data293_15_cert : {o : Record // Valid o} :=
  ⟨data293_15, finish data293_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_15_s0.property data293_15_s1.property) data293_15_s2.property) data293_15_s3.property) data293_15_s4.property) data293_15_s5.property) data293_15_s6.property) data293_15_s7.property) data293_15_s8.property) (by decide +kernel)⟩

private def data293_16_s0 : {v : ℕ // Piece 3698160658676859375 539792181939188601 2147483648 3186460222009015131 v} :=
  ⟨1, certify 3698160658676859375 539792181939188601 2147483648 3186460222009015131 1 (by decide +kernel)⟩

private def data293_16_s1 : {v : ℕ // Piece 3698160658676859375 3186460222009015131 2147483648 1725026755883583186 v} :=
  ⟨0, certify 3698160658676859375 3186460222009015131 2147483648 1725026755883583186 0 (by decide +kernel)⟩

private def data293_16_s2 : {v : ℕ // Piece 3698160658676859375 1725026755883583186 2147483648 2602582623577507266 v} :=
  ⟨1, certify 3698160658676859375 1725026755883583186 2147483648 2602582623577507266 1 (by decide +kernel)⟩

private def data293_16_s3 : {v : ℕ // Piece 3698160658676859375 2602582623577507266 2147483648 1734730768922524371 v} :=
  ⟨0, certify 3698160658676859375 2602582623577507266 2147483648 1734730768922524371 0 (by decide +kernel)⟩

private def data293_16_s4 : {v : ℕ // Piece 3698160658676859375 1734730768922524371 2147483648 3526961822024528376 v} :=
  ⟨1, certify 3698160658676859375 1734730768922524371 2147483648 3526961822024528376 1 (by decide +kernel)⟩

private def data293_16_s5 : {v : ℕ // Piece 3698160658676859375 3526961822024528376 2147483648 593901780667041906 v} :=
  ⟨1, certify 3698160658676859375 3526961822024528376 2147483648 593901780667041906 1 (by decide +kernel)⟩

private def data293_16_s6 : {v : ℕ // Piece 3698160658676859375 593901780667041906 2147483648 2904900838781063211 v} :=
  ⟨0, certify 3698160658676859375 593901780667041906 2147483648 2904900838781063211 0 (by decide +kernel)⟩

private def data293_16_s7 : {v : ℕ // Piece 3698160658676859375 2904900838781063211 2147483648 3106411921715131791 v} :=
  ⟨1, certify 3698160658676859375 2904900838781063211 2147483648 3106411921715131791 1 (by decide +kernel)⟩

private def data293_16_s8 : {v : ℕ // Piece 3698160658676859375 3106411921715131791 762414169 2271079627229969442 v} :=
  ⟨0, certify 3698160658676859375 3106411921715131791 762414169 2271079627229969442 0 (by decide +kernel)⟩

private def data293_16 : Record := (3698160658676859375, 539792181939188601, 17942283353, 2271079627229969442, 1)

private def data293_16_cert : {o : Record // Valid o} :=
  ⟨data293_16, finish data293_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_16_s0.property data293_16_s1.property) data293_16_s2.property) data293_16_s3.property) data293_16_s4.property) data293_16_s5.property) data293_16_s6.property) data293_16_s7.property) data293_16_s8.property) (by decide +kernel)⟩

private def data293_17_s0 : {v : ℕ // Piece 3698160658676859375 3250274325034823532 2147483648 1382787013821518367 v} :=
  ⟨0, certify 3698160658676859375 3250274325034823532 2147483648 1382787013821518367 0 (by decide +kernel)⟩

private def data293_17_s1 : {v : ℕ // Piece 3698160658676859375 1382787013821518367 2147483648 951235985293865127 v} :=
  ⟨1, certify 3698160658676859375 1382787013821518367 2147483648 951235985293865127 1 (by decide +kernel)⟩

private def data293_17_s2 : {v : ℕ // Piece 3698160658676859375 951235985293865127 2147483648 1779232353668659062 v} :=
  ⟨0, certify 3698160658676859375 951235985293865127 2147483648 1779232353668659062 0 (by decide +kernel)⟩

private def data293_17_s3 : {v : ℕ // Piece 3698160658676859375 1779232353668659062 2147483648 149754154753006047 v} :=
  ⟨1, certify 3698160658676859375 1779232353668659062 2147483648 149754154753006047 1 (by decide +kernel)⟩

private def data293_17_s4 : {v : ℕ // Piece 3698160658676859375 149754154753006047 2147483648 2741519252495453832 v} :=
  ⟨0, certify 3698160658676859375 149754154753006047 2147483648 2741519252495453832 0 (by decide +kernel)⟩

private def data293_17_s5 : {v : ℕ // Piece 3698160658676859375 2741519252495453832 2147483648 3060736335359685792 v} :=
  ⟨1, certify 3698160658676859375 2741519252495453832 2147483648 3060736335359685792 1 (by decide +kernel)⟩

private def data293_17_s6 : {v : ℕ // Piece 3698160658676859375 3060736335359685792 2147483648 1740289914131417802 v} :=
  ⟨1, certify 3698160658676859375 3060736335359685792 2147483648 1740289914131417802 1 (by decide +kernel)⟩

private def data293_17_s7 : {v : ℕ // Piece 3698160658676859375 1740289914131417802 2147483648 3381136772825795112 v} :=
  ⟨1, certify 3698160658676859375 1740289914131417802 2147483648 3381136772825795112 1 (by decide +kernel)⟩

private def data293_17_s8 : {v : ℕ // Piece 3698160658676859375 3381136772825795112 762414169 2979667298495612619 v} :=
  ⟨1, certify 3698160658676859375 3381136772825795112 762414169 2979667298495612619 1 (by decide +kernel)⟩

private def data293_17 : Record := (3698160658676859375, 3250274325034823532, 17942283353, 2979667298495612619, 0)

private def data293_17_cert : {o : Record // Valid o} :=
  ⟨data293_17, finish data293_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_17_s0.property data293_17_s1.property) data293_17_s2.property) data293_17_s3.property) data293_17_s4.property) data293_17_s5.property) data293_17_s6.property) data293_17_s7.property) data293_17_s8.property) (by decide +kernel)⟩

private def data293_18_s0 : {v : ℕ // Piece 3698160658676859375 1252013009192874549 2147483648 1501225131108905019 v} :=
  ⟨0, certify 3698160658676859375 1252013009192874549 2147483648 1501225131108905019 0 (by decide +kernel)⟩

private def data293_18_s1 : {v : ℕ // Piece 3698160658676859375 1501225131108905019 2147483648 1018477650454028964 v} :=
  ⟨0, certify 3698160658676859375 1501225131108905019 2147483648 1018477650454028964 0 (by decide +kernel)⟩

private def data293_18_s2 : {v : ℕ // Piece 3698160658676859375 1018477650454028964 2147483648 2047166098043056884 v} :=
  ⟨0, certify 3698160658676859375 1018477650454028964 2147483648 2047166098043056884 0 (by decide +kernel)⟩

private def data293_18_s3 : {v : ℕ // Piece 3698160658676859375 2047166098043056884 2147483648 383227570368161154 v} :=
  ⟨1, certify 3698160658676859375 2047166098043056884 2147483648 383227570368161154 1 (by decide +kernel)⟩

private def data293_18_s4 : {v : ℕ // Piece 3698160658676859375 383227570368161154 2147483648 1787836106339779149 v} :=
  ⟨0, certify 3698160658676859375 383227570368161154 2147483648 1787836106339779149 0 (by decide +kernel)⟩

private def data293_18_s5 : {v : ℕ // Piece 3698160658676859375 1787836106339779149 2147483648 3485095884940406994 v} :=
  ⟨1, certify 3698160658676859375 1787836106339779149 2147483648 3485095884940406994 1 (by decide +kernel)⟩

private def data293_18_s6 : {v : ℕ // Piece 3698160658676859375 3485095884940406994 2147483648 2460953080735487064 v} :=
  ⟨1, certify 3698160658676859375 3485095884940406994 2147483648 2460953080735487064 1 (by decide +kernel)⟩

private def data293_18_s7 : {v : ℕ // Piece 3698160658676859375 2460953080735487064 2147483648 1199689724220545484 v} :=
  ⟨1, certify 3698160658676859375 2460953080735487064 2147483648 1199689724220545484 1 (by decide +kernel)⟩

private def data293_18_s8 : {v : ℕ // Piece 3698160658676859375 1199689724220545484 762414169 3040520107730122233 v} :=
  ⟨0, certify 3698160658676859375 1199689724220545484 762414169 3040520107730122233 0 (by decide +kernel)⟩

private def data293_18 : Record := (3698160658676859375, 1252013009192874549, 17942283353, 3040520107730122233, 0)

private def data293_18_cert : {o : Record // Valid o} :=
  ⟨data293_18, finish data293_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_18_s0.property data293_18_s1.property) data293_18_s2.property) data293_18_s3.property) data293_18_s4.property) data293_18_s5.property) data293_18_s6.property) data293_18_s7.property) data293_18_s8.property) (by decide +kernel)⟩

private def data293_19_s0 : {v : ℕ // Piece 3698160658676859375 2146658078602244268 2147483648 3574632788183539683 v} :=
  ⟨0, certify 3698160658676859375 2146658078602244268 2147483648 3574632788183539683 0 (by decide +kernel)⟩

private def data293_19_s1 : {v : ℕ // Piece 3698160658676859375 3574632788183539683 2147483648 356855012386968798 v} :=
  ⟨1, certify 3698160658676859375 3574632788183539683 2147483648 356855012386968798 1 (by decide +kernel)⟩

private def data293_19_s2 : {v : ℕ // Piece 3698160658676859375 356855012386968798 2147483648 1540052965540789488 v} :=
  ⟨1, certify 3698160658676859375 356855012386968798 2147483648 1540052965540789488 1 (by decide +kernel)⟩

private def data293_19_s3 : {v : ℕ // Piece 3698160658676859375 1540052965540789488 2147483648 873797812271855253 v} :=
  ⟨1, certify 3698160658676859375 1540052965540789488 2147483648 873797812271855253 1 (by decide +kernel)⟩

private def data293_19_s4 : {v : ℕ // Piece 3698160658676859375 873797812271855253 2147483648 76604978557577718 v} :=
  ⟨1, certify 3698160658676859375 873797812271855253 2147483648 76604978557577718 1 (by decide +kernel)⟩

private def data293_19_s5 : {v : ℕ // Piece 3698160658676859375 76604978557577718 2147483648 1375190568573154758 v} :=
  ⟨0, certify 3698160658676859375 76604978557577718 2147483648 1375190568573154758 0 (by decide +kernel)⟩

private def data293_19_s6 : {v : ℕ // Piece 3698160658676859375 1375190568573154758 2147483648 2257170606151142373 v} :=
  ⟨0, certify 3698160658676859375 1375190568573154758 2147483648 2257170606151142373 0 (by decide +kernel)⟩

private def data293_19_s7 : {v : ℕ // Piece 3698160658676859375 2257170606151142373 2147483648 2928172928947979688 v} :=
  ⟨0, certify 3698160658676859375 2257170606151142373 2147483648 2928172928947979688 0 (by decide +kernel)⟩

private def data293_19_s8 : {v : ℕ // Piece 3698160658676859375 2928172928947979688 762414169 2891583816593741856 v} :=
  ⟨1, certify 3698160658676859375 2928172928947979688 762414169 2891583816593741856 1 (by decide +kernel)⟩

private def data293_19 : Record := (3698160658676859375, 2146658078602244268, 17942283353, 2891583816593741856, 1)

private def data293_19_cert : {o : Record // Valid o} :=
  ⟨data293_19, finish data293_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_19_s0.property data293_19_s1.property) data293_19_s2.property) data293_19_s3.property) data293_19_s4.property) data293_19_s5.property) data293_19_s6.property) data293_19_s7.property) data293_19_s8.property) (by decide +kernel)⟩

private def data293_20_s0 : {v : ℕ // Piece 3698160658676859375 1587197013704618850 2147483648 273256730044956225 v} :=
  ⟨1, certify 3698160658676859375 1587197013704618850 2147483648 273256730044956225 1 (by decide +kernel)⟩

private def data293_20_s1 : {v : ℕ // Piece 3698160658676859375 273256730044956225 2147483648 154447976275805475 v} :=
  ⟨0, certify 3698160658676859375 273256730044956225 2147483648 154447976275805475 0 (by decide +kernel)⟩

private def data293_20_s2 : {v : ℕ // Piece 3698160658676859375 154447976275805475 2147483648 681681508848179100 v} :=
  ⟨0, certify 3698160658676859375 154447976275805475 2147483648 681681508848179100 0 (by decide +kernel)⟩

private def data293_20_s3 : {v : ℕ // Piece 3698160658676859375 681681508848179100 2147483648 1358189146334120850 v} :=
  ⟨1, certify 3698160658676859375 681681508848179100 2147483648 1358189146334120850 1 (by decide +kernel)⟩

private def data293_20_s4 : {v : ℕ // Piece 3698160658676859375 1358189146334120850 2147483648 2943028469951736975 v} :=
  ⟨0, certify 3698160658676859375 1358189146334120850 2147483648 2943028469951736975 0 (by decide +kernel)⟩

private def data293_20_s5 : {v : ℕ // Piece 3698160658676859375 2943028469951736975 2147483648 2443531183227086850 v} :=
  ⟨0, certify 3698160658676859375 2943028469951736975 2147483648 2443531183227086850 0 (by decide +kernel)⟩

private def data293_20_s6 : {v : ℕ // Piece 3698160658676859375 2443531183227086850 2147483648 744221491520448600 v} :=
  ⟨1, certify 3698160658676859375 2443531183227086850 2147483648 744221491520448600 1 (by decide +kernel)⟩

private def data293_20_s7 : {v : ℕ // Piece 3698160658676859375 744221491520448600 2147483648 2631724272994881600 v} :=
  ⟨1, certify 3698160658676859375 744221491520448600 2147483648 2631724272994881600 1 (by decide +kernel)⟩

private def data293_20_s8 : {v : ℕ // Piece 3698160658676859375 2631724272994881600 762414169 3581444640029749200 v} :=
  ⟨0, certify 3698160658676859375 2631724272994881600 762414169 3581444640029749200 0 (by decide +kernel)⟩

private def data293_20 : Record := (3698160658676859375, 1587197013704618850, 17942283353, 3581444640029749200, 0)

private def data293_20_cert : {o : Record // Valid o} :=
  ⟨data293_20, finish data293_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_20_s0.property data293_20_s1.property) data293_20_s2.property) data293_20_s3.property) data293_20_s4.property) data293_20_s5.property) data293_20_s6.property) data293_20_s7.property) data293_20_s8.property) (by decide +kernel)⟩

private def data293_21_s0 : {v : ℕ // Piece 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 v} :=
  ⟨1, certify 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 1 (by decide +kernel)⟩

private def data293_21_s1 : {v : ℕ // Piece 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 v} :=
  ⟨0, certify 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 0 (by decide +kernel)⟩

private def data293_21_s2 : {v : ℕ // Piece 3698160658676859375 3084795271241003250 2147483648 186170033216569500 v} :=
  ⟨0, certify 3698160658676859375 3084795271241003250 2147483648 186170033216569500 0 (by decide +kernel)⟩

private def data293_21_s3 : {v : ℕ // Piece 3698160658676859375 186170033216569500 2147483648 1609664804449513875 v} :=
  ⟨0, certify 3698160658676859375 186170033216569500 2147483648 1609664804449513875 0 (by decide +kernel)⟩

private def data293_21_s4 : {v : ℕ // Piece 3698160658676859375 1609664804449513875 2147483648 3497242088475898875 v} :=
  ⟨1, certify 3698160658676859375 1609664804449513875 2147483648 3497242088475898875 1 (by decide +kernel)⟩

private def data293_21_s5 : {v : ℕ // Piece 3698160658676859375 3497242088475898875 2147483648 3509604225041646375 v} :=
  ⟨0, certify 3698160658676859375 3497242088475898875 2147483648 3509604225041646375 0 (by decide +kernel)⟩

private def data293_21_s6 : {v : ℕ // Piece 3698160658676859375 3509604225041646375 2147483648 1931109753825803250 v} :=
  ⟨0, certify 3698160658676859375 3509604225041646375 2147483648 1931109753825803250 0 (by decide +kernel)⟩

private def data293_21_s7 : {v : ℕ // Piece 3698160658676859375 1931109753825803250 2147483648 790230907059197625 v} :=
  ⟨0, certify 3698160658676859375 1931109753825803250 2147483648 790230907059197625 0 (by decide +kernel)⟩

private def data293_21_s8 : {v : ℕ // Piece 3698160658676859375 790230907059197625 762414169 1129684690243021500 v} :=
  ⟨0, certify 3698160658676859375 790230907059197625 762414169 1129684690243021500 0 (by decide +kernel)⟩

private def data293_21 : Record := (3698160658676859375, 3233151009798270750, 17942283353, 1129684690243021500, 0)

private def data293_21_cert : {o : Record // Valid o} :=
  ⟨data293_21, finish data293_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_21_s0.property data293_21_s1.property) data293_21_s2.property) data293_21_s3.property) data293_21_s4.property) data293_21_s5.property) data293_21_s6.property) data293_21_s7.property) data293_21_s8.property) (by decide +kernel)⟩

private def data293_22_s0 : {v : ℕ // Piece 3698160658676859375 659652486915200625 2147483648 2225316534353797500 v} :=
  ⟨1, certify 3698160658676859375 659652486915200625 2147483648 2225316534353797500 1 (by decide +kernel)⟩

private def data293_22_s1 : {v : ℕ // Piece 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 v} :=
  ⟨0, certify 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 0 (by decide +kernel)⟩

private def data293_22_s2 : {v : ℕ // Piece 3698160658676859375 2948490115097113125 2147483648 431008145796256875 v} :=
  ⟨1, certify 3698160658676859375 2948490115097113125 2147483648 431008145796256875 1 (by decide +kernel)⟩

private def data293_22_s3 : {v : ℕ // Piece 3698160658676859375 431008145796256875 2147483648 3260678426271275625 v} :=
  ⟨0, certify 3698160658676859375 431008145796256875 2147483648 3260678426271275625 0 (by decide +kernel)⟩

private def data293_22_s4 : {v : ℕ // Piece 3698160658676859375 3260678426271275625 2147483648 3324537739386950625 v} :=
  ⟨1, certify 3698160658676859375 3260678426271275625 2147483648 3324537739386950625 1 (by decide +kernel)⟩

private def data293_22_s5 : {v : ℕ // Piece 3698160658676859375 3324537739386950625 2147483648 3212745052316703750 v} :=
  ⟨0, certify 3698160658676859375 3324537739386950625 2147483648 3212745052316703750 0 (by decide +kernel)⟩

private def data293_22_s6 : {v : ℕ // Piece 3698160658676859375 3212745052316703750 2147483648 1208726250522800625 v} :=
  ⟨0, certify 3698160658676859375 3212745052316703750 2147483648 1208726250522800625 0 (by decide +kernel)⟩

private def data293_22_s7 : {v : ℕ // Piece 3698160658676859375 1208726250522800625 2147483648 1437221798495319375 v} :=
  ⟨0, certify 3698160658676859375 1208726250522800625 2147483648 1437221798495319375 0 (by decide +kernel)⟩

private def data293_22_s8 : {v : ℕ // Piece 3698160658676859375 1437221798495319375 762414169 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1437221798495319375 762414169 1682138752218973125 0 (by decide +kernel)⟩

private def data293_22 : Record := (3698160658676859375, 659652486915200625, 17942283353, 1682138752218973125, 1)

private def data293_22_cert : {o : Record // Valid o} :=
  ⟨data293_22, finish data293_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_22_s0.property data293_22_s1.property) data293_22_s2.property) data293_22_s3.property) data293_22_s4.property) data293_22_s5.property) data293_22_s6.property) data293_22_s7.property) data293_22_s8.property) (by decide +kernel)⟩

private def data293_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data293_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data293_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data293_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data293_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 2147483648 443779279041223125 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 2147483648 443779279041223125 1 (by decide +kernel)⟩

private def data293_23_s5 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data293_23_s6 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data293_23_s7 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data293_23_s8 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 762414169 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 762414169 147926426347074375 1 (by decide +kernel)⟩

private def data293_23 : Record := (3698160658676859375, 443779279041223125, 17942283353, 147926426347074375, 0)

private def data293_23_cert : {o : Record // Valid o} :=
  ⟨data293_23, finish data293_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data293_23_s0.property data293_23_s1.property) data293_23_s2.property) data293_23_s3.property) data293_23_s4.property) data293_23_s5.property) data293_23_s6.property) data293_23_s7.property) data293_23_s8.property) (by decide +kernel)⟩


private def runs293 : List Record := [data293_0, data293_1, data293_2, data293_3, data293_4, data293_5, data293_6, data293_7, data293_8, data293_9, data293_10, data293_11, data293_12, data293_13, data293_14, data293_15, data293_16, data293_17, data293_18, data293_19, data293_20, data293_21, data293_22, data293_23]

private lemma cert293 : ∀ o ∈ runs293, Valid o :=
  valid_cons (o := data293_0) data293_0_cert.property (
    valid_cons (o := data293_1) data293_1_cert.property (
    valid_cons (o := data293_2) data293_2_cert.property (
    valid_cons (o := data293_3) data293_3_cert.property (
    valid_cons (o := data293_4) data293_4_cert.property (
    valid_cons (o := data293_5) data293_5_cert.property (
    valid_cons (o := data293_6) data293_6_cert.property (
    valid_cons (o := data293_7) data293_7_cert.property (
    valid_cons (o := data293_8) data293_8_cert.property (
    valid_cons (o := data293_9) data293_9_cert.property (
    valid_cons (o := data293_10) data293_10_cert.property (
    valid_cons (o := data293_11) data293_11_cert.property (
    valid_cons (o := data293_12) data293_12_cert.property (
    valid_cons (o := data293_13) data293_13_cert.property (
    valid_cons (o := data293_14) data293_14_cert.property (
    valid_cons (o := data293_15) data293_15_cert.property (
    valid_cons (o := data293_16) data293_16_cert.property (
    valid_cons (o := data293_17) data293_17_cert.property (
    valid_cons (o := data293_18) data293_18_cert.property (
    valid_cons (o := data293_19) data293_19_cert.property (
    valid_cons (o := data293_20) data293_20_cert.property (
    valid_cons (o := data293_21) data293_21_cert.property (
    valid_cons (o := data293_22) data293_22_cert.property (
    valid_cons (o := data293_23) data293_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row293 : Covered 293 :=
  col25 293 (by decide) runs293 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert293 (by decide +kernel)


def inputs : List ℕ := [37, 62, 63, 94, 105, 113, 124, 140, 184, 193, 199, 214, 237, 251, 260, 268, 277, 293]

theorem progressions (i : ℕ) (hi : i ∈ inputs) : Covered i := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row37
  · exact row62
  · exact row63
  · exact row94
  · exact row105
  · exact row113
  · exact row124
  · exact row140
  · exact row184
  · exact row193
  · exact row199
  · exact row214
  · exact row237
  · exact row251
  · exact row260
  · exact row268
  · exact row277
  · exact row293

theorem translated (i j : ℕ) (hi : i ∈ inputs) :
    ∃ k ∈ List.range' 1 (2 ^ (135545 + 61236000 * (i + 42567525*j))),
      OeisA249609.isEvil ((2 ^ (135545 + 61236000 * (i + 42567525*j))).choose k) = true := by
  obtain ⟨k, p, hk, hk', _, _, ⟨d, hd⟩, hp⟩ := progressions i hi
  have hb : k ≤ 2 ^ (135545 + 61236000 * (i + 42567525*j)) :=
    le_trans (by omega : k ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  apply witness _ k (by omega) hb
  have h := hp (d*j)
  rw [← mul_assoc, ← hd] at h
  exact h

set_option maxRecDepth 4096 in
theorem restrict (i : ℕ) (hi : i ≤ 300)
    (h : (2*i) % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ)) : i ∈ inputs := by
  rw [Nat.mod_eq_of_lt (by omega : 2*i < 693)] at h
  have sub : ∀ j ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ), j % 2 = 0 → j ≤ 600 → j / 2 ∈ inputs := by decide +kernel
  have hh := sub (2*i) h (by omega) (by omega)
  rwa [show 2*i / 2 = i by omega] at hh

end PascalProgressions

open PascalProgressions

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro i hi h
  rw [← Nat.mul_assoc 30618000 2 i]
  simpa only [Nat.mul_zero, Nat.add_zero] using translated i 0 (restrict i hi h)
