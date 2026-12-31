import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and falling factorial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609

/-!
# Column 23 on the 21 specified lifts of the Pascal-row progression

Write the numerator as 24 blocks of 90 bits separated by constant runs.
Dividing a run by the odd part of 23! follows a periodic sequence of
remainders. Reduce each starting fraction and share its period across
rows. The 462 nonzero starts use 102 cycles, with a total of 753 edges.
Each edge records the final remainder and the change of digit parity.
An edge is verified by folding the quotient in blocks of 2^22 bits.

The general verifier and the expansion below are adapted from the
column 22 proof in the parent reduction. The cycles, their binary
parities and the row references here are for column 23. All entries are
checked in the kernel, including each return to the initial remainder.
-/

namespace PascalColumnTwentyThree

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

private theorem interval {d a l pc u b p v c q e k out : ℕ} (hd : 0 < d)
    (cycle : run d a l = (a, pc)) (start : run d a u = (b, p)) (stop : run d a v = (c, q))
    (he : u + e = k * l + v) (ho : (k * pc + q + p) % 2 = out) :
    run d b e = (c, out) := by
  have rep (j : ℕ) : run d a (j * l + v) = (c, (j * pc + q) % 2) := by
    induction j with
    | zero =>
      have hq : wt ((a * 2 ^ v) / d) % 2 = q := congrArg Prod.snd stop
      simpa [← hq] using stop
    | succ j ih =>
      rw [Nat.succ_mul, show j * l + l + v = l + (j * l + v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1
      omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]
  congr 1
  omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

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

private abbrev Point := ℕ × ℕ × ℕ

private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧
    checkSegQM d (twoPow22 / d) (twoPow22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)

private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)

private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts =>
    decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) &&
    checkPathQM d q m t ts

private theorem checkPathQM_sound {d : ℕ} : ∀ {s : Point} {ts : List Point},
    checkPathQM d (twoPow22 / d) (twoPow22 % d) s ts = true → Path d s ts
  | s, [], _ => Path.nil s
  | s, t :: ts, h => by
    simp only [checkPathQM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact Path.cons ⟨h1, h2, h3, h4⟩ (checkPathQM_sound h5)

private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s :: ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s =>
    obtain rfl := List.mem_singleton.mp hz
    exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s
    obtain ⟨v, c, q⟩ := t
    dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he)
    rw [Nat.add_sub_of_le hle] at hj
    rw [hj]
    congr 1
    omega

private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point :=
  ((0, a, 0) :: xs).getD i (0, a, 0)

private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) :
    pick a xs i ∈ (0, a, 0) :: xs := by
  unfold pick
  by_cases hi : i < ((0, a, 0) :: xs : List Point).length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((0, a, 0) :: xs : List Point).length ≤ i)]

private theorem arc {d a : ℕ} {xs : List Point} (h : Path d (0, a, 0) xs) (i j k e p : ℕ)
    (hd : 0 < d) (ha : a < d) (endOk : (pick a xs xs.length).2.1 = a)
    (width : (pick a xs i).1 + e = k * (pick a xs xs.length).1 + (pick a xs j).1)
    (par : (k * (pick a xs xs.length).2.2 + (pick a xs j).2.2 + (pick a xs i).2.2) % 2 = p) :
    run d (pick a xs i).2.1 e = ((pick a xs j).2.1, p) := by
  have initial : run d a 0 = (a, 0) := by simp [run, state, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, wt]
  have atIndex (v : ℕ) := locate hd h initial _ (pick_mem a xs v)
  have cyc := atIndex xs.length
  rw [show (pick a xs xs.length).2 = (a, (pick a xs xs.length).2.2) from
    congrArg (fun n => (n, (pick a xs xs.length).2.2)) endOk] at cyc
  exact interval hd cyc (atIndex i) (atIndex j) width par

private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0

private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 90) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t)) :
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
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]
  congr 1
  omega

private abbrev Orbit := ℕ × ℕ × List Point

private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧
    (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1

private def checkOrbit (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (twoPow22 / o.1) (twoPow22 % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

private abbrev StepRef := ℕ × ℕ × ℕ

private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, [])
      let d' := o.1
      let a0 := o.2.1
      let pts := o.2.2
      let g := d / d'
      let pi := pick a0 pts i
      let pj := pick a0 pts j
      let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) &&
           (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none

private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) :
    run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl] at h
    injection h with hEq
    rw [← hEq]
    exact zeroRun d w
  · rw [if_neg ha0] at h
    rcases ref with ⟨oid, i, j⟩
    dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]
        exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, [])
      set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i
        set pj := pick o.2.1 o.2.2 j
        set g := d / o.1
        set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) &&
            (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩
          injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc
          rw [hgd, hga, hz] at hsc
          exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h

private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) :
    Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c
      some (n % d, (v + folded 7 (n / d)) % 2)
    else none

private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef}
    (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩
    rw [harc] at h
    dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2,
        checkArc_sound horbs harc, hcond.1, hcond.2, Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]
      exact hs2
    · rw [if_neg hcond] at h; cases h

private def checkSteps (orbs : List Orbit) (d w : ℕ) :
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

private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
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

private def spec23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    spec23.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]; simp only [Nat.succ_sub_one]; ring

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private theorem expandCol23 (w : ℕ) : word w spec23 = (2 ^ (w + 90)).descFactorial 23 := by
  rw [pow_add]; exact falling23 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow23 (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 49308808782358125 w spec23 ws with | some (_, 0) => true | _ => false

private theorem checkRow23_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow23 orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  unfold checkRow23 at h
  cases hcs : checkSteps orbs 49308808782358125 w spec23 ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 49308808782358125) hcs;
              have hpar : wt (word w spec23 / 49308808782358125) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol23] at hpar; exact hpar
    | succ _ => cases h

private def checkRows23 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow23 orbs (30618000 * r + 3016985 - 90) ws && checkRows23 orbs rs wss
  | _, _ => false

private theorem checkRows23_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows23 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (30618000 * r + 3016985)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows23, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow23_sound horbs h.1
      rwa [show 30618000 * r + 3016985 - 90 + 90 = 30618000 * r + 3016985 by omega] at h1
    · exact checkRows23_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h


private def cycle0 : Orbit := (23, 14, [
  (1,5,1), (2,10,1), (3,20,1), (5,11,1),
  (7,21,0), (8,19,1), (9,15,0), (10,7,1),
  (11,14,1)
])

set_option maxRecDepth 4096 in
private lemma cycle0_ok : OrbitValid cycle0 := checkOrbit_sound (by decide +kernel)

private def cycle1 : Orbit := (7436429, 2830654, [
  (455,7129945,0), (720,7357176,0), (815,2926746,0), (1080,6387207,1),
  (1175,5190007,1), (1440,3477300,0), (1535,4543361,1), (1800,2184008,1),
  (1895,2603423,0), (2160,5740561,1), (2255,4220038,0), (2615,1633454,1),
  (2880,3800623,0), (3240,3153977,0), (3335,340162,0), (3600,1214039,1),
  (3695,4866684,1), (3960,2830654,0)
])

set_option maxRecDepth 4096 in
private lemma cycle1_ok : OrbitValid cycle1 := checkOrbit_sound (by decide +kernel)

private def cycle2 : Orbit := (231905038365, 170326200673, [
  (76055,179402979479,0), (83160,170326200673,1)
])

set_option maxRecDepth 4096 in
private lemma cycle2_ok : OrbitValid cycle2 := checkOrbit_sound (by decide +kernel)

private def cycle3 : Orbit := (231905038365, 166659717853, [
  (45815,149154496214,1), (83160,166659717853,0)
])

set_option maxRecDepth 4096 in
private lemma cycle3_ok : OrbitValid cycle3 := checkOrbit_sound (by decide +kernel)

private def cycle4 : Orbit := (231905038365, 12667439413, [
  (23135,128988840704,1), (83160,12667439413,1)
])

set_option maxRecDepth 4096 in
private lemma cycle4_ok : OrbitValid cycle4 := checkOrbit_sound (by decide +kernel)

private def cycle5 : Orbit := (231905038365, 66748061008, [
  (53375,58409046419,1), (83160,66748061008,1)
])

set_option maxRecDepth 4096 in
private lemma cycle5_ok : OrbitValid cycle5 := checkOrbit_sound (by decide +kernel)

private def cycle6 : Orbit := (231905038365, 60331716073, [
  (455,98740357439,1), (83160,60331716073,1)
])

set_option maxRecDepth 4096 in
private lemma cycle6_ok : OrbitValid cycle6 := checkOrbit_sound (by decide +kernel)

private def cycle7 : Orbit := (231905038365, 31916474218, [
  (15575,28160563154,1), (83160,31916474218,1)
])

set_option maxRecDepth 4096 in
private lemma cycle7_ok : OrbitValid cycle7 := checkOrbit_sound (by decide +kernel)

private def cycle8 : Orbit := (231905038365, 8084335888, [
  (68495,7994907644,1), (83160,8084335888,1)
])

set_option maxRecDepth 4096 in
private lemma cycle8_ok : OrbitValid cycle8 := checkOrbit_sound (by decide +kernel)

private def cycle9 : Orbit := (231905038365, 20917025758, [
  (8015,68491874174,1), (83160,20917025758,0)
])

set_option maxRecDepth 4096 in
private lemma cycle9_ok : OrbitValid cycle9 := checkOrbit_sound (by decide +kernel)

private def cycle10 : Orbit := (231905038365, 104329509913, [
  (30695,108823185194,1), (83160,104329509913,0)
])

set_option maxRecDepth 4096 in
private lemma cycle10_ok : OrbitValid cycle10 := checkOrbit_sound (by decide +kernel)

private def cycle11 : Orbit := (4958150707125, 3170492158307, [
  (3527195,3871061646451,1), (5398295,1273935085576,0), (13097700,1517775255932,1), (26195400,4823209060682,1),
  (35335895,4343266475701,0), (39293100,3170492158307,1)
])

set_option maxRecDepth 4096 in
private lemma cycle11_ok : OrbitValid cycle11 := checkOrbit_sound (by decide +kernel)

private def cycle12 : Orbit := (4958150707125, 165552335807, [
  (26195400,1818269238182,0), (26490695,3594831153451,1), (35846195,525499763326,1), (39293100,165552335807,0)
])

set_option maxRecDepth 4096 in
private lemma cycle12_ok : OrbitValid cycle12 := checkOrbit_sound (by decide +kernel)

private def cycle13 : Orbit := (4958150707125, 4522715078432, [
  (6759095,3500576829826,1), (26195400,1217281273682,1), (31083395,4444986488326,0), (39293100,4522715078432,0)
])

set_option maxRecDepth 4096 in
private lemma cycle13_ok : OrbitValid cycle13 := checkOrbit_sound (by decide +kernel)

private def cycle14 : Orbit := (4958150707125, 4222221096182, [
  (13733195,3253275881701,1), (26195400,916787291432,0), (28701995,2308866223201,0), (39293100,4222221096182,0)
])

set_option maxRecDepth 4096 in
private lemma cycle14_ok : OrbitValid cycle14 := checkOrbit_sound (by decide +kernel)

private def cycle15 : Orbit := (4958150707125, 3921727113932, [
  (13097700,2269010211557,0), (26320595,2544035426701,1), (35676095,4432854743701,0), (39293100,3921727113932,0)
])

set_option maxRecDepth 4096 in
private lemma cycle15_ok : OrbitValid cycle15 := checkOrbit_sound (by decide +kernel)

private def cycle16 : Orbit := (4958150707125, 3771480122807, [
  (15774395,988372481326,1), (27000995,280065237451,0), (39293100,3771480122807,1)
])

set_option maxRecDepth 4096 in
private lemma cycle16_ok : OrbitValid cycle16 := checkOrbit_sound (by decide +kernel)

private def cycle17 : Orbit := (4958150707125, 766540300307, [
  (10671395,3237411292576,1), (33124595,1820796804826,0), (39293100,766540300307,0)
])

set_option maxRecDepth 4096 in
private lemma cycle17_ok : OrbitValid cycle17 := checkOrbit_sound (by decide +kernel)

private def cycle18 : Orbit := (4958150707125, 3020245167182, [
  (4207595,1822663227076,0), (9820895,3947584958701,1), (11691995,1350458397826,0), (21047495,3239277714826,1),
  (26195400,4672962069557,0), (28531895,2767072885576,0), (39293100,3020245167182,1)
])

set_option maxRecDepth 4096 in
private lemma cycle18_ok : OrbitValid cycle18 := checkOrbit_sound (by decide +kernel)

private def cycle19 : Orbit := (4958150707125, 315799326932, [
  (7099295,4452452177326,1), (39293100,315799326932,0)
])

set_option maxRecDepth 4096 in
private lemma cycle19_ok : OrbitValid cycle19 := checkOrbit_sound (by decide +kernel)

private def cycle20 : Orbit := (14874452121375, 7188129039352, [
  (3527195,5625509720636,0), (42820295,667359013511,1), (82113395,10583660427761,0), (89812800,3646592819977,0),
  (112266000,6479821795477,1), (117879300,7188129039352,1)
])

set_option maxRecDepth 4096 in
private lemma cycle20_ok : OrbitValid cycle20 := checkOrbit_sound (by decide +kernel)

private def cycle21 : Orbit := (14874452121375, 11541558937477, [
  (26490695,11485142374511,0), (65783795,6526991667386,0), (95426100,8708329961977,0), (117879300,11541558937477,1)
])

set_option maxRecDepth 4096 in
private lemma cycle21_ok : OrbitValid cycle21 := checkOrbit_sound (by decide +kernel)

private def cycle22 : Orbit := (14874452121375, 5945091820852, [
  (11226600,7361706308602,0), (31083395,9682178481011,0), (70376495,4724027773886,0), (117879300,5945091820852,1)
])

set_option maxRecDepth 4096 in
private lemma cycle22_ok : OrbitValid cycle22 := checkOrbit_sound (by decide +kernel)

private def cycle23 : Orbit := (14874452121375, 236639369227, [
  (11226600,1653253856977,0), (13733195,3822545827136,1), (92319395,8780696534261,1), (117879300,236639369227,1)
])

set_option maxRecDepth 4096 in
private lemma cycle23_ok : OrbitValid cycle23 := checkOrbit_sound (by decide +kernel)

private def cycle24 : Orbit := (14874452121375, 6815777800477, [
  (22453200,9649006775977,0), (74969195,2921063880386,1), (114262295,12837365294636,1), (117879300,6815777800477,0)
])

set_option maxRecDepth 4096 in
private lemma cycle24_ok : OrbitValid cycle24 := checkOrbit_sound (by decide +kernel)

private def cycle25 : Orbit := (14874452121375, 2991478610227, [
  (50519700,9366243805102,0), (105587195,2470322907011,1), (117879300,2991478610227,0)
])

set_option maxRecDepth 4096 in
private lemma cycle25_ok : OrbitValid cycle25 := checkOrbit_sound (by decide +kernel)

private def cycle26 : Orbit := (14874452121375, 4758047269852, [
  (10671395,8329955560886,1), (16839900,6882969001477,0), (117879300,4758047269852,0)
])

set_option maxRecDepth 4096 in
private lemma cycle26_ok : OrbitValid cycle26 := checkOrbit_sound (by decide +kernel)

private def cycle27 : Orbit := (14874452121375, 5119199975227, [
  (28066500,8660736194602,0), (50985095,5174768747261,1), (90278195,216618040136,0), (95426100,2285970999727,0),
  (101039400,2994278243602,0), (112266000,4410892731352,0), (117879300,5119199975227,0)
])

set_option maxRecDepth 4096 in
private lemma cycle27_ok : OrbitValid cycle27 := checkOrbit_sound (by decide +kernel)

private def cycle28 : Orbit := (14874452121375, 13518100100227, [
  (85685495,6977732640761,0), (117879300,13518100100227,0)
])

set_option maxRecDepth 4096 in
private lemma cycle28_ok : OrbitValid cycle28 := checkOrbit_sound (by decide +kernel)

private def cycle29 : Orbit := (24350029028325, 20039303112982, [
  (498960,6125000811082,1), (748440,23517878688457,0), (907655,3241362503501,0), (1746360,20039303112982,0)
])

set_option maxRecDepth 4096 in
private lemma cycle29_ok : OrbitValid cycle29 := checkOrbit_sound (by decide +kernel)

private def cycle30 : Orbit := (24350029028325, 15667022350132, [
  (249480,8709871199182,1), (295295,20854229350076,0), (1746360,15667022350132,0)
])

set_option maxRecDepth 4096 in
private lemma cycle30_ok : OrbitValid cycle30 := checkOrbit_sound (by decide +kernel)

private def cycle31 : Orbit := (24350029028325, 14580826814707, [
  (522095,5743737028151,1), (748440,18059402390182,0), (1746360,14580826814707,0)
])

set_option maxRecDepth 4096 in
private lemma cycle31_ok : OrbitValid cycle31 := checkOrbit_sound (by decide +kernel)

private def cycle32 : Orbit := (24350029028325, 13508380589857, [
  (635495,19891777609826,0), (748440,16986956165332,0), (1746360,13508380589857,0)
])

set_option maxRecDepth 4096 in
private lemma cycle32_ok : OrbitValid cycle32 := checkOrbit_sound (by decide +kernel)

private def cycle33 : Orbit := (24350029028325, 10318540536457, [
  (748895,20276758305926,0), (1496880,17275691687407,1), (1746360,10318540536457,0)
])

set_option maxRecDepth 4096 in
private lemma cycle33_ok : OrbitValid cycle33 := checkOrbit_sound (by decide +kernel)

private def cycle34 : Orbit := (24350029028325, 14017105081132, [
  (748440,17495680656607,1), (1678775,4588794939851,1), (1746360,14017105081132,0)
])

set_option maxRecDepth 4096 in
private lemma cycle34_ok : OrbitValid cycle34 := checkOrbit_sound (by decide +kernel)

private def cycle35 : Orbit := (24350029028325, 10703521232557, [
  (249480,3746370081607,1), (1066415,9497298815126,1), (1746360,10703521232557,0)
])

set_option maxRecDepth 4096 in
private lemma cycle35_ok : OrbitValid cycle35 := checkOrbit_sound (by decide +kernel)

private def cycle36 : Orbit := (24350029028325, 8462383608832, [
  (249480,1505232457882,0), (340655,8727337422926,0), (498960,18898110335257,1), (997920,4983808033357,0),
  (1496880,15419534759782,0), (1746360,8462383608832,1)
])

set_option maxRecDepth 4096 in
private lemma cycle36_ok : OrbitValid cycle36 := checkOrbit_sound (by decide +kernel)

private def cycle37 : Orbit := (24350029028325, 7431185315707, [
  (113855,3722588373626,0), (1746360,7431185315707,0)
])

set_option maxRecDepth 4096 in
private lemma cycle37_ok : OrbitValid cycle37 := checkOrbit_sound (by decide +kernel)

private def cycle38 : Orbit := (24790753535625, 16299337050376, [
  (4717895,17944344255293,0), (6418895,10114702916543,1), (11907000,5357436609751,1), (13608000,22425868086001,0),
  (22578395,19806100449668,1), (42139895,20305368401543,1), (43840895,12475727062793,1), (60850895,21485880474668,0),
  (63402395,15130712713418,1), (66339000,7228524915376,1), (67189500,672716762251,1), (69741000,4718186989126,0),
  (74844000,952680099751,1), (76159895,17846357087168,1), (78711395,23347636669043,0), (82113395,16311224786543,0),
  (82963895,23174992610918,1), (85050000,9589549061626,1), (88452000,7079211135376,0), (93555000,3313704246001,1),
  (102060000,12127883321626,1), (110565000,12319191602251,0), (111030395,12550383952793,0), (111415500,13308395394751,1),
  (115282895,19922751840293,1), (119070000,10354782184126,0), (119920500,13499703675376,1), (123322500,7755789201001,0),
  (124173000,19523581487251,1), (133143395,1305189896543,1), (136930500,21427332182251,1), (137781000,12715806330376,0),
  (151003895,22568405379668,0), (154405895,2597687304668,1), (170565395,3666214042793,0), (172651500,17703819793501,1),
  (182007000,18884331866626,0), (182472395,16763832182168,1), (183322895,15004729211543,0), (185023895,10408664420918,1),
  (190126895,24644800132793,1), (196465500,16299337050376,0)
])

set_option maxRecDepth 4096 in
private lemma cycle38_ok : OrbitValid cycle38 := checkOrbit_sound (by decide +kernel)

private def cycle39 : Orbit := (193367877577875, 56472909845039, [
  (9140495,54326808391927,0), (16839900,28848927333914,1), (42820295,26702825880802,0), (50519700,166968839889539,0),
  (59660195,109574773414177,1), (117879300,56472909845039,1)
])

set_option maxRecDepth 4096 in
private lemma cycle39_ok : OrbitValid cycle39 := checkOrbit_sound (by decide +kernel)

private def cycle40 : Orbit := (193367877577875, 149280756226289, [
  (15264095,1699300208677,1), (65783795,56947265230927,1), (84199500,11160843670664,0), (117879300,149280756226289,1)
])

set_option maxRecDepth 4096 in
private lemma cycle40_ok : OrbitValid cycle40 := checkOrbit_sound (by decide +kernel)

private def cycle41 : Orbit := (193367877577875, 176249624527664, [
  (16839900,148625642016539,1), (36696695,181418965083427,0), (70376495,153794982572302,0), (117879300,176249624527664,0)
])

set_option maxRecDepth 4096 in
private lemma cycle41_ok : OrbitValid cycle41 := checkOrbit_sound (by decide +kernel)

private def cycle42 : Orbit := (193367877577875, 51013624763789, [
  (13733195,122349500504302,0), (16839900,23389642252664,1), (97932695,149973483015427,0), (117879300,51013624763789,1)
])

set_option maxRecDepth 4096 in
private lemma cycle42_ok : OrbitValid cycle42 := checkOrbit_sound (by decide +kernel)

private def cycle43 : Orbit := (193367877577875, 93923605502414, [
  (7609595,45264395157052,1), (33679800,38675640480164,1), (74969195,183384307712677,1), (117879300,93923605502414,0)
])

set_option maxRecDepth 4096 in
private lemma cycle43_ok : OrbitValid cycle43 := checkOrbit_sound (by decide +kernel)

private def cycle44 : Orbit := (193367877577875, 77545750258664, [
  (16839900,49921767747539,1), (71907395,18732269662177,1), (105587195,184476164728927,1), (117879300,77545750258664,1)
])

set_option maxRecDepth 4096 in
private lemma cycle44_ok : OrbitValid cycle44 := checkOrbit_sound (by decide +kernel)

private def cycle45 : Orbit := (193367877577875, 187168194690164, [
  (10671395,46574623576552,1), (78030995,184694536132177,0), (84199500,49048282134539,1), (117879300,187168194690164,1)
])

set_option maxRecDepth 4096 in
private lemma cycle45_ok : OrbitValid cycle45 := checkOrbit_sound (by decide +kernel)

private def cycle46 : Orbit := (193367877577875, 136178472031289, [
  (6078695,181528150785052,1), (22918595,71032220740552,0), (33679800,80930507009039,0), (39758495,153904168273927,1),
  (50519700,53306524497914,0), (84199500,191426437053539,0), (90278195,15784255718302,0), (101039400,163802454542414,1),
  (107118095,98656203251677,0), (117879300,136178472031289,1)
])

set_option maxRecDepth 4096 in
private lemma cycle46_ok : OrbitValid cycle46 := checkOrbit_sound (by decide +kernel)

private def cycle47 : Orbit := (193367877577875, 92395005679664, [
  (85685495,137526313030177,1), (117879300,92395005679664,0)
])

set_option maxRecDepth 4096 in
private lemma cycle47_ok : OrbitValid cycle47 := checkOrbit_sound (by decide +kernel)

private def cycle48 : Orbit := (223116781820625, 10441997786639, [
  (110179895,9326970311977,0), (278578895,189945317500102,1), (952174895,19951578970102,1), (1768189500,10441997786639,1)
])

set_option maxRecDepth 4096 in
private lemma cycle48_ok : OrbitValid cycle48 := checkOrbit_sound (by decide +kernel)

private def cycle49 : Orbit := (223116781820625, 170063094662264, [
  (48943895,79457786355727,0), (890938895,90082395013852,1), (1768189500,170063094662264,1)
])

set_option maxRecDepth 4096 in
private lemma cycle49_ok : OrbitValid cycle49 := checkOrbit_sound (by decide +kernel)

private def cycle50 : Orbit := (223116781820625, 122441330953514, [
  (1013410895,114733166880727,1), (1434408395,8487080299477,1), (1768189500,122441330953514,1)
])

set_option maxRecDepth 4096 in
private lemma cycle50_ok : OrbitValid cycle50 := checkOrbit_sound (by decide +kernel)

private def cycle51 : Orbit := (223116781820625, 205338475187264, [
  (1074646895,190113295502602,1), (1495644395,83867208921352,1), (1768189500,205338475187264,1)
])

set_option maxRecDepth 4096 in
private lemma cycle51_ok : OrbitValid cycle51 := checkOrbit_sound (by decide +kernel)

private def cycle52 : Orbit := (223116781820625, 171826863688514, [
  (209688395,120906358472602,0), (1135882895,110281749814477,0), (1768189500,171826863688514,0)
])

set_option maxRecDepth 4096 in
private lemma cycle52_ok : OrbitValid cycle52 := checkOrbit_sound (by decide +kernel)

private def cycle53 : Orbit := (223116781820625, 174472517227889, [
  (408705395,91846164040102,1), (1166500895,123719990014477,0), (1768189500,174472517227889,1)
])

set_option maxRecDepth 4096 in
private lemma cycle53_ok : OrbitValid cycle53 := checkOrbit_sound (by decide +kernel)

private def cycle54 : Orbit := (223116781820625, 140079021216014, [
  (10671395,217871660415727,0), (1526262395,58502530543852,0), (1768189500,140079021216014,0)
])

set_option maxRecDepth 4096 in
private lemma cycle54_ok : OrbitValid cycle54 := checkOrbit_sound (by decide +kernel)

private def cycle55 : Orbit := (223116781820625, 216802973857889, [
  (561795395,81431527885102,1), (730194395,38933093252602,1), (814393895,17683875936352,1), (1235391395,134554571175727,1),
  (1487989895,70806919226977,1), (1768189500,216802973857889,1)
])

set_option maxRecDepth 4096 in
private lemma cycle55_ok : OrbitValid cycle55 := checkOrbit_sound (by decide +kernel)

private def cycle56 : Orbit := (223116781820625, 118913792901014, [
  (1618116395,21211413988852,1), (1768189500,118913792901014,0)
])

set_option maxRecDepth 4096 in
private lemma cycle56_ok : OrbitValid cycle56 := checkOrbit_sound (by decide +kernel)

private def cycle57 : Orbit := (322279795963125, 241414892121118, [
  (2166395,292660843361699,0), (3016895,173709087313574,0), (14458500,23650076102368,1), (25515000,4663895764243,0),
  (44226000,81397180517368,1), (50179500,171414725634868,1), (52345895,112443776957324,1), (56598395,302366239061699,1),
  (59535000,48641470029868,0), (60000395,78778185622949,1), (60385500,107541090184243,1), (60850895,310130555621699,0),
  (63402395,9323947644824,1), (78246000,125374754782993,1), (78711395,278284725981074,1), (79096500,184274374937368,0),
  (82113395,208830488002949,0), (87601500,2601499177993,0), (88066895,216898098178574,1), (95256000,182393954520493,1),
  (98658000,207809959509868,0), (103375895,317712896012324,1), (114432395,200580901657949,0), (114817500,191917374051118,1),
  (132678000,13580728063618,0), (134379000,33294813079243,1), (134844395,232244755129199,0), (145900895,143137090858574,1),
  (148837500,81761132856118,0), (149302895,157755843131699,0), (149688000,210721578219868,1), (152239500,23104147594243,1),
  (152704895,158362430362949,1), (156957395,40017261546074,1), (162910895,48084871721699,0), (163761395,279437241720449,1),
  (166698000,295765108041118,0), (177369395,295875755687324,1), (187110000,41908351762993,0), (194764500,249725137189243,0),
  (195229895,236005595962949,0), (196465500,241414892121118,0)
])

set_option maxRecDepth 4096 in
private lemma cycle57_ok : OrbitValid cycle57 := checkOrbit_sound (by decide +kernel)

private def cycle58 : Orbit := (580103632733625, 316721009624092, [
  (21432600,37751541972217,0), (26025300,325674237157342,0), (27556200,530943356212342,0), (30618000,8271402533467,1),
  (32103995,310256434725956,0), (38227595,328708818300581,1), (50474795,113394614696081,0), (61191095,467265473662706,1),
  (65828700,63410181854092,0), (88747295,411580765833956,1), (91854000,47141512311967,1), (105587195,52468993189331,0),
  (108648995,376968898418831,1), (116348400,229154076920842,0), (137736095,433090349054081,1), (150028200,533017884543217,0),
  (153045095,567497947754456,1), (185238900,537712869713092,0), (188300700,342925578014092,0), (189786695,577324660900706,1),
  (211219295,200524804592831,1), (217387800,560641867054342,1), (224997395,424901421432206,0), (237244595,512249982732206,0),
  (251067600,284402041943092,0), (257146295,301084835789456,0), (258722100,453203136655342,0), (269393495,85770632184956,0),
  (278578895,504388612215206,0), (278623800,574290079757467,0), (289295195,101602558920581,1), (295418795,145276839570581,0),
  (301542395,365504399748206,1), (309241800,38843398988467,1), (310772700,571997180023342,0), (313789595,301521578595956,0),
  (313834500,503319373701217,0), (316896300,560751052755967,0), (319958100,12857202001717,1), (323019900,398173543036342,0),
  (327567695,349344915907706,0), (353637900,316721009624092,1)
])

set_option maxRecDepth 4096 in
private lemma cycle58_ok : OrbitValid cycle58 := checkOrbit_sound (by decide +kernel)

private def cycle59 : Orbit := (580103632733625, 552400849875736, [
  (1485995,169272571992773,0), (6078695,424767113795273,0), (16839900,248537042253361,1), (18325895,307392484548398,1),
  (32103995,90222124016273,1), (64252895,62707327206773,1), (79606800,535258694720611,0), (82668600,298871650702486,1),
  (84199500,193289077231111,0), (102525395,417888414592898,1), (102570300,313502534720236,0), (116348400,271247668191361,0),
  (130081595,487985635036148,0), (131612495,35083344695648,1), (143904600,262403626359736,0), (163761395,184121827413773,1),
  (163806300,176146922075986,1), (180646200,452386747187236,1), (182177100,498135556168111,0), (194379395,407734144341773,0),
  (195910295,5275648152023,1), (195955200,380214998413111,1), (208157495,341895166261898,0), (209733300,110963058205861,0),
  (211264200,207155661337486,0), (214326000,424762764676111,1), (229590095,281515473263273,0), (231165900,120898957053736,1),
  (243413100,83339075694736,0), (246474900,48727208279611,0), (257146295,175059414178898,0), (260208095,101577436985273,0),
  (261738995,380110161830648,1), (275562000,463960431559486,0), (278578895,518230074386273,1), (304604195,335016467059523,1),
  (304649100,147758639653486,1), (307665995,9315519112148,0), (321444095,473136379615148,1), (327567695,73953454474148,0),
  (342921600,408712466537236,1), (353637900,552400849875736,0)
])

set_option maxRecDepth 4096 in
private lemma cycle59_ok : OrbitValid cycle59 := checkOrbit_sound (by decide +kernel)

private def cycle60 : Orbit := (580103632733625, 230278315213819, [
  (67359600,340774245258319,1), (84199500,368398227769444,0), (177539495,437309081171717,0), (278578895,520181028705092,0),
  (329098595,271565186104967,0), (353637900,230278315213819,1)
])

set_option maxRecDepth 4096 in
private lemma cycle60_ok : OrbitValid cycle60 := checkOrbit_sound (by decide +kernel)

private def cycle61 : Orbit := (580103632733625, 449850761181694, [
  (32103995,5916374051342,1), (183663095,420276111718217,1), (336798000,422226778670569,1), (353637900,449850761181694,1)
])

set_option maxRecDepth 4096 in
private lemma cycle61_ok : OrbitValid cycle61 := checkOrbit_sound (by decide +kernel)

private def cycle62 : Orbit := (580103632733625, 261723797281819, [
  (185238900,565587604904194,1), (205095695,468754563239717,1), (306135095,551626510773092,1), (353637900,261723797281819,0)
])

set_option maxRecDepth 4096 in
private lemma cycle62_ok : OrbitValid cycle62 := checkOrbit_sound (by decide +kernel)

private def cycle63 : Orbit := (580103632733625, 533377822924819, [
  (13733195,150696614406092,0), (185238900,257137997813569,0), (266331695,67824666872717,1), (353637900,533377822924819,0)
])

set_option maxRecDepth 4096 in
private lemma cycle63_ok : OrbitValid cycle63 := checkOrbit_sound (by decide +kernel)

private def cycle64 : Orbit := (580103632733625, 351037701211069, [
  (16839900,378661683722194,0), (74969195,455979836149592,0), (226528295,290235941082842,1), (353637900,351037701211069,1)
])

set_option maxRecDepth 4096 in
private lemma cycle64_ok : OrbitValid cycle64 := checkOrbit_sound (by decide +kernel)

private def cycle65 : Orbit := (580103632733625, 234645743278819, [
  (4547795,424861911186467,0), (105587195,507733858719842,0), (303118200,151773795745444,1), (353637900,234645743278819,0)
])

set_option maxRecDepth 4096 in
private lemma cycle65_ok : OrbitValid cycle65 := checkOrbit_sound (by decide +kernel)

private def cycle66 : Orbit := (580103632733625, 151555424342194, [
  (10671395,130388073903842,0), (101039400,317299319408944,1), (212750195,296131968970592,0), (353637900,151555424342194,0)
])

set_option maxRecDepth 4096 in
private lemma cycle66_ok : OrbitValid cycle66 := checkOrbit_sound (by decide +kernel)

private def cycle67 : Orbit := (580103632733625, 503024197873069, [
  (6078695,63893981614217,0), (56598395,395381771747717,0), (84199500,61040477695069,1), (208157495,229637876680967,0),
  (252598500,337280302806319,1), (258677195,561125666814467,1), (286278300,392528267828569,0), (309196895,312509824214342,0),
  (336798000,475400215361944,1), (353637900,503024197873069,0)
])

set_option maxRecDepth 4096 in
private lemma cycle67_ok : OrbitValid cycle67 := checkOrbit_sound (by decide +kernel)

private def cycle68 : Orbit := (580103632733625, 321230004667444, [
  (203564795,375728345455217,1), (353637900,321230004667444,1)
])

set_option maxRecDepth 4096 in
private lemma cycle68_ok : OrbitValid cycle68 := checkOrbit_sound (by decide +kernel)

private def cycle69 : Orbit := (1826252177124375, 201713283393092, [
  (16624895,1127698315623706,1), (74844000,723499619714342,0), (91468895,1388591483784331,0), (110179895,84125642981206,0),
  (112266000,984392787874967,0), (130977000,201713283393092,0)
])

set_option maxRecDepth 4096 in
private lemma cycle69_ok : OrbitValid cycle69 := checkOrbit_sound (by decide +kernel)

private def cycle70 : Orbit := (1826252177124375, 307926707584967, [
  (37422000,568819875745592,0), (86365895,1389622682077456,0), (105076895,85156841274331,0), (130977000,307926707584967,1)
])

set_option maxRecDepth 4096 in
private lemma cycle70_ok : OrbitValid cycle70 := checkOrbit_sound (by decide +kernel)

private def cycle71 : Orbit := (1826252177124375, 424452114708092, [
  (40438895,1138010298554956,0), (96571895,877117130394331,1), (112266000,1207131619189967,1), (130977000,424452114708092,1)
])

set_option maxRecDepth 4096 in
private lemma cycle71_ok : OrbitValid cycle71 := checkOrbit_sound (by decide +kernel)

private def cycle72 : Orbit := (1826252177124375, 46002341131217, [
  (26830895,1034890469242456,1), (101674895,1295783637403081,0), (112266000,828681845613092,1), (130977000,46002341131217,0)
])

set_option maxRecDepth 4096 in
private lemma cycle72_ok : OrbitValid cycle72 := checkOrbit_sound (by decide +kernel)

private def cycle73 : Orbit := (1826252177124375, 64563910407467, [
  (88066895,239836585243081,0), (93555000,1629922919371217,0), (106777895,761622921564331,0), (130977000,64563910407467,0)
])

set_option maxRecDepth 4096 in
private lemma cycle73_ok : OrbitValid cycle73 := checkOrbit_sound (by decide +kernel)

private def cycle74 : Orbit := (1826252177124375, 1026671917893092, [
  (62551895,1572144779960581,0), (112266000,1809351422374967,0), (118684895,1311251611799956,0), (130977000,1026671917893092,0)
])

set_option maxRecDepth 4096 in
private lemma cycle74_ok : OrbitValid cycle74 := checkOrbit_sound (by decide +kernel)

private def cycle75 : Orbit := (1826252177124375, 735873999231842, [
  (37422000,996767167392467,0), (57448895,223337412553081,0), (76159895,745123748874331,1), (130977000,735873999231842,0)
])

set_option maxRecDepth 4096 in
private lemma cycle75_ok : OrbitValid cycle75 := checkOrbit_sound (by decide +kernel)

private def cycle76 : Orbit := (1826252177124375, 1696950808424342, [
  (18711000,914271303942467,0), (28531895,1586581556064331,1), (37422000,131591799460592,0), (65953895,803902051582456,1),
  (74844000,392484967621217,0), (84664895,1325688387903706,0), (93555000,1436057640263717,0), (103375895,21222547100581,1),
  (122086895,543008883421831,1), (130977000,1696950808424342,0)
])

set_option maxRecDepth 4096 in
private lemma cycle76_ok : OrbitValid cycle76 := checkOrbit_sound (by decide +kernel)

private def cycle77 : Orbit := (1826252177124375, 707000447024342, [
  (111880895,102687212257456,1), (130977000,707000447024342,1)
])

set_option maxRecDepth 4096 in
private lemma cycle77_ok : OrbitValid cycle77 := checkOrbit_sound (by decide +kernel)

private def cycle78 : Orbit := (2900518163668125, 785696740951058, [
  (110179895,895913104703494,1), (199017000,1327257821011058,1), (206671500,766043314658558,1), (214326000,2096471088959183,0),
  (217342895,2321332439417869,0), (224997395,1765577218146619,1), (278578895,2415232142815369,1), (329143500,109837247892308,0),
  (375070500,904163227214183,0), (385741895,940133313861619,0), (416359895,2122068533952244,1), (497542500,247957160447933,0),
  (520506000,2221488717319808,0), (546486395,2762988602490994,1), (577104395,918296173536619,1), (607722395,460808083727869,1),
  (688905000,2359608629875433,0), (696559500,663408755131058,0), (722539895,1078253226417244,0), (730194395,522498005145994,1),
  (737848895,2488932491412244,0), (860320895,1289527559061619,1), (890938895,2597572264529119,1), (913902395,1056416086092244,1),
  (926194500,95097178172933,0), (972121500,1267751613625433,0), (1002739500,662316898114808,0), (1044028895,688460271615994,1),
  (1094593500,233217090728558,0), (1204773395,619673279592244,0), (1247683500,232671162220433,1), (1255338000,2319755848782308,0),
  (1331883000,1751990200332308,0), (1339537500,938556723226058,1), (1380826895,826580184171619,0), (1411444895,2765172316523494,1),
  (1462009500,912898083344183,0), (1510953395,1845828708840994,0), (1653372000,1637345213626058,0), (1732933895,1492612964084119,0),
  (1737571500,256146088069808,0), (1768189500,785696740951058,0)
])

set_option maxRecDepth 4096 in
private lemma cycle78_ok : OrbitValid cycle78 := checkOrbit_sound (by decide +kernel)

private def cycle79 : Orbit := (2900518163668125, 169351073965973, [
  (168399000,1550550199522223,1), (278578895,1597243400926714,0), (1094593500,445590899077223,1), (1768189500,169351073965973,0)
])

set_option maxRecDepth 4096 in
private lemma cycle79_ok : OrbitValid cycle79 := checkOrbit_sound (by decide +kernel)

private def cycle80 : Orbit := (2900518163668125, 1142741603952848, [
  (841995000,2247700904397848,0), (890938895,1654565894279839,0), (1768189500,1142741603952848,1)
])

set_option maxRecDepth 4096 in
private lemma cycle80_ok : OrbitValid cycle80 := checkOrbit_sound (by decide +kernel)

private def cycle81 : Orbit := (2900518163668125, 1135644533347223, [
  (1013410895,2422687305211714,1), (1347192000,583164883124723,1), (1768189500,1135644533347223,0)
])

set_option maxRecDepth 4096 in
private lemma cycle81_ok : OrbitValid cycle81 := checkOrbit_sound (by decide +kernel)

private def cycle82 : Orbit := (2900518163668125, 1699588682240348, [
  (1074646895,978160472712964,1), (1347192000,1147109032017848,1), (1768189500,1699588682240348,0)
])

set_option maxRecDepth 4096 in
private lemma cycle82_ok : OrbitValid cycle82 := checkOrbit_sound (by decide +kernel)

private def cycle83 : Orbit := (2900518163668125, 2011313860379723, [
  (926194500,906354559934723,0), (1135882895,2055823347751714,0), (1768189500,2011313860379723,0)
])

set_option maxRecDepth 4096 in
private lemma cycle83_ok : OrbitValid cycle83 := checkOrbit_sound (by decide +kernel)

private def cycle84 : Orbit := (2900518163668125, 1221355309122848, [
  (757795500,1635715046789723,1), (1166500895,1207450446125464,0), (1768189500,1221355309122848,1)
])

set_option maxRecDepth 4096 in
private lemma cycle84_ok : OrbitValid cycle84 := checkOrbit_sound (by decide +kernel)

private def cycle85 : Orbit := (2900518163668125, 1059760470717848, [
  (10671395,634225512594214,0), (252598500,231040995384098,1), (1768189500,1059760470717848,1)
])

set_option maxRecDepth 4096 in
private lemma cycle85_ok : OrbitValid cycle85 := checkOrbit_sound (by decide +kernel)

private def cycle86 : Orbit := (2900518163668125, 712549939550348, [
  (561795395,2136074838446089,0), (841995000,1817509239995348,0), (1094593500,988789764661598,1), (1515591000,1541269414884098,1),
  (1599790500,2231868977662223,1), (1768189500,712549939550348,1)
])

set_option maxRecDepth 4096 in
private lemma cycle86_ok : OrbitValid cycle86 := checkOrbit_sound (by decide +kernel)

private def cycle87 : Orbit := (2900518163668125, 1266121446789098, [
  (1618116395,1620172398267964,1), (1768189500,1266121446789098,1)
])

set_option maxRecDepth 4096 in
private lemma cycle87_ok : OrbitValid cycle87 := checkOrbit_sound (by decide +kernel)

private def cycle88 : Orbit := (3287253918823875, 1628172925509017, [
  (14243495,1116008943450481,0), (33634895,1525600905479731,0), (35721000,1039152460476017,0), (40824000,2915108395329017,0),
  (42820295,3073635783118981,1), (44906400,1471637024612642,1), (46902695,2761182700302106,1), (48988800,3172495489293017,1),
  (53026295,2935661451498856,0), (53071200,442707367732517,1), (54046895,1821348575947981,1), (57108695,3051980618963356,1),
  (57153600,1714793582131517,0), (59194800,2207912605903892,1), (80627400,882616559579642,1), (96912095,2042231250335356,0),
  (98953295,99453666087856,0), (100018800,1779759074598392,1), (109159295,3248733253291606,0), (113286600,2340937185717017,1),
  (119365295,2824910754817231,1), (120385895,1996446046120606,0), (126554400,329481795147392,0), (136760400,1508760163165142,0),
  (142839095,2779125550602481,0), (147987000,2291439667647017,0), (154065695,1526838343431481,0), (162230495,2474097095496106,0),
  (181621895,882751889545606,0), (181666800,1352224262268767,1), (184683695,3256776599977981,0), (194889695,1832485517513731,0),
  (194934600,198313372261892,1), (199017000,755779169525267,1), (201058200,2249366777287517,1), (205095695,2837903853310606,1),
  (207181800,2442407097760517,1), (220449600,2288964791743517,0), (224487095,3247495815339856,1), (224532000,845493421027142,0),
  (228569495,1362877814824606,0), (235758600,1628172925509017,1)
])

set_option maxRecDepth 4096 in
private lemma cycle88_ok : OrbitValid cycle88 := checkOrbit_sound (by decide +kernel)

private def cycle89 : Orbit := (3792985290950625, 2593182902500558, [
  (30618000,2285489196421183,0), (168399000,1148236124995558,0), (199017000,840542418916183,1), (229635000,2181972752380558,1),
  (278578895,1962316987466369,1), (600067895,1647484216280744,1), (719523000,3525544805376808,0), (750141000,579252636027433,1),
  (921556895,13352213460119,1), (1041012000,1201779113292433,0), (1132866000,3412033670187433,0), (1163484000,2279777944336183,0),
  (1194102000,158047794758683,1), (1243045895,2007293097635744,1), (1576827000,2001354405192433,1), (1714608000,3007962585173683,1),
  (1886023895,3521488806671369,0), (1959552000,1206062552356183,0), (2036097000,519284489134933,0), (2207512895,2876831227576994,1),
  (2480058000,3231415322999308,0), (2529001895,253224801030119,0), (2679075000,654212819643058,1), (2801547000,1567299246732433,0),
  (2850490895,3071727704977619,1), (2862783000,786999430619308,0), (3061800000,2827344237985558,0), (3171979895,3251632145655119,0),
  (3245508000,816269597554933,1), (3536379000,2593182902500558,0)
])

set_option maxRecDepth 4096 in
private lemma cycle89_ok : OrbitValid cycle89 := checkOrbit_sound (by decide +kernel)

private def cycle90 : Orbit := (5478756531373125, 3033492003228979, [
  (56133000,5381530516674604,0), (222445895,4641130041021347,0), (278578895,3075771032057597,1), (280665000,3816171507710854,1),
  (390844895,5423809545503222,1), (392931000,3033492003228979,0)
])

set_option maxRecDepth 4096 in
private lemma cycle90_ok : OrbitValid cycle90 := checkOrbit_sound (by decide +kernel)

private def cycle91 : Orbit := (5478756531373125, 555522504849604, [
  (105076895,4347238527480722,0), (224532000,4468920027258979,0), (273475895,5129918031962597,0), (392931000,555522504849604,0)
])

set_option maxRecDepth 4096 in
private lemma cycle91_ok : OrbitValid cycle91 := checkOrbit_sound (by decide +kernel)

private def cycle92 : Orbit := (5478756531373125, 3775954774278979, [
  (227548895,3029367108866972,0), (280665000,4558634278760854,1), (339814895,5377405622312597,1), (392931000,3775954774278979,1)
])

set_option maxRecDepth 4096 in
private lemma cycle92_ok : OrbitValid cycle92 := checkOrbit_sound (by decide +kernel)

private def cycle93 : Orbit := (5478756531373125, 4552447089002104, [
  (8119895,2336401855886972,0), (280665000,5335126593483979,0), (288784895,5467119873814472,1), (392931000,4552447089002104,1)
])

set_option maxRecDepth 4096 in
private lemma cycle93_ok : OrbitValid cycle93 := checkOrbit_sound (by decide +kernel)

private def cycle94 : Orbit := (5478756531373125, 4852525792301479, [
  (168399000,939128269892104,1), (181621895,3310884242890097,0), (350020895,4093563747371972,0), (392931000,4852525792301479,0)
])

set_option maxRecDepth 4096 in
private lemma cycle94_ok : OrbitValid cycle94 := checkOrbit_sound (by decide +kernel)

private def cycle95 : Orbit := (5478756531373125, 4407048129671479, [
  (99973895,990688083358847,1), (280665000,5189727634153354,0), (380638895,4121406101286347,0), (392931000,4407048129671479,0)
])

set_option maxRecDepth 4096 in
private lemma cycle95_ok : OrbitValid cycle95 := checkOrbit_sound (by decide +kernel)

private def cycle96 : Orbit := (5478756531373125, 4787560299834604, [
  (207136895,3725425956726347,0), (224532000,3222201290870854,1), (375535895,4508105461208222,1), (392931000,4787560299834604,0)
])

set_option maxRecDepth 4096 in
private lemma cycle96_ok : OrbitValid cycle96 := checkOrbit_sound (by decide +kernel)

private def cycle97 : Orbit := (5478756531373125, 2009512098155854, [
  (56133000,4357550611601479,0), (112266000,1226832593673979,0), (140797895,959752134565097,0), (168399000,3574871107119604,0),
  (196930895,4873149656974472,0), (224532000,444153089192104,1), (253063895,3307790648010722,1), (309196895,1742431639046972,1),
  (365329895,177072630083222,0), (392931000,2009512098155854,1)
])

set_option maxRecDepth 4096 in
private lemma cycle97_ok : OrbitValid cycle97 := checkOrbit_sound (by decide +kernel)

private def cycle98 : Orbit := (5478756531373125, 1647561497268979, [
  (242857895,2209564465832597,0), (392931000,1647561497268979,1)
])

set_option maxRecDepth 4096 in
private lemma cycle98_ok : OrbitValid cycle98 := checkOrbit_sound (by decide +kernel)

private def cycle99 : Orbit := (9861761756471625, 5347674001244177, [
  (64297800,4412170909721177,1), (110179895,7287954559229236,1), (128595600,8193162571293302,1), (171415895,3074478333520486,0),
  (174477695,934329395968861,0), (192893400,8115203980333052,1), (202033895,7828096225168111,0), (235713695,8297703927857236,1),
  (241837295,1873544801347111,1), (244899095,9166385369985736,1), (247960895,2738513929620361,0), (257191200,7608473139091427,0),
  (278578895,9635993072674861,0), (300011495,2801623265159611,1), (303073295,9236919333235486,1), (321489000,9245603549256677,0),
  (336753095,9706527035924611,1), (401050895,4210446373226986,1), (450084600,5230736114803802,1), (492904895,4321815788884486,1),
  (499028495,3471695916032236,1), (505152095,2192803792898611,1), (514382400,8582955526094552,1), (563326295,548248755022861,0),
  (627624095,6200246599640986,1), (630685895,1487464160401111,0), (633747695,5350126726788736,0), (642978000,9284582844736802,0),
  (652118495,8373806361889861,0), (707275800,5347674001244177,0)
])

set_option maxRecDepth 4096 in
private lemma cycle99_ok : OrbitValid cycle99 := checkOrbit_sound (by decide +kernel)

private def cycle100 : Orbit := (16436269594119375, 16030070871898637, [
  (10206000,13910958379526762,0), (18325895,4681327424945266,1), (38737895,14840693008812766,0), (56133000,1159160286743012,1),
  (66339000,15476317388490512,0), (76545000,7640241559033637,0), (99973895,13875491406447766,1), (145900895,5290765616182141,1),
  (151003895,16406052017776516,0), (166312895,6874686194422141,0), (191827895,8854586917222141,1), (207136895,752461928139016,1),
  (227548895,6624105009192766,1), (239841000,175397115101762,0), (250047000,6631729628357387,0), (273475895,5185583390283391,0),
  (278578895,8440045203385891,0), (314299895,7638804129627766,1), (347004000,6866842839189887,0), (365329895,7310883072414016,0),
  (377622000,10514191201973012,1), (387828000,15541282880957387,0), (398034000,3417484548686762,0), (487801895,4665859450548391,0),
  (525609000,3726844036624262,0), (554140895,9098980912692766,0), (571536000,13128278875044887,0), (635788895,13290801974245891,0),
  (653184000,11182407695918012,0), (656200895,7013897963994016,1), (678699000,11244279593505512,0), (727642895,14701481239240891,0),
  (826686000,6600793679563637,1), (893025000,13193244367511762,1), (901144895,16016259062975266,1), (933849000,2572933146617387,0),
  (954261000,9768634836043637,0), (982792895,15920357621714641,1), (1020600000,9214881352635512,1), (1081836000,7219512655438637,0),
  (1089955895,4941189394812766,0), (1178793000,16030070871898637,1)
])

set_option maxRecDepth 4096 in
private lemma cycle100_ok : OrbitValid cycle100 := checkOrbit_sound (by decide +kernel)

private def cycle101 : Orbit := (49308808782358125, 1, [
  (48943895,26371212379975418,1), (110179895,40218143060057918,1), (278578895,9693642385264793,1), (814393895,30092807019863543,0),
  (890938895,21675135353084168,1), (952174895,35522066033166668,0), (1013410895,42937412959028543,0), (1074646895,37489592376449168,1),
  (1135882895,6315436776987293,1), (1166500895,17526624619842293,1), (1487989895,6612421885407293,1), (1778860895,12357227576406668,1),
  (1977877895,1619359750096043,0), (2176894895,31614855700516043,1), (2329984895,1916344858516043,1), (2498383895,20700652966081043,1),
  (3003580895,27744768506417918,1), (3202597895,40589374445582918,0), (3263833895,35141553863003543,1), (3294451895,33489574197417293,1),
  (3386305895,19958190195031043,1), (3536379000,1,0)
])

set_option maxRecDepth 4096 in
private lemma cycle101_ok : OrbitValid cycle101 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20, cycle21, cycle22, cycle23, cycle24, cycle25, cycle26, cycle27, cycle28, cycle29, cycle30, cycle31, cycle32, cycle33, cycle34, cycle35, cycle36, cycle37, cycle38, cycle39, cycle40, cycle41, cycle42, cycle43, cycle44, cycle45, cycle46, cycle47, cycle48, cycle49, cycle50, cycle51, cycle52, cycle53, cycle54, cycle55, cycle56, cycle57, cycle58, cycle59, cycle60, cycle61, cycle62, cycle63, cycle64, cycle65, cycle66, cycle67, cycle68, cycle69, cycle70, cycle71, cycle72, cycle73, cycle74, cycle75, cycle76, cycle77, cycle78, cycle79, cycle80, cycle81, cycle82, cycle83, cycle84, cycle85, cycle86, cycle87, cycle88, cycle89, cycle90, cycle91, cycle92, cycle93, cycle94, cycle95, cycle96, cycle97, cycle98, cycle99, cycle100, cycle101]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem cycles_valid : ∀ o ∈ cycles, OrbitValid o :=
    (valid_cons cycle0_ok
    (valid_cons cycle1_ok
    (valid_cons cycle2_ok
    (valid_cons cycle3_ok
    (valid_cons cycle4_ok
    (valid_cons cycle5_ok
    (valid_cons cycle6_ok
    (valid_cons cycle7_ok
    (valid_cons cycle8_ok
    (valid_cons cycle9_ok
    (valid_cons cycle10_ok
    (valid_cons cycle11_ok
    (valid_cons cycle12_ok
    (valid_cons cycle13_ok
    (valid_cons cycle14_ok
    (valid_cons cycle15_ok
    (valid_cons cycle16_ok
    (valid_cons cycle17_ok
    (valid_cons cycle18_ok
    (valid_cons cycle19_ok
    (valid_cons cycle20_ok
    (valid_cons cycle21_ok
    (valid_cons cycle22_ok
    (valid_cons cycle23_ok
    (valid_cons cycle24_ok
    (valid_cons cycle25_ok
    (valid_cons cycle26_ok
    (valid_cons cycle27_ok
    (valid_cons cycle28_ok
    (valid_cons cycle29_ok
    (valid_cons cycle30_ok
    (valid_cons cycle31_ok
    (valid_cons cycle32_ok
    (valid_cons cycle33_ok
    (valid_cons cycle34_ok
    (valid_cons cycle35_ok
    (valid_cons cycle36_ok
    (valid_cons cycle37_ok
    (valid_cons cycle38_ok
    (valid_cons cycle39_ok
    (valid_cons cycle40_ok
    (valid_cons cycle41_ok
    (valid_cons cycle42_ok
    (valid_cons cycle43_ok
    (valid_cons cycle44_ok
    (valid_cons cycle45_ok
    (valid_cons cycle46_ok
    (valid_cons cycle47_ok
    (valid_cons cycle48_ok
    (valid_cons cycle49_ok
    (valid_cons cycle50_ok
    (valid_cons cycle51_ok
    (valid_cons cycle52_ok
    (valid_cons cycle53_ok
    (valid_cons cycle54_ok
    (valid_cons cycle55_ok
    (valid_cons cycle56_ok
    (valid_cons cycle57_ok
    (valid_cons cycle58_ok
    (valid_cons cycle59_ok
    (valid_cons cycle60_ok
    (valid_cons cycle61_ok
    (valid_cons cycle62_ok
    (valid_cons cycle63_ok
    (valid_cons cycle64_ok
    (valid_cons cycle65_ok
    (valid_cons cycle66_ok
    (valid_cons cycle67_ok
    (valid_cons cycle68_ok
    (valid_cons cycle69_ok
    (valid_cons cycle70_ok
    (valid_cons cycle71_ok
    (valid_cons cycle72_ok
    (valid_cons cycle73_ok
    (valid_cons cycle74_ok
    (valid_cons cycle75_ok
    (valid_cons cycle76_ok
    (valid_cons cycle77_ok
    (valid_cons cycle78_ok
    (valid_cons cycle79_ok
    (valid_cons cycle80_ok
    (valid_cons cycle81_ok
    (valid_cons cycle82_ok
    (valid_cons cycle83_ok
    (valid_cons cycle84_ok
    (valid_cons cycle85_ok
    (valid_cons cycle86_ok
    (valid_cons cycle87_ok
    (valid_cons cycle88_ok
    (valid_cons cycle89_ok
    (valid_cons cycle90_ok
    (valid_cons cycle91_ok
    (valid_cons cycle92_ok
    (valid_cons cycle93_ok
    (valid_cons cycle94_ok
    (valid_cons cycle95_ok
    (valid_cons cycle96_ok
    (valid_cons cycle97_ok
    (valid_cons cycle98_ok
    (valid_cons cycle99_ok
    (valid_cons cycle100_ok
    (valid_cons cycle101_ok
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def lifts : List ℕ := [9, 29, 31, 33, 35, 37, 38, 58, 71, 76, 98, 117, 119, 142, 164, 180, 197, 220, 222, 223, 226]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificates : checkRows23 cycles lifts [
  [(0,0,0), (0,0,1), (1,0,3), (2,0,1), (29,0,3), (69,0,1), (90,0,3), (39,0,3), (60,0,4), (48,0,2), (79,0,2), (11,0,1), (20,0,2), (38,0,16), (78,0,7), (59,0,35), (58,0,29), (57,0,17), (100,0,17), (88,0,5), (99,0,13), (89,0,5), (101,0,3), (0,0,0)],
  [(0,0,0), (0,1,1), (1,4,15), (3,0,1), (30,0,2), (70,0,3), (91,0,1), (40,0,2), (61,0,2), (49,0,2), (80,0,2), (12,0,2), (21,0,2), (38,18,41), (78,13,36), (59,15,40), (58,40,17), (57,32,12), (100,29,20), (88,4,39), (99,19,27), (89,18,25), (101,0,5), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,3), (2,0,1), (29,1,3), (69,2,4), (90,1,2), (39,4,5), (60,2,5), (48,0,3), (79,3,2), (11,4,5), (20,5,1), (38,20,9), (78,25,1), (59,3,33), (58,39,21), (57,39,34), (100,37,32), (88,6,11), (99,0,10), (89,26,5), (101,0,6), (0,0,0)],
  [(0,0,0), (0,8,1), (1,13,11), (4,0,1), (31,0,1), (71,0,2), (92,0,1), (41,0,3), (62,0,3), (50,0,1), (81,0,1), (13,0,3), (22,0,3), (38,21,30), (78,33,15), (59,29,21), (58,38,28), (57,4,8), (100,6,41), (88,8,21), (99,12,24), (89,4,14), (101,0,7), (0,0,0)],
  [(0,0,0), (0,7,1), (1,8,17), (5,0,1), (32,0,1), (72,0,1), (93,0,3), (42,0,1), (63,0,1), (51,0,1), (82,0,1), (14,0,1), (23,0,2), (38,22,2), (78,41,28), (59,12,13), (58,37,41), (57,11,33), (100,21,16), (88,10,31), (99,23,5), (89,11,20), (101,0,8), (0,0,0)],
  [(0,0,0), (0,6,1), (1,2,5), (6,0,1), (33,0,1), (73,0,1), (94,0,3), (43,0,3), (64,0,2), (52,0,2), (83,0,2), (15,0,3), (24,0,2), (38,26,14), (78,9,38), (59,41,6), (58,35,5), (57,20,7), (100,31,28), (88,13,1), (99,1,20), (89,19,28), (101,0,9), (0,0,0)],
  [(0,0,0), (0,2,1), (1,10,9), (7,0,1), (34,0,2), (74,0,3), (95,0,3), (44,0,3), (65,0,2), (53,0,2), (84,0,2), (16,0,2), (25,0,2), (38,28,23), (78,37,22), (59,11,23), (58,34,8), (57,3,1), (100,14,13), (88,14,7), (99,6,29), (89,7,17), (101,0,10), (0,0,0)],
  [(0,0,0), (0,3,1), (1,14,1), (8,0,1), (35,0,2), (75,0,3), (96,0,1), (45,0,1), (66,0,1), (54,0,1), (85,0,1), (17,0,1), (26,0,1), (38,3,5), (78,4,6), (59,30,31), (58,30,31), (57,37,38), (100,34,18), (88,18,41), (99,28,14), (89,23,9), (101,0,12), (0,0,0)],
  [(0,0,0), (0,2,1), (1,10,9), (7,0,1), (34,1,2), (74,2,1), (95,2,1), (44,1,2), (65,3,1), (53,0,1), (84,1,2), (16,0,1), (25,1,2), (38,11,17), (78,2,16), (59,37,2), (58,27,36), (57,21,23), (100,40,35), (88,23,29), (99,6,11), (89,29,17), (101,0,14), (0,0,0)],
  [(0,0,0), (0,4,1), (1,6,7), (9,0,1), (36,0,2), (76,0,8), (97,0,9), (46,0,7), (67,0,4), (55,0,1), (86,0,1), (18,0,3), (27,0,3), (38,19,8), (78,8,23), (59,17,4), (58,25,12), (57,18,10), (100,5,3), (88,24,19), (99,3,17), (89,3,22), (101,0,15), (0,0,0)],
  [(0,0,0), (0,4,1), (1,6,7), (9,0,1), (36,3,2), (76,5,4), (97,1,8), (46,5,9), (67,3,6), (55,0,4), (86,3,1), (18,5,1), (27,6,2), (38,37,6), (78,32,19), (59,18,1), (58,22,6), (57,14,27), (100,39,24), (88,30,22), (99,3,15), (89,27,22), (101,0,17), (0,0,0)],
  [(0,0,0), (0,1,1), (1,4,15), (3,0,1), (30,1,2), (70,1,2), (91,2,3), (40,3,1), (61,3,1), (49,0,1), (80,1,2), (12,1,3), (21,3,1), (38,10,25), (78,17,21), (59,25,32), (58,19,24), (57,24,36), (100,36,38), (88,38,2), (99,19,21), (89,24,25), (101,0,1), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,3), (2,0,1), (29,2,3), (69,5,3), (90,4,5), (39,2,1), (60,1,3), (48,0,1), (79,1,2), (11,3,2), (20,4,3), (38,13,40), (78,29,30), (59,9,20), (58,18,32), (57,31,13), (100,4,10), (88,40,17), (99,0,2), (89,2,5), (101,0,2), (0,0,0)],
  [(0,0,0), (0,4,1), (1,6,7), (9,0,1), (36,5,2), (76,7,9), (97,4,5), (46,3,2), (67,5,1), (55,0,3), (86,4,1), (18,0,6), (27,5,3), (38,36,1), (78,34,10), (59,26,39), (58,16,26), (57,9,19), (100,27,12), (88,3,25), (99,3,8), (89,16,22), (101,0,4), (0,0,0)],
  [(0,0,0), (0,4,1), (1,6,7), (9,0,1), (36,1,2), (76,3,6), (97,6,3), (46,6,4), (67,9,2), (55,0,5), (86,2,1), (18,5,4), (27,4,2), (38,12,38), (78,12,5), (59,28,36), (58,14,20), (57,6,35), (100,19,30), (88,15,27), (99,3,7), (89,10,22), (101,0,11), (0,0,0)],
  [(0,0,0), (0,6,1), (1,2,5), (6,0,1), (33,2,1), (73,2,3), (94,1,2), (43,2,1), (64,1,3), (52,0,1), (83,1,2), (15,1,2), (24,1,3), (38,32,33), (78,3,11), (59,34,14), (58,11,33), (57,25,28), (100,23,2), (88,20,36), (99,1,25), (89,13,28), (101,0,13), (0,0,0)],
  [(0,0,0), (0,4,1), (1,6,7), (9,0,1), (36,4,2), (76,1,2), (97,2,7), (46,8,1), (67,7,8), (55,0,2), (86,5,1), (18,5,2), (27,1,2), (38,4,34), (78,27,40), (59,7,10), (58,9,10), (57,26,15), (100,1,9), (88,26,9), (99,3,22), (89,1,22), (101,0,16), (0,0,0)],
  [(0,0,0), (0,8,1), (1,13,11), (4,0,1), (31,2,1), (71,3,1), (92,2,3), (41,1,2), (62,1,2), (50,0,2), (81,2,1), (13,2,1), (22,1,2), (38,24,35), (78,31,24), (59,24,27), (58,4,7), (57,5,22), (100,25,11), (88,33,16), (99,12,26), (89,15,14), (101,0,18), (0,0,0)],
  [(0,0,0), (0,7,1), (1,8,17), (5,0,1), (32,2,1), (72,3,2), (93,2,1), (42,2,3), (63,2,3), (51,0,2), (82,2,1), (14,2,3), (23,1,3), (38,27,7), (78,39,35), (59,8,16), (58,3,13), (57,16,2), (100,33,26), (88,34,28), (99,23,9), (89,21,20), (101,0,19), (0,0,0)],
  [(0,0,0), (0,3,1), (1,14,1), (8,0,1), (35,1,2), (75,1,2), (96,2,3), (45,3,2), (66,2,3), (54,0,2), (85,2,1), (17,0,2), (26,2,1), (38,29,15), (78,26,20), (59,22,38), (58,2,15), (57,40,30), (100,22,8), (88,35,32), (99,28,18), (89,12,9), (101,0,20), (0,0,0)],
  [(0,0,0), (0,5,1), (1,16,12), (10,0,1), (37,0,1), (77,0,1), (98,0,1), (47,0,1), (68,0,1), (56,0,1), (87,0,1), (19,0,1), (28,0,1), (38,31,39), (78,18,14), (59,19,5), (58,1,23), (57,29,41), (100,15,7), (88,37,12), (99,16,4), (89,8,6), (101,0,21), (0,0,0)]
] = true := by decide +kernel

end PascalColumnTwentyThree

open PascalColumnTwentyThree

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  checkRows23_sound cycles_valid certificates
