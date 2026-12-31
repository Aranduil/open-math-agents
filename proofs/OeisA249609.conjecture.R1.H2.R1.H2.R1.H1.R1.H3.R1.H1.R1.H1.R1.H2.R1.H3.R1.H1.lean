import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386262

/-!
# Even digit weight in column 22 for 161 residues of 3240 r + 2705

Write the falling factorial in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 22! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 3381 nonzero starting fractions
lie on 21 cycles. The kernel checks all 4944 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece is paired with its proof of validity. The general verifier is adapted from
the column 22 argument in PR 386609. The cycle tables and references
below are specific to this column 22 statement.
-/

namespace PascalColumnTwentyTwo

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

private def spec22 : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    spec22.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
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
        rw [f22]; simp only [Nat.succ_sub_one]; ring

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private theorem expandCol22 (w : ℕ) : word w spec22 = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow22 (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w spec22 ws with | some (_, 0) => true | _ => false

private theorem checkRow22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow22 orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow22 at h
  cases hcs : checkSteps orbs 2143861251406875 w spec22 ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w spec22 / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol22] at hpar; exact hpar
    | succ _ => cases h

private def checkRows22 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow22 orbs (3240 * r + 2705 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows22_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h



private def endPoint : Point → List Point → Point
  | s, [] => s
  | _, t :: ts => endPoint t ts

private theorem joinPath {d : ℕ} {s t : Point} {xs ys : List Point}
    (p : Path d s xs) (q : Path d t ys) (eq : endPoint s xs = t) :
    Path d s (xs ++ ys) := by
  induction p with
  | nil u =>
    change u = t at eq
    subst t
    exact q
  | cons h _ ih =>
    exact Path.cons h (ih eq)


private def cycle0 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle0 : {o : Orbit // OrbitValid o} :=
  ⟨cycle0, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle0_ok : OrbitValid cycle0 := checkedCycle0.property

private def cycle1 : Orbit := (3556553, 2905444, [
  (360,3228767,1), (720,3552090,1), (1080,318860,1), (1440,642183,1),
  (1800,965506,1), (2160,1288829,1), (2520,1612152,0), (2880,1935475,1),
  (3240,2258798,1), (3335,35670,1), (3600,2582121,1), (3960,2905444,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (10082827755, 8768401706, [
  (2615,9724019428,0), (7560,9685022411,0), (10175,8807398723,0), (15120,518815361,1),
  (17735,7890778018,0), (22680,1435436066,0), (25295,6974157313,1), (30240,2352056771,0),
  (32855,6057536608,0), (37800,3268677476,1), (40415,5140915903,0), (45360,4185298181,0),
  (47975,4224295198,1), (52920,5101918886,0), (55535,3307674493,0), (60480,6018539591,0),
  (63095,2391053788,0), (68040,6935160296,0), (70655,1474433083,1), (75600,7851781001,0),
  (78215,557812378,1), (83160,8768401706,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property


private def arc3_0 : List Point := [
  (45360,604409798609,1), (68040,466916692859,0), (90720,329423587109,1), (113400,191930481359,1),
  (116015,832153646587,1), (136080,54437375609,1), (158760,975641184134,1), (181440,838148078384,0),
  (204120,700654972634,1), (226800,563161866884,0), (249480,425668761134,1), (272160,288175655384,1),
  (274775,735908472562,0), (294840,150682549634,0), (317520,13189443884,0), (340200,934393252409,0),
  (362880,796900146659,0), (385560,659407040909,0), (408240,521913935159,0), (430920,384420829409,0),
  (433535,639663298537,1), (453600,246927723659,1), (476280,109434617909,1), (498960,1030638426434,1),
  (521640,893145320684,0), (544320,755652214934,1), (567000,618159109184,1), (589680,480666003434,1),
  (592295,543418124512,1), (612360,343172897684,0), (635040,205679791934,0), (657720,68186686184,0),
  (680400,989390494709,0), (703080,851897388959,0), (725760,714404283209,1), (748440,576911177459,1),
  (751055,447172950487,0), (771120,439418071709,1), (793800,301924965959,1), (816480,164431860209,0),
  (839160,26938754459,1), (861840,948142562984,0), (884520,810649457234,0), (907200,673156351484,0),
  (909815,350927776462,1), (929880,535663245734,1), (975240,260677034234,0), (1020600,1044387737009,0)
]

set_option maxRecDepth 4096 in
private def checkedArc3_0 : {xs : List Point // Path 1058696914275 (0,879396010109,0) xs} :=
  ⟨arc3_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_0_ok : Path 1058696914275 (0,879396010109,0) arc3_0 := checkedArc3_0.property

private def arc3_1 : List Point := [
  (1043280,906894631259,0), (1065960,769401525509,0), (1068575,254682602437,1), (1088640,631908419759,0),
  (1111320,494415314009,1), (1134000,356922208259,0), (1156680,219429102509,1), (1179360,81935996759,1),
  (1202040,1003139805284,0), (1224720,865646699534,1), (1227335,158437428412,0), (1247400,728153593784,0),
  (1270080,590660488034,0), (1292760,453167382284,0), (1315440,315674276534,1), (1338120,178181170784,0),
  (1360800,40688065034,0), (1383480,961891873559,1), (1386095,62192254387,1), (1406160,824398767809,1),
  (1428840,686905662059,0), (1451520,549412556309,0), (1474200,411919450559,0), (1519560,136933239059,1),
  (1542240,1058137047584,0), (1544855,1024643994637,1), (1564920,920643941834,0), (1587600,783150836084,0),
  (1610280,645657730334,0), (1632960,508164624584,1), (1655640,370671518834,1), (1678320,233178413084,1),
  (1701000,95685307334,1), (1703615,928398820612,1), (1723680,1016889115859,0), (1746360,879396010109,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_1 : {xs : List Point // Path 1058696914275 (1020600,1044387737009,0) xs} :=
  ⟨arc3_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_1_ok : Path 1058696914275 (1020600,1044387737009,0) arc3_1 := checkedArc3_1.property

private def cycle3 : Orbit := (1058696914275, 879396010109, (arc3_0 ++ arc3_1))

set_option maxRecDepth 4096 in
private lemma cycle3_ok : OrbitValid cycle3 :=
  ⟨by decide, by decide, (joinPath arc3_0_ok arc3_1_ok rfl), by decide +kernel⟩


private def arc4_0 : List Point := [
  (580955,431702312387,1), (680400,999711671734,1), (1927800,489867327109,0), (2338655,1076862270137,1),
  (2508755,478673939012,1), (3529355,123120500387,1), (3982955,324383033012,0), (4039655,484273205762,0),
  (4309200,888348477484,0), (4890155,726908098262,1), (5103000,661889244484,1), (5230355,608390285387,0),
  (7214855,815252084762,1), (7371000,322822535734,0), (7484400,1060370394859,0), (8462255,21400487762,0),
  (9072000,607451928859,1), (10262700,267763079359,1), (10432800,835155443359,0), (10843655,269634647012,1),
  (11113200,949007200609,0), (11183855,151116834137,1), (11524055,32599021262,0), (11736900,155155603609,1),
  (12133800,41925987109,0), (13324500,780095986984,1), (13338455,837649151762,0), (14018855,600613526012,1),
  (15195600,554258894734,1), (15719855,8024461637,0), (16286855,529067339762,1), (17647655,54996088262,0),
  (17747100,442273559734,1), (18427500,556125316984,0), (18441455,137740808012,1), (18540900,215814326734,1),
  (18767700,613051195609,1), (18838355,179113167887,1), (19291955,380375700512,0), (19518755,1019936391512,0),
  (21829500,47525253859,0), (22680000,728769375109,0), (23601155,675581486387,1), (25245455,1000961098637,1),
  (25472255,562662940262,0), (26252100,787561675984,0), (27272700,958339311859,1), (27953100,1072191069109,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_0 : {xs : List Point // Path 1077858849375 (0,885859914484,0) xs} :=
  ⟨arc4_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_0_ok : Path 1077858849375 (0,885859914484,0) arc4_0 := checkedArc4_0.property

private def arc4_1 : List Point := [
  (28123200,561724583734,1), (28477355,413971301012,0), (28633500,108183976984,1), (28704155,1053531992012,0),
  (28746900,845731836109,0), (29824200,846353976859,1), (29994300,335887491484,1), (30447900,52502379859,0),
  (30504600,960205734109,1), (31185000,1074057491359,1), (31695300,620516884609,0), (31936055,466542194387,1),
  (32205600,166976277859,0), (33580355,791921806637,0), (34076700,1018998034984,1), (36301955,921638153012,1),
  (36358655,3669476387,1), (37152455,86414196137,1), (37251900,113161102984,1), (37549355,127786556012,0),
  (38229755,968609779637,0), (38683355,92013462887,1), (38740055,251903635637,1), (39690000,341486758234,1),
  (40200300,965805000859,1), (40824000,171953403859,1), (41234855,819918140387,1), (41461655,381619982012,0),
  (41504400,285805161109,1), (42312155,624254874512,0), (43105955,706999594262,1), (44183255,511336328387,1),
  (44452800,60590209609,0), (46564655,759570487637,0), (47457900,743078612359,0), (47514600,572923117234,1),
  (47628000,232612126984,0), (48195000,686774874484,1), (48265655,166981423262,1), (49909955,492361035512,0),
  (51440855,497960302262,0), (51710400,915722670484,0), (51880500,405256185109,0), (52291355,740595194762,1),
  (52560900,519107942359,1), (53141855,983230087262,0), (53468100,1030196568484,1), (53581500,689885578234,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_1 : {xs : List Point // Path 1077858849375 (27953100,1072191069109,0) xs} :=
  ⟨arc4_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_1_ok : Path 1077858849375 (27953100,1072191069109,0) arc4_1 := checkedArc4_1.property

private def arc4_2 : List Point := [
  (54219155,787566821387,0), (55012955,870311541137,1), (55409855,911683901012,0), (55509300,293892990859,0),
  (56600555,1035800980637,1), (57564455,520357369262,0), (58401000,238833534484,0), (60385500,750544301359,1),
  (61973100,297625835359,0), (62554055,578527529387,0), (63064355,939680234762,0), (63844200,71788743109,0),
  (64198355,903907141637,0), (64255055,1063797314387,0), (64595255,945279501512,1), (65318400,1037040116734,1),
  (65715300,923810500234,0), (66126155,950878768262,0), (66906000,584121650734,1), (67076100,73655165359,0),
  (67416300,130581043984,1), (67770455,198399531137,1), (69457500,472136315734,0), (69471455,683669316137,0),
  (69570900,131825325484,0), (70151855,446633690387,0), (71002355,689268582887,0), (71328600,246299223484,0),
  (71442000,983847082609,1), (73143000,190617626359,1), (74220300,191239767109,1), (74461055,741839476262,0),
  (74730600,815558009734,0), (74971355,25133332262,1), (75411000,929409766984,1), (76162055,149250411887,0),
  (78656855,717264916637,1), (79833600,591587339734,1), (79947000,251276349484,0), (80074355,403083837887,0),
  (80527955,604346370512,0), (80854200,762364975609,1), (80924855,645718730387,0), (81534600,876216732859,1),
  (81775355,888353622887,1), (82115555,769835810012,0), (82966055,1012470702512,0), (83235600,82987276609,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_2 : {xs : List Point // Path 1077858849375 (53581500,689885578234,1) xs} :=
  ⟨arc4_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_2_ok : Path 1077858849375 (53581500,689885578234,1) arc4_2 := checkedArc4_2.property

private def arc4_3 : List Point := [
  (83306255,893952889637,1), (83349000,820535135734,1), (84029400,934386892984,1), (87488100,255631334734,0),
  (87728855,431080171637,0), (89032955,874977596762,1), (89359200,29794242484,0), (89770055,797832143762,1),
  (90960755,921949223387,1), (91854000,87964402609,0), (92591100,31660664734,0), (92831855,809030677262,0),
  (93285455,1010293209887,0), (93342155,92324533262,0), (93611700,202438300609,0), (94405500,1053837916984,1),
  (94986455,417704145512,0), (96106500,260608460734,1), (96163200,90452965609,0), (96517355,423303412262,1),
  (96673500,714771208234,0), (96786900,374460217984,1), (96914255,464675772137,1), (96957000,941852581984,1),
  (98714700,1056326479984,1), (98785355,351757226012,1), (99635855,594392118512,0), (99735300,149245266484,0),
  (100146155,955544823887,1), (100486355,837027011012,1), (101039400,547104276109,1), (101096100,376948780984,0),
  (101166755,599991385262,0), (102797100,661578174109,1), (103321355,208664853512,1), (104171855,451299746012,0),
  (105249155,255636480137,0), (105462000,209281848859,0), (107049600,834222232234,0), (107843400,607762999234,1),
  (109671755,870622611512,1), (109714500,381925906984,0), (110621700,893014533109,0), (111982500,42859198234,1),
  (112393355,1000338957887,0), (112846955,123742641137,0), (113796900,1065036450484,0), (113967000,554569965109,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_3 : {xs : List Point // Path 1077858849375 (83235600,82987276609,0) xs} :=
  ⟨arc4_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_3_ok : Path 1077858849375 (83235600,82987276609,0) arc4_3 := checkedArc4_3.property

private def arc4_4 : List Point := [
  (115625255,413349160262,1), (116235000,215503256359,1), (116475755,655984052762,0), (118006655,661583319512,0),
  (118687055,424547693762,1), (118899900,841065780484,0), (119537555,667182586262,0), (119807100,274295557234,0),
  (120997800,1012465557109,0), (121181855,992562198512,1), (121238555,74593521887,1), (122032355,157338241637,1),
  (122882855,399973134137,0), (123039000,276161979484,0), (126454955,772324373012,0), (126554400,505109775484,0),
  (126681755,334026214637,0), (127192055,695178920012,1), (127532255,576661107137,0), (127801800,1073124280234,1),
  (128042555,937813812512,0), (128382755,819295999637,1), (128992500,733435430734,1), (129502800,279894823984,0),
  (130253855,706377453512,0), (130693500,1018064823859,0), (130707455,907639986137,0), (131614655,232306202012,0),
  (132408455,315050921762,1), (133485755,119387655887,0), (133755300,452538882109,0), (134336255,362022548387,0),
  (134435700,566390639359,1), (135116100,680242396609,0), (135640355,805919973512,1), (136817100,964871789734,0),
  (136930500,624560799484,0), (137568155,852891600137,1), (138858300,228568212109,1), (139099055,858490866887,0),
  (140743355,106011629762,0), (141140255,147383989637,0), (141239700,627049362484,1), (141863400,911056614859,1),
  (141990755,390018882137,1), (142444355,591281414762,0), (142940700,911678755609,1), (143564400,117827158609,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_4 : {xs : List Point // Path 1077858849375 (113967000,554569965109,0) xs} :=
  ⟨arc4_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_4_ok : Path 1077858849375 (113967000,554569965109,0) arc4_4 := checkedArc4_4.property

private def arc4_5 : List Point := [
  (144414900,799071279859,1), (144811800,685841663359,1), (145052555,401217415637,1), (145392755,282699602762,0),
  (145435500,969848915734,1), (146512800,970471056484,0), (147363300,573856328359,0), (147987000,857863580734,0),
  (148397855,134007963512,1), (148624655,773568654512,1), (148667400,971715337984,1), (149688000,64634124484,1),
  (149744700,972337478734,1), (150255000,518796871984,1), (150368400,178485881734,1), (151119455,263724309887,0),
  (151856555,186578856887,1), (152196755,68061044012,0), (153897755,553330829012,0), (154677600,180974444734,0),
  (156321900,635759332984,1), (156378600,465603837859,0), (156959555,564529362512,1), (157072955,884309708012,0),
  (157172400,239144604859,0), (158760000,864084988234,1), (158873400,523773997984,0), (159000755,931281334637,1),
  (160304855,297319910387,1), (160744500,297936905734,1), (161311500,752099653234,0), (162445500,582566298859,0),
  (163083155,586926429512,0), (163296000,185951570734,1), (164727455,912306041762,1), (166258355,917905308512,1),
  (167335655,722242042637,0), (167959355,325316244137,0), (168186155,964876935137,1), (169249500,643225021984,0),
  (169717055,970476201887,0), (170227355,253770057887,1), (171361355,217996964762,0), (171418055,377887137512,0),
  (171517500,304158313234,1), (171758255,259369324637,0), (172608755,502004217137,0), (172708200,1042328313109,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_5 : {xs : List Point // Path 1077858849375 (143564400,117827158609,0) xs} :=
  ⟨arc4_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_5_ok : Path 1077858849375 (143564400,117827158609,0) arc4_5 := checkedArc4_5.property

private def arc4_6 : List Point := [
  (172878300,531861827734,1), (173289155,264968591387,1), (176634455,1075617988637,1), (176960700,137113521859,1),
  (177031355,39131499137,1), (180135900,309135439234,1), (181283855,174447112262,1), (181893600,423609337234,0),
  (182587955,618344537387,0), (183084300,83920487734,1), (183325055,541199084387,0), (183708000,367927740109,1),
  (184118855,623943804137,1), (184288955,25755473012,0), (184388400,481779497359,1), (185465700,482401638109,0),
  (187237355,795032510387,0), (187336800,256564545859,0), (188017200,370416303109,1), (188938355,202443446012,0),
  (189718200,655045696234,0), (190129055,326560525637,0), (190242455,646340871137,1), (190512000,428586463234,0),
  (192269700,543060361234,0), (192950100,656912118484,1), (194140800,317223268984,0), (194494955,781656484262,0),
  (194551655,941546657012,1), (194764500,601230521359,0), (194821200,431075026234,0), (195444900,715082278609,0),
  (196195955,189067419887,0), (196465500,885859914484,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_6 : {xs : List Point // Path 1077858849375 (172708200,1042328313109,0) xs} :=
  ⟨arc4_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_6_ok : Path 1077858849375 (172708200,1042328313109,0) arc4_6 := checkedArc4_6.property

private def cycle4 : Orbit := (1077858849375, 885859914484, (arc4_0 ++ (arc4_1 ++ (arc4_2 ++ (arc4_3 ++ (arc4_4 ++ (arc4_5 ++ arc4_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle4_ok : OrbitValid cycle4 :=
  ⟨by decide, by decide, (joinPath arc4_0_ok (joinPath arc4_1_ok (joinPath arc4_2_ok (joinPath arc4_3_ok (joinPath arc4_4_ok (joinPath arc4_5_ok arc4_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc5_0 : List Point := [
  (1828355,102882224044,1), (1871100,309527316983,1), (2111855,175983762169,0), (2622155,954281840419,1),
  (2948400,688722104108,1), (2962355,395288376544,1), (3359255,282058760044,0), (4663355,833897605294,1),
  (5173655,534336834169,0), (5513855,1053202219669,0), (5670000,171723140858,1), (6080855,121546446544,1),
  (6250955,380979139294,0), (8675100,94888758233,1), (8901900,231448652858,1), (9482855,998764904044,1),
  (9752400,474083545358,1), (10206000,747203334608,1), (11056500,989838227108,0), (11183855,359515283419,0),
  (11283300,48539272358,1), (11353955,618947976169,1), (11524055,878380668919,1), (11907000,154614270233,1),
  (11963700,458218956233,0), (12814200,700853848733,1), (13054955,1057557204919,0), (13225055,239131048294,0),
  (13778100,472839263858,1), (14515200,108264784358,1), (16329600,122885091983,0), (16456955,856916813044,1),
  (17477555,257795270794,1), (19121855,250640652169,0), (19958400,152125707233,0), (20468700,728850182483,0),
  (20808900,394760599733,1), (21319200,971485074983,0), (21659400,637395492233,0), (22963500,75291324608,1),
  (23530500,955620485858,1), (24891300,697121004233,0), (25585655,408353332294,0), (26436155,627657946669,0),
  (26535600,878786103233,0), (26762400,1015345997858,1), (27612900,180122040983,1), (28236600,286197038858,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_0 : {xs : List Point // Path 1077858849375 (0,1069161172733,0) xs} :=
  ⟨arc5_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_0_ok : Path 1077858849375 (0,1069161172733,0) arc5_0 := checkedArc5_0.property

private def arc5_1 : List Point := [
  (28534055,953037558919,0), (28917000,695876722733,1), (28987655,207712940419,0), (29384555,94483323919,0),
  (29724755,613348709419,1), (29767500,938511615233,1), (30575255,832653323794,1), (30844800,239847552983,0),
  (31539155,865626783544,1), (32375700,892162129358,0), (33240155,226377162919,0), (34416900,1043342331608,1),
  (35267400,208118374733,1), (35791655,884291006044,0), (37379255,431372540044,1), (37422000,966507948983,1),
  (37492655,245041385419,0), (37549355,690805232794,0), (38329200,434888678108,0), (38669400,100799095358,0),
  (39293100,206874093233,0), (40781255,230732148169,1), (41234855,563266379044,1), (41745155,263705607919,1),
  (41801855,709469455294,0), (41901300,160524607358,0), (44296655,921619451044,0), (45033755,249396370669,1),
  (45133200,220250119358,1), (45473400,964019385983,0), (46224455,987566370544,1), (47074955,129012135544,1),
  (47174400,371430321608,1), (47798100,477505319483,1), (47925455,348316749919,1), (48775955,567621364294,1),
  (50236200,598200624983,1), (51157355,966102514669,0), (51497555,407109050794,1), (52050600,612820932608,0),
  (52177955,366980972419,1), (52277400,749380827233,0), (52858355,326852894044,1), (53141855,399954432169,0),
  (53198555,845718279544,0), (53751600,20231868233,1), (54899555,206468658919,1), (55282500,672546444608,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_1 : {xs : List Point // Path 1077858849375 (28236600,286197038858,0) xs} :=
  ⟨arc5_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_1_ok : Path 1077858849375 (28236600,286197038858,0) arc5_1 := checkedArc5_1.property

private def arc5_2 : List Point := [
  (55693355,1057868275294,1), (55750055,425773273294,1), (56359800,1051741231733,1), (56543855,199314040294,0),
  (59095355,857227883419,0), (59832455,185004803044,1), (60612300,109197995483,1), (61462800,351832887983,0),
  (62086500,457907885858,1), (62937000,700542778358,0), (62993700,1004147464358,1), (63504000,503013090233,1),
  (64694700,411558399983,1), (65034900,77468817233,0), (65105555,682406332669,0), (65885400,320103709733,0),
  (66296255,342717483169,1), (66565800,729783393608,1), (66806555,43156712044,1), (67260155,375690942919,0),
  (68847755,1000631326294,0), (70308000,288374531483,1), (70662155,175050551044,0), (71612100,804129213233,1),
  (73213655,832964394169,1), (73950755,160741313794,1), (74064155,1052269008544,1), (74560500,423690144608,1),
  (76502255,818655156919,0), (76601700,574870346858,0), (76615655,632324002294,1), (77466155,851628616669,0),
  (79947000,163946381483,0), (80017655,431683610419,1), (80514000,1044275542733,0), (80754755,837319379419,0),
  (80797500,406581273983,0), (80924855,18893222794,0), (81648000,649216166483,0), (81945455,497630529919,0),
  (82215000,451686478358,0), (83306255,417374373169,1), (83405700,360231788108,1), (83476355,676807065919,0),
  (84156755,636678987544,0), (84326855,896111680294,1), (84496955,77685523669,1), (84610355,969213218419,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_2 : {xs : List Point // Path 1077858849375 (55282500,672546444608,0) xs} :=
  ⟨arc5_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_2_ok : Path 1077858849375 (55282500,672546444608,0) arc5_2 := checkedArc5_2.property

private def arc5_3 : List Point := [
  (85177355,37557445294,1), (85220100,374852095733,1), (87828300,328502609858,0), (88579355,914775902794,1),
  (88862855,987877440919,0), (89472600,510167708858,1), (89770055,575087053294,1), (90563855,348627820294,0),
  (91130855,494830896544,0), (91173600,995437493858,0), (91414355,567932434669,0), (92080800,463818222983,0),
  (92250900,296773431608,1), (92264855,787237049044,1), (93271500,372363532733,1), (93781800,949088007983,1),
  (94405500,1055163005858,1), (94632300,113864051108,1), (94972500,857633317733,1), (95666855,586596657169,1),
  (98204400,917358829733,0), (99508500,355254662108,0), (99805955,791592034294,0), (99976055,1051024727044,0),
  (100585800,734449449233,0), (100656455,1010896648669,1), (100826555,192470492044,1), (100926000,400359866483,0),
  (101209500,840524447108,0), (101266200,66270283733,1), (101677055,411775106419,0), (102527555,631079720794,1),
  (104682155,324364331044,0), (105079055,211134714544,0), (106029000,778310372108,0), (106269755,949304714419,1),
  (106383155,762973559794,0), (106780055,649743943294,1), (107163000,383250995858,0), (107389800,519810890483,0),
  (108580500,428356200233,0), (108934655,343028553544,0), (109260900,838035884108,1), (109671755,748664322544,0),
  (109785155,562333167919,0), (109884600,944110881983,0), (110522255,967968936919,0), (113187155,361692776044,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_3 : {xs : List Point // Path 1077858849375 (84610355,969213218419,1) xs} :=
  ⟨arc5_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_3_ok : Path 1077858849375 (84610355,969213218419,1) arc5_3 := checkedArc5_3.property

private def arc5_4 : List Point := [
  (113343300,62537439233,1), (115214400,380762432858,0), (115738655,1019606619169,0), (115838100,486837430733,0),
  (118446300,440487944858,0), (119070000,546562942733,1), (119197355,186871225294,1), (120331355,479277377794,0),
  (120841655,179716606669,1), (120898355,625480454044,1), (121678200,500213456858,0), (122599355,1064089682794,0),
  (122769455,245663526169,0), (123492600,514833764483,0), (124583855,497941600294,1), (125023500,89289491483,1),
  (126100800,468484278608,0), (126724500,574559276483,1), (127291500,377029588358,1), (127971900,786709272233,1),
  (127985855,297301208419,1), (128482200,285574898108,0), (129686855,735910437169,1), (130126500,467239997108,1),
  (130537355,955215051544,0), (131104355,23559278419,0), (131203800,846434784233,1), (131274455,282991971169,1),
  (131387855,96660816544,1), (132054300,11210827358,1), (132124955,502296585544,1), (133925400,329435820983,0),
  (134676455,82351579294,0), (134846555,341784272044,0), (135399600,678145711358,0), (135640355,115325039044,1),
  (135697055,561088886419,0), (136306800,146526440483,1), (136377455,520960808044,1), (137398055,999698115169,0),
  (138007800,631796225483,0), (138191855,773238882169,0), (141353100,220872260108,0), (142501055,159808102669,0),
  (142884000,873186836483,0), (143054100,706142045108,0), (143961300,174522774233,1), (144202055,598417331419,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_4 : {xs : List Point // Path 1077858849375 (113187155,361692776044,0) xs} :=
  ⟨arc5_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_4_ok : Path 1077858849375 (113187155,361692776044,0) arc5_4 := checkedArc5_4.property

private def arc5_5 : List Point := [
  (145152000,83068083983,1), (146243255,478033096294,1), (146342700,1069472243108,0), (147944255,916642325044,0),
  (148057655,730311170419,1), (149007600,248868593858,1), (151346255,716001933169,0), (152196755,935306547544,1),
  (152296200,612198791858,0), (152806500,111064417733,0), (153260100,384184206983,0), (153997200,19609727483,1),
  (154337400,763378994108,1), (154961100,869453991983,0), (155598755,734666155669,1), (155768855,994098848419,0),
  (155811600,34230035108,0), (155868300,337834721108,0), (156619355,135544613419,1), (158263655,128389994794,1),
  (158320355,574153842169,0), (159114155,347694609169,1), (159213600,1004769605108,1), (160304855,8005759669,0),
  (162445500,1064495117108,1), (162856355,665919602794,0), (163706855,885224217169,0), (164203200,775510738733,1),
  (164713500,274376364608,1), (165904200,182921674358,0), (166995455,870914979919,1), (167108855,684583825294,1),
  (167845955,12360744919,0), (168569100,440176874483,1), (169249500,849856558358,0), (169816500,652326870233,0),
  (170227355,410841895294,0), (170667000,894961762733,1), (170950500,257267493983,1), (171247955,889579202419,0),
  (171517500,59737805858,0), (171857700,803507072483,0), (172268555,290457660169,0), (172708200,1046141964983,1),
  (172948955,250329581794,0), (173048400,712052382233,1), (173119055,509762274544,0), (173672100,818127380108,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_5 : {xs : List Point // Path 1077858849375 (144202055,598417331419,0) xs} :=
  ⟨arc5_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_5_ok : Path 1077858849375 (144202055,598417331419,0) arc5_5 := checkedArc5_5.property

private def arc5_6 : List Point := [
  (173912855,283303041544,0), (174522600,1060762272608,0), (176521055,309121882669,0), (177201455,268993804294,0),
  (177471000,680323203983,1), (179512200,831503406233,1), (180476100,603488821358,1), (180702900,740048715983,1),
  (180773555,327786105169,1), (182574000,1058273709608,0), (183084300,557139335483,1), (183708000,663214333358,1),
  (183778655,240375329794,1), (185366255,865315713169,1), (186656400,282775264733,0), (187067255,226066092544,0),
  (187180655,39734937919,0), (187917755,445370706919,0), (188527500,601000258358,1), (188811000,1041164838983,0),
  (189378000,843635150858,1), (189888300,342500776733,1), (190228500,8411193983,0), (190908900,418090877858,0),
  (191319755,244730315044,0), (191532600,524165875733,1), (192283655,277703774794,0), (192383100,766800768233,1),
  (193190855,942772236544,0), (193871255,902644158169,0), (193914000,341256495233,1), (194041355,84218001544,0),
  (194991300,720451282358,1), (196465500,1069161172733,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_6 : {xs : List Point // Path 1077858849375 (173672100,818127380108,0) xs} :=
  ⟨arc5_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_6_ok : Path 1077858849375 (173672100,818127380108,0) arc5_6 := checkedArc5_6.property

private def cycle5 : Orbit := (1077858849375, 1069161172733, (arc5_0 ++ (arc5_1 ++ (arc5_2 ++ (arc5_3 ++ (arc5_4 ++ (arc5_5 ++ arc5_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle5_ok : OrbitValid cycle5 :=
  ⟨by decide, by decide, (joinPath arc5_0_ok (joinPath arc5_1_ok (joinPath arc5_2_ok (joinPath arc5_3_ok (joinPath arc5_4_ok (joinPath arc5_5_ok arc5_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc6_0 : List Point := [
  (410855,540981957632,0), (1941755,966526230632,1), (2452055,389801755382,1), (2551500,49796114824,1),
  (2962355,890936129507,0), (4493255,238621553132,1), (5103000,161781449824,0), (5513855,163031452007,1),
  (7044755,588575725007,0), (7654500,273766784824,1), (8065355,512985623882,1), (8575655,1014119998007,0),
  (9596255,938529896882,0), (10106555,361805421632,1), (10206000,385752119824,1), (10616855,862939795757,0),
  (11127155,286215320507,1), (11637455,787349694632,1), (12147755,210625219382,1), (12757500,497737454824,0),
  (15309000,609722789824,1), (15719855,484989290132,0), (17860500,721708124824,0), (20312555,683763259757,1),
  (20412000,833693459824,1), (20822855,107038784507,1), (21843455,31448683382,0), (22963500,945678794824,1),
  (23374355,456992956382,1), (25415555,305812754132,1), (25515000,1057664129824,0), (27967055,655766926007,1),
  (28477355,79042450757,0), (30618000,203775950449,1), (31539155,930130996757,0), (33169500,315761285449,1),
  (33580355,778950794507,0), (34600955,703360693382,0), (35621555,627770592257,1), (35721000,427746620449,1),
  (36131855,51046117007,0), (38173055,977724764132,0), (38272500,539731955449,1), (38683355,401000288882,1),
  (40214255,826544561882,0), (40824000,651717290449,0), (41234855,750954460757,0), (43375500,763702625449,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_0 : {xs : List Point // Path 1077858849375 (0,1015669629199,0) xs} :=
  ⟨arc6_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_0_ok : Path 1077858849375 (0,1015669629199,0) arc6_0 := checkedArc6_0.property

private def arc6_1 : List Point := [
  (44806955,1025318531507,0), (45827555,949728430382,0), (45927000,875687960449,0), (48478500,987673295449,1),
  (48889355,722958127007,1), (49399655,146233651757,0), (51030000,21799781074,0), (51440855,1072912298882,0),
  (53482055,921732096632,1), (53581500,133785116074,0), (53992355,345007621382,1), (55523255,770551894382,0),
  (56033555,193827419132,0), (56133000,245770451074,0), (58684500,357755786074,0), (61136555,893735762882,0),
  (61236000,469741121074,1), (62157155,818145661757,1), (63787500,581726456074,0), (66339000,693711791074,1),
  (66749855,1016919631382,0), (68890500,805697126074,1), (69301355,289014953882,0), (69811655,790149328007,0),
  (70321955,213424852757,0), (72873455,563379024632,0), (73383755,1064513398757,1), (73894055,487788923507,0),
  (73993500,1029667796074,0), (76545000,63794281699,1), (77976455,185428519007,0), (78997055,109838417882,0),
  (79096500,175779616699,0), (81548555,459792589757,1), (81648000,287764951699,1), (83589755,308612387507,0),
  (84610355,233022286382,1), (86651555,81842084132,1), (86751000,511735621699,1), (87161855,582976458257,1),
  (89302500,623720956699,0), (89713355,932930630132,1), (90223655,356206154882,1), (90733955,857340529007,0),
  (91244255,280616053757,1), (91754555,781750427882,1), (91854000,735706291699,1), (94405500,847691626699,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_1 : {xs : List Point // Path 1077858849375 (43375500,763702625449,0) xs} :=
  ⟨arc6_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_1_ok : Path 1077858849375 (43375500,763702625449,0) arc6_1 := checkedArc6_1.property

private def arc6_2 : List Point := [
  (94816355,554980124507,0), (95836955,479390023382,1), (96857555,403799922257,1), (96957000,959676961699,1),
  (98898755,252619720007,0), (99409055,753754094132,0), (99508500,1071662296699,1), (100429655,678163993007,1),
  (102060000,105788782324,0), (102470855,526983790757,1), (102981155,1028118164882,0), (105532655,300213487382,1),
  (107063555,725757760382,0), (107163000,329759452324,1), (107573855,149033285132,1), (108084155,650167659257,1),
  (109615055,1075711932257,0), (109714500,441744787324,0), (111656255,924531730007,1), (112266000,553730122324,1),
  (112676855,848941628882,0), (113187155,272217153632,1), (113697455,773351527757,0), (114817500,665715457324,0),
  (115738655,622171325507,0), (116248955,45446850257,1), (117369000,777700792324,1), (117779855,470991123257,1),
  (119821055,319810921007,0), (119920500,889686127324,0), (120331355,820945295132,1), (120841655,244220819882,0),
  (122372555,669765092882,1), (122472000,1001671462324,1), (123393155,594174991757,1), (123903455,17450516507,0),
  (125023500,35797947949,0), (127475555,291814587257,1), (127575000,147783282949,1), (130126500,259768617949,0),
  (130537355,65044283882,0), (131557955,1067313032132,1), (132068255,490588556882,1), (132678000,371753952949,0),
  (134619755,840542728757,1), (135229500,483739287949,1), (135640355,764952627632,1), (137781000,595724622949,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_2 : {xs : List Point // Path 1077858849375 (94405500,847691626699,0) xs} :=
  ⟨arc6_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_2_ok : Path 1077858849375 (94405500,847691626699,0) arc6_2 := checkedArc6_2.property

private def arc6_3 : List Point := [
  (138702155,538182324257,0), (140332500,707709957949,1), (140743355,387002122007,1), (141763955,311412020882,1),
  (142784555,235821919757,1), (142884000,819695292949,1), (143805155,160231818632,0), (144315455,661366192757,1),
  (145435500,931680627949,1), (147377255,434595889382,1), (147987000,1043665962949,0), (148397855,359005788257,1),
  (148908155,860140162382,1), (149418455,283415687132,1), (149928755,784550061257,0), (150538500,77792448574,0),
  (150949355,708959960132,0), (152990555,557779757882,0), (153090000,189777783574,0), (153500855,1058914132007,1),
  (154521455,983324030882,1), (155641500,301763118574,1), (158093555,179829252257,0), (158193000,413748453574,0),
  (160645055,529783424132,0), (160744500,525733788574,1), (161155355,1030917798257,1), (162175955,955327697132,0),
  (163296000,637719123574,0), (165237755,728557393757,0), (165847500,749704458574,0), (166258355,652967292632,1),
  (167278955,577377191507,1), (168399000,861689793574,0), (170340755,350606888132,1), (170950500,973675128574,1),
  (171871655,776151161132,1), (172381955,199426685882,0), (173502000,7801614199,1), (174423155,48246483632,1),
  (176053500,119786949199,0), (176464355,974925130757,1), (177484955,899335029632,1), (178505555,823744928507,1),
  (178605000,231772284199,1), (179015855,247020453257,0), (179526155,748154827382,0), (180546755,672564726257,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_3 : {xs : List Point // Path 1077858849375 (137781000,595724622949,1) xs} :=
  ⟨arc6_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_3_ok : Path 1077858849375 (137781000,595724622949,1) arc6_3 := checkedArc6_3.property

private def arc6_4 : List Point := [
  (181156500,343757619199,1), (183098255,1022518898132,1), (183708000,455742954199,0), (184118855,946928797007,1),
  (185649755,294614220632,1), (186259500,567728289199,1), (186670355,219024119507,0), (187180655,720158493632,1),
  (188201255,644568392507,0), (188811000,679713624199,1), (189732155,1070112665507,0), (191362500,791698959199,0),
  (192283655,342207988007,0), (193914000,903684294199,0), (194324855,191027785757,0), (195345455,115437684632,0),
  (196366055,39847583507,1), (196465500,1015669629199,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_4 : {xs : List Point // Path 1077858849375 (180546755,672564726257,1) xs} :=
  ⟨arc6_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_4_ok : Path 1077858849375 (180546755,672564726257,1) arc6_4 := checkedArc6_4.property

private def cycle6 : Orbit := (1077858849375, 1015669629199, (arc6_0 ++ (arc6_1 ++ (arc6_2 ++ (arc6_3 ++ arc6_4)))))

set_option maxRecDepth 4096 in
private lemma cycle6_ok : OrbitValid cycle6 :=
  ⟨by decide, by decide, (joinPath arc6_0_ok (joinPath arc6_1_ok (joinPath arc6_2_ok (joinPath arc6_3_ok arc6_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc7_0 : List Point := [
  (6704555,1578326594027,0), (10886400,1773414608464,1), (12417300,496781789464,0), (14458500,3106040094964,0),
  (15309000,3115372206214,0), (17350200,2491053963589,0), (20992955,128116505777,0), (23374355,964273673777,0),
  (24565055,1382352257777,1), (28137155,2636588009777,0), (34870500,96434216839,1), (35281355,1911482965652,1),
  (35380800,748748793214,0), (41234855,768299337527,0), (45927000,217751663089,0), (46097100,1513048704589,1),
  (55523255,2551665797402,1), (56303100,1625034039589,1), (56713955,2969744381402,0), (59095355,572325001277,1),
  (60286055,990403585277,1), (63858155,2244639337277,0), (65998800,1084704798214,0), (68890500,469718666839,1),
  (71002355,1519534293152,1), (72122400,2445326618464,0), (73383755,2355691461152,0), (73483200,3106973306089,1),
  (73653300,1168693799464,0), (75694500,544375556839,0), (76955855,376350665027,1), (81137700,3190962307339,1),
  (86240700,13378426714,0), (89982900,2641300954714,0), (91343700,69371094214,1), (92434955,2577795708902,0),
  (94575600,2044979045839,1), (94816355,180376328777,1), (96007055,598454912777,1), (99168300,1448657136964,1),
  (99678600,2100971713339,0), (101209500,824338894339,0), (106723355,1127585620652,1), (107163000,889663673089,1),
  (109104755,1963742788652,1), (109204200,265345430464,0), (110295455,2381821372652,0), (110394900,2865271624714,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_0 : {xs : List Point // Path 3233576548125 (0,2947394203714,0) xs} :=
  ⟨arc7_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_0_ok : Path 3233576548125 (0,2947394203714,0) arc7_0 := checkedArc7_0.property

private def arc7_1 : List Point := [
  (111755700,293341764214,1), (112266000,945656340589,0), (113867555,402480576527,1), (115497900,2921264292214,0),
  (116858700,349334431714,0), (121621500,1048309564339,0), (121961700,405327099214,1), (126965255,1767768452402,0),
  (128155955,2185847036402,1), (130296600,2436927718339,1), (131728055,206506240277,1), (131827500,1160294899339,0),
  (132678000,1169627010589,0), (134719200,545308767964,1), (137781000,1225619678089,0), (137951100,2520916719589,0),
  (142444355,735636948152,0), (142884000,1281612345589,1), (146016455,1989872700152,0), (149588555,10531904027,0),
  (152239500,1384265569339,1), (152749800,2036580145714,1), (153160655,1264767656027,1), (155301300,2064576479464,1),
  (157342500,1440258236839,1), (160304855,539662611902,1), (162686255,1375819779902,1), (163876955,1793898363902,0),
  (166258355,2630055531902,1), (167449055,3048134115902,1), (171021155,1068793319777,0), (173161800,2260550815714,0),
  (175203000,1636232573089,0), (176053500,1645564684339,1), (176223600,2940861725839,0), (180546755,1179845443652,0),
  (181737455,1597924027652,0), (184118855,2434081195652,1), (186429600,3052847060839,0), (193914000,1841539020589,1),
  (196025855,147713939402,0), (198407255,983871107402,0), (199597955,1401949691402,0), (203170055,2656185443402,0),
  (206742155,676844647277,0), (206841600,43241182714,0), (208372500,2000184911839,1), (208882800,2652499488214,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_1 : {xs : List Point // Path 3233576548125 (110394900,2865271624714,0) xs} :=
  ⟨arc7_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_1_ok : Path 3233576548125 (110394900,2865271624714,0) arc7_1 := checkedArc7_1.property

private def arc7_2 : List Point := [
  (213475500,2056177579339,0), (216267755,787896771152,1), (219429000,2121502358089,1), (221030555,2460211107152,1),
  (224602655,480870311027,0), (224702100,239215518964,0), (227763900,919526429089,0), (229294800,2876470158214,0),
  (229635000,2233487693089,1), (229805100,295208186464,0), (231746855,2989341815027,1), (232866900,975519096589,0),
  (234128255,591922434902,1), (234227700,1637165784214,0), (234397800,2932462825714,0), (235318955,1010001018902,1),
  (237700355,1846158186902,0), (241882200,1721154785464,0), (242392500,2373469361839,0), (242562600,435189855214,1),
  (244093500,2392133584339,0), (250047000,2457458363089,1), (253179455,814026682652,0), (253278900,1199489766589,1),
  (255320100,575171523964,0), (255560855,1650183850652,0), (256751555,2068262434652,1), (258381900,1255482434089,1),
  (259912800,3212426163214,0), (260323655,88921638527,0), (261954000,2588107920589,0), (264845700,1973121789214,1),
  (265015800,34842282589,0), (267467855,2597393142527,1), (269849255,199973762402,0), (271139400,1395464102839,0),
  (272500200,2057110790464,1), (273010500,2709425366839,1), (273421355,1454209514402,1), (274612055,1872288098402,0),
  (276242400,1451456770339,0), (277603200,2113103457964,0), (278184155,3126523850402,1), (282876300,230816618839,0),
  (285257700,2197092459214,1), (285328355,2401418806277,1), (287709755,3999426152,0), (288900455,422078010152,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_2 : {xs : List Point // Path 3233576548125 (208882800,2652499488214,1) xs} :=
  ⟨arc7_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_2_ok : Path 3233576548125 (208882800,2652499488214,1) arc7_2 := checkedArc7_2.property

private def arc7_3 : List Point := [
  (290530800,314805620089,0), (291281855,1258235178152,1), (292472555,1676313762152,1), (293422500,2933396036839,0),
  (293592600,995116530214,0), (295123500,2952060259339,0), (295463700,2309077794214,1), (296044655,2930549514152,1),
  (298525500,2989388704339,1), (303188855,2205444470027,1), (303288300,454787288839,1), (305570255,3041601638027,0),
  (306760955,226103673902,1), (306860400,1787412775339,1), (309142355,1062260841902,1), (310333055,1480339425902,0),
  (313905155,2734575177902,1), (316045800,594768957589,0), (318087000,3204027263089,0), (328193555,1284365089652,1),
  (331765655,2538600841652,1), (332375400,2067376112839,1), (338839200,2785015467964,0), (338909855,1813495797527,1),
  (340029900,2151365114089,1), (341291255,2649652965527,0), (341390700,2813011801714,0), (342071100,1527046871464,1),
  (344863355,670312169402,0), (349626155,2342626505402,1), (349725600,1611035872714,1), (351256500,334403053714,1),
  (354148200,2952993470464,1), (356359500,390395721214,0), (356770355,1617521461277,0), (357890400,2347339450339,0),
  (359251200,3008986137964,1), (362483100,1751017541464,0), (362723855,474337833152,1), (363914555,892416417152,1),
  (367486655,2146652169152,1), (369627300,1182691966339,1), (374220000,586370057464,1), (375070500,595702168714,0),
  (378202955,2675782877027,1), (380173500,651694836214,1), (384766200,55372927339,0), (385347155,1950677832902,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_3 : {xs : List Point // Path 3233576548125 (288900455,422078010152,1) xs} :=
  ⟨arc7_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_3_ok : Path 3233576548125 (288900455,422078010152,1) arc7_3 := checkedArc7_3.property

private def arc7_4 : List Point := [
  (392491355,1225572788777,0), (393611400,2739288122839,0), (394872755,2061729956777,0), (394972200,167358262339,0),
  (395142300,1462655303839,1), (398444855,82389160652,1), (399635555,500467744652,0), (399735000,866333394964,0),
  (402626700,251347263589,0), (403307100,2198958881464,0), (405688500,931658173714,1), (407729700,307339931089,1),
  (410791500,987650841214,1), (412733255,1865755620527,0), (413002800,1658629640089,1), (413923955,2283834204527,1),
  (416064600,2338940550214,1), (416305355,3119991372527,1), (417496055,304493408402,0), (419126400,3019251460339,1),
  (421068155,1558729160402,1), (428652000,1183625177464,0), (430593755,1669781284277,0), (431883900,3159233129089,0),
  (433244700,587303268589,0), (435356555,108519072152,1), (436986900,3215225796589,0), (438517800,1938592977589,1),
  (438928655,1362754824152,1), (439538400,9645582214,0), (448454255,1473806948027,1), (449644955,1891885532027,1),
  (451275300,2078574646339,0), (454167000,1463588514964,1), (454337100,2758885556464,1), (459270000,1519581182464,1),
  (461821500,1547577516214,0), (463933355,441675443777,1), (466314755,1277832611777,0), (467505455,1695911195777,0),
  (467604900,317605253464,1), (469886855,2532068363777,0), (471517200,1007248274839,0), (476790300,2358537983839,1),
  (481793855,245701107527,0), (484175255,1081858275527,0), (484955100,3094841561464,1), (485365955,1499936859527,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_4 : {xs : List Point // Path 3233576548125 (385347155,1950677832902,0) xs} :=
  ⟨arc7_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_4_ok : Path 3233576548125 (385347155,1950677832902,0) arc7_4 := checkedArc7_4.property

private def arc7_5 : List Point := [
  (488938055,2754172611527,0), (490058100,3150834228964,1), (493119900,597568590964,1), (494650800,2554512320089,1),
  (499654355,49726771277,0), (502035755,885883939277,0), (502815600,57239349589,0), (503226455,1303962523277,0),
  (505607855,2140119691277,0), (506798555,2558198275277,1), (510300000,2079507857464,1), (510370655,578857479152,0),
  (512001000,2098172079964,0), (517104000,2154164747464,1), (519995700,1539178616089,1), (521086955,1107988187027,0),
  (523468355,1944145355027,1), (524659055,2362223939027,0), (528231155,382883142902,0), (528330600,337202687089,0),
  (529861500,2294146416214,1), (535375355,2891354646902,1), (538947455,912013850777,1), (541328855,1748171018777,0),
  (542519555,2166249602777,0), (545680800,3114438995089,0), (546091655,186908806652,0), (546191100,533177023339,1),
  (550613700,1875134621089,1), (550783800,3170431662589,0), (553235855,2695380310652,0), (555617255,297960930527,1),
  (558438300,20844115714,0), (559189355,1552196682527,0), (566433000,2695427199964,1), (567113400,1409462269714,1),
  (568474200,2071108957339,0), (571536000,2751419867464,0), (573477755,101986594277,0), (574668455,520065178277,1),
  (574767900,1493451270964,0), (576128700,2155097958589,0), (576809100,869133028339,0), (577049855,1356222346277,0),
  (580891500,2854073091214,1), (581812655,3028536682277,0), (585994500,2910065758714,0), (588956855,2303431638152,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_5 : {xs : List Point // Path 3233576548125 (485365955,1499936859527,1) xs} :=
  ⟨arc7_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_5_ok : Path 3233576548125 (485365955,1499936859527,1) arc7_5 := checkedArc7_5.property

private def arc7_6 : List Point := [
  (589396500,2947394203714,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_6 : {xs : List Point // Path 3233576548125 (588956855,2303431638152,0) xs} :=
  ⟨arc7_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_6_ok : Path 3233576548125 (588956855,2303431638152,0) arc7_6 := checkedArc7_6.property

private def cycle7 : Orbit := (3233576548125, 2947394203714, (arc7_0 ++ (arc7_1 ++ (arc7_2 ++ (arc7_3 ++ (arc7_4 ++ (arc7_5 ++ arc7_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle7_ok : OrbitValid cycle7 :=
  ⟨by decide, by decide, (joinPath arc7_0_ok (joinPath arc7_1_ok (joinPath arc7_2_ok (joinPath arc7_3_ok (joinPath arc7_4_ok (joinPath arc7_5_ok arc7_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc8_0 : List Point := [
  (2381400,2840828212636,0), (4833455,2896726207148,0), (8065355,2634493881023,1), (9426155,822197876273,1),
  (9525600,2331294938386,0), (16669800,1821761664136,0), (20241900,1566995027011,0), (23714555,1194549115148,0),
  (23814000,1312228389886,0), (24905255,417184248023,1), (27386100,1057461752761,0), (31369055,3126296143898,0),
  (34530300,547928478511,0), (35111255,2992846953023,0), (35721000,463006266136,0), (41234855,1304668027898,0),
  (41575055,2468382300773,0), (42085355,2597165436023,1), (42765755,1691017433648,0), (42865200,3187049540011,1),
  (45246600,3017205115261,1), (46678055,522637105148,1), (47698655,780203375648,0), (52390800,2507671841011,1),
  (53581500,2422749628636,0), (55353155,2711950404398,0), (55962900,2252905203886,0), (57904655,122289532523,1),
  (59095355,2578501213523,1), (59535000,1998138566761,1), (60966455,894988344023,0), (63007655,1410120885023,1),
  (64198355,632756017898,1), (71442000,1148916443011,1), (73723955,880990177148,1), (73823400,979072018261,0),
  (78586200,639383168761,1), (79847555,2426387800148,1), (80967600,469538744011,0), (83589755,2292938609273,1),
  (84950555,480642604523,0), (88111800,3193582017886,1), (91683900,2938815380761,1), (95256000,2684048743636,0),
  (98828100,2429282106511,1), (98898755,2922856118648,0), (100769855,1239343249148,0), (105872855,2527174601648,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_0 : {xs : List Point // Path 3233576548125 (0,3010672637386,0) xs} :=
  ⟨arc8_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_0_ok : Path 3233576548125 (0,3010672637386,0) arc8_0 := checkedArc8_0.property

private def arc8_1 : List Point := [
  (108934655,66296865023,1), (109544400,1664982195136,0), (111486155,710212541273,1), (112676855,3166424222273,0),
  (113116500,1410215558011,1), (114307200,1325293345636,0), (114547955,1482911352773,0), (115228355,576763350398,0),
  (116078855,1869260758523,0), (116589155,1998043893773,0), (116688600,1155448920886,1), (117099455,2126827029023,1),
  (117779855,1220679026648,0), (122882855,2508510379148,1), (123832800,645915646636,0), (125023500,560993434261,0),
  (127404900,391149009511,0), (130977000,136382372386,0), (134549100,3115192283386,1), (137171255,2880861618023,0),
  (140062955,1454915019023,1), (141693300,2605659009136,0), (142274255,935116422398,1), (148738055,410651770148,1),
  (149928755,2866863451148,0), (150028200,2011203522511,0), (152409600,1841359097761,0), (153841055,1698483122648,1),
  (159553800,1331825823511,0), (160134755,2208949608023,1), (165067655,1298135550023,0), (166258355,520770682898,1),
  (166698000,822292549261,0), (167888700,737370336886,1), (171361355,1808602035398,0), (173912855,2452517711648,0),
  (176464355,3096433387898,0), (177414300,57992637886,0), (178605000,3206646973636,1), (180886955,2056836194648,0),
  (180986400,3036802548886,0), (184558500,2782035911761,0), (185749200,2697113699386,0), (186670355,2438519544773,1),
  (188031155,626223540023,0), (188130600,2527269274636,0), (195274800,2017736000386,0), (195855755,1523039431148,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_1 : {xs : List Point // Path 3233576548125 (105872855,2527174601648,0) xs} :=
  ⟨arc8_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_1_ok : Path 3233576548125 (105872855,2527174601648,0) arc8_1 := checkedArc8_1.property

private def arc8_2 : List Point := [
  (202319555,998574778898,1), (203510255,221209911773,0), (203609700,1423280513761,0), (205991100,1253436089011,1),
  (206061755,865125588023,1), (207422555,2286406131398,0), (213035855,469444071023,0), (213135300,743902814761,0),
  (214326000,658980602386,1), (216707400,489136177636,1), (218819255,851127421148,1), (219839855,1108693691648,0),
  (220180055,2272407964523,0), (220279500,234369540511,0), (224942855,2396525044148,0), (230045855,450779848523,1),
  (230995800,2703646177261,1), (231916955,2000843527148,1), (232186500,2618723964886,1), (234567900,2448879540136,0),
  (236509655,3159891744398,0), (240251855,3026442553523,0), (241712100,1939346265886,1), (247225955,2630761036523,0),
  (249777455,41100164648,1), (254880455,1328931517148,0), (256000500,920279717386,0), (257091755,809132920523,0),
  (257191200,835357505011,1), (257431955,1972847193398,1), (261004055,2874329140148,1), (262194755,2096964273023,0),
  (266716800,155979806011,1), (267297755,151219077398,1), (267907500,71057593636,1), (269168855,1701282756023,0),
  (271210055,2216415297023,1), (272400755,1439050429898,1), (276313055,270670101398,0), (276823355,399453236648,0),
  (277433100,2625256442761,0), (278524355,2984448052898,0), (281075855,394787181023,1), (284577300,2115723168511,0),
  (288149400,1860956531386,1), (290091155,514238205023,1), (291721500,1606189894261,0), (292912200,1521267681886,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_2 : {xs : List Point // Path 3233576548125 (195855755,1523039431148,1) xs} :=
  ⟨arc8_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_2_ok : Path 3233576548125 (195855755,1523039431148,1) arc8_2 := checkedArc8_2.property

private def arc8_3 : List Point := [
  (295194155,1802069557523,0), (295293600,1351423257136,0), (297745655,2445985233773,1), (300807455,3218684045273,0),
  (303358955,629023173398,0), (303628500,756967770511,0), (310772700,247434496261,0), (311013455,2560770202148,1),
  (313154100,77590071511,1), (313224755,2040971605523,0), (313564955,3204685878398,0), (314585555,228675600773,1),
  (315776255,2684887281773,0), (320879255,739142086148,0), (321489000,2716711133011,0), (323870400,2546866708261,0),
  (325982255,2026973438648,0), (327442500,2292100071136,0), (328633200,2207177858761,0), (329894555,858593110148,1),
  (330404855,987376245398,0), (339349500,1442877947386,0), (340100555,200679267023,1), (346493700,933344673136,1),
  (348875100,763500248386,0), (350816855,2905125107273,0), (353368355,315464235398,0), (356019300,253966974136,0),
  (356940455,1216946182148,0), (357620855,310798179773,0), (359591400,3232776885136,0), (362043455,2504777534648,0),
  (362723855,1598629532273,1), (363163500,2978010248011,0), (364354200,2893088035636,0), (375070500,2128788124261,1),
  (380924555,802600442648,0), (381024000,1704177062386,0), (382214700,1619254850011,0), (384596100,1449410425261,0),
  (391740300,939877151011,0), (392931000,854954938636,1), (394872755,11237408648,1), (395312400,685110513886,0),
  (399295355,2205216763523,1), (400996355,1556635031648,1), (401846855,2849132439773,1), (402357155,2977915575023,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_3 : {xs : List Point // Path 3233576548125 (292912200,1521267681886,1) xs} :=
  ⟨arc8_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_3_ok : Path 3233576548125 (292912200,1521267681886,1) arc8_3 := checkedArc8_3.property

private def arc8_4 : List Point := [
  (402456600,175577239636,0), (404908655,388254703148,0), (406949855,903387244148,1), (409600800,2899620513511,0),
  (410791500,2814698301136,1), (411202355,898721188523,0), (413172900,2644853876386,1), (416745000,2390087239261,1),
  (417935700,2305165026886,0), (418176455,503039671523,1), (422769155,1662087888773,0), (428652000,1540865115511,1),
  (431033400,1371020690761,1), (434506055,1390523451398,0), (435796200,1031331841261,0), (436036955,1776872857148,1),
  (437057555,2034439127648,0), (442160555,88693932023,1), (445321800,351954142261,1), (446512500,267031929886,1),
  (448893900,97187505136,1), (452876855,2793139772273,0), (453656700,2991075203761,1), (454577855,2144558040398,1),
  (455428355,203478900398,0), (455938655,332262035648,1), (456038100,2821230779011,1), (457979855,847394576648,0),
  (458660255,3174823122398,1), (469206455,447047004023,0), (469886855,2774475549773,1), (470737355,833396409773,1),
  (471517200,1717242018136,0), (471757955,1090962680273,1), (473898600,1547397593386,1), (474309455,1734878356523,1),
  (477541355,1472646030398,0), (481042800,1037864319136,0), (482233500,952942106761,1), (484005155,948181378148,1),
  (484614900,783097682011,1), (488187000,528331044886,1), (489278255,1201081593023,0), (489377700,443408832511,1),
  (489618455,2364795865898,0), (491759100,273564407761,1), (492169955,3008711542148,0), (493190555,32701264523,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_4 : {xs : List Point // Path 3233576548125 (402357155,2977915575023,0) xs} :=
  ⟨arc8_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_4_ok : Path 3233576548125 (402357155,2977915575023,0) arc8_4 := checkedArc8_4.property

private def arc8_5 : List Point := [
  (494381255,2488912945523,0), (495742055,676616940773,0), (498903300,2997607681636,0), (500094000,2912685469261,1),
  (504587255,1830999102398,1), (505948055,18703097648,0), (506047500,2488074407386,0), (507138755,2474914778648,1),
  (509009855,791401909148,1), (509619600,2233307770261,0), (511561355,1435317585398,1), (516763800,1723774496011,1),
  (517174655,2851932073148,0), (517344755,1817000935523,0), (517954500,1638852283636,0), (518365355,2074567206023,0),
  (523908000,1214241221761,1), (525098700,1129319009386,0), (527480100,959474584636,0), (529421855,2709150771023,1),
  (529932155,2837933906273,1), (535035155,892188710648,1), (535815000,365019098011,0), (537586655,1536104386898,0),
  (538196400,195174673261,1), (542959200,3089062371886,0), (543199955,2952718874648,1), (545751455,363058002773,1),
  (552484800,2409684672886,0), (553675500,2324762460511,0), (554426555,2552371302023,1), (559629000,1900151398636,0),
  (560720255,3062837787398,1), (565142855,2023240594148,1), (565823255,1117092591773,0), (570926255,2404923944273,1),
  (571946855,2662490214773,1), (573917400,881084850136,1), (577049855,716745019148,1), (577390055,1880459292023,0),
  (577489500,626318213011,0), (577900355,2009242427273,0), (578680200,541396000636,0), (581061600,371551575886,0),
  (583003355,63497231648,1), (583513655,192280366898,0), (585554855,707412907898,1), (588205800,3095594849761,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_5 : {xs : List Point // Path 3233576548125 (493190555,32701264523,1) xs} :=
  ⟨arc8_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_5_ok : Path 3233576548125 (493190555,32701264523,1) arc8_5 := checkedArc8_5.property

private def arc8_6 : List Point := [
  (589396500,3010672637386,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_6 : {xs : List Point // Path 3233576548125 (588205800,3095594849761,0) xs} :=
  ⟨arc8_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_6_ok : Path 3233576548125 (588205800,3095594849761,0) arc8_6 := checkedArc8_6.property

private def cycle8 : Orbit := (3233576548125, 3010672637386, (arc8_0 ++ (arc8_1 ++ (arc8_2 ++ (arc8_3 ++ (arc8_4 ++ (arc8_5 ++ arc8_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle8_ok : OrbitValid cycle8 :=
  ⟨by decide, by decide, (joinPath arc8_0_ok (joinPath arc8_1_ok (joinPath arc8_2_ok (joinPath arc8_3_ok (joinPath arc8_4_ok (joinPath arc8_5_ok arc8_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc9_0 : List Point := [
  (410855,9399065962529,0), (524255,6131582743529,0), (694355,1230357915029,0), (864455,10341298128404,1),
  (1134000,7171391836003,1), (1984500,11660137347253,0), (2395355,8266769797529,0), (2551500,640469312878,1),
  (2835000,2136717816628,1), (3075755,2674035525404,1), (3415955,6883750910279,0), (3812855,9459724685654,0),
  (4536000,11114208839128,1), (5116955,13920162792779,1), (5386500,1590789308503,1), (5513855,2483971526279,0),
  (5627255,13228653349154,0), (5797355,8327428520654,0), (5953500,4583286316003,0), (7087500,10568280331003,1),
  (7654500,13560777338503,0), (8788500,5533606311628,0), (8859155,4178371858904,0), (9639000,10022351822878,1),
  (10560155,11214783741404,1), (11056500,3491429299753,1), (11467355,13099248073154,0), (11580755,9831764854154,1),
  (12190500,9476423314753,0), (13041000,13965168826003,1), (13891500,4441749295378,0), (14018855,9641700855029,0),
  (14132255,6374217636029,1), (14359055,13851416239904,0), (15592500,13419240317878,0), (15663155,4299689305154,0),
  (16060055,6875663080529,0), (16443000,3895820787253,0), (17010000,6888317794753,0), (17293500,8384566298503,0),
  (17860500,11377063306003,1), (18144000,12873311809753,1), (18384755,9953082300404,0), (18994500,3349892279128,1),
  (19405355,8570063413154,1), (19845000,7838637790378,0), (20412000,10831134797878,1), (20936255,6495535082279,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_0 : {xs : List Point // Path 14012165041875 (0,1186397821003,0) xs} :=
  ⟨arc9_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_0_ok : Path 14012165041875 (0,1186397821003,0) arc9_0 := checkedArc9_0.property

private def arc9_1 : List Point := [
  (21673355,13281224242529,0), (21786755,10013741023529,1), (22113000,5796460778503,0), (22963500,10285206289753,0),
  (23247000,11781454793503,1), (23657855,12148928077529,1), (23814000,761786759128,0), (24168155,11457418633904,0),
  (24678455,10765909190279,1), (24948000,6746780774128,0), (25515000,9739277781628,0), (27229955,7308361972154,1),
  (27499500,6200852266003,0), (28917000,13682094784753,1), (29441255,13653264411029,1), (30051000,5654923757878,1),
  (30901500,10143669269128,1), (31468500,13136166276628,0), (32332955,393267535904,1), (32729855,2969241311279,1),
  (33453000,9597740761003,0), (34303500,74321230378,1), (34374155,11639394803279,1), (34870500,3066818237878,1),
  (35621555,3721409478029,0), (36571500,12044309260378,0), (37435955,7490338141529,1), (37705500,4017138233503,1),
  (37776155,11700053526404,1), (38173055,263862259904,0), (38556000,8505883744753,1), (40257000,3471209725378,0),
  (41234855,10126970640029,0), (41674500,10952452244128,0), (41958000,12448700747878,1), (42879155,4784959090154,1),
  (43276055,7360932865529,1), (43375500,5917778224753,0), (43389455,4093449646529,1), (43659000,7414026728503,0),
  (44509500,11902772239753,1), (45600755,10438352085404,0), (45927000,5371849716628,0), (48038855,10248288086279,0),
  (48322355,2079580038779,1), (48492455,11190520252154,1), (48762000,6322169712253,0), (48889355,13766494027529,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_1 : {xs : List Point // Path 14012165041875 (20936255,6495535082279,1) xs} :=
  ⟨arc9_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_1_ok : Path 14012165041875 (20936255,6495535082279,1) arc9_1 := checkedArc9_1.property

private def arc9_2 : List Point := [
  (49612500,10810915223503,1), (50193455,4214767092779,0), (51313500,5776241204128,0), (51384155,11942688418904,0),
  (51781055,506497152404,1), (52164000,10264986715378,0), (53014500,741567184753,0), (53425355,9176650644404,1),
  (53482055,7542909034904,1), (53581500,3734064192253,1), (55566000,195638676628,0), (55806755,10620328254779,0),
  (56033555,4085361816779,0), (56416500,4684384187878,1), (56983500,7676881195378,1), (57267000,9173129699128,0),
  (57834000,12165626706628,1), (58968000,4138455679753,1), (59095355,13948470196904,0), (59435555,4146020539904,0),
  (59535000,7130952687253,0), (59818500,8627201191003,0), (61079855,12816174031904,0), (61519500,3592527171628,0),
  (62086500,6585024179128,0), (63787500,1550350159753,1), (64638000,6039095671003,0), (65048855,10551581701904,1),
  (66182855,5901079595654,1), (66352955,999854767154,0), (66622500,2500670155378,1), (66749855,3575828542529,1),
  (67090055,7785543927404,0), (67600355,7094034483779,0), (69244655,1752022933904,0), (69641555,4327996709279,1),
  (70875000,10932232669753,1), (71852855,10672899148154,0), (71966255,7405415929154,0), (72136355,2504191100654,0),
  (72292500,4401310146628,1), (72306455,11615131314029,1), (72646655,1812681657029,1), (73993500,13378801169128,1),
  (74744555,11425067314904,1), (74844000,3855381638503,1), (74857955,8157584095904,0), (75127500,5351630142253,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_2 : {xs : List Point // Path 14012165041875 (48889355,13766494027529,0) xs} :=
  ⟨arc9_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_2_ok : Path 14012165041875 (48889355,13766494027529,0) arc9_2 := checkedArc9_2.property

private def arc9_3 : List Point := [
  (75595055,931108214279,0), (75978000,9840375653503,1), (76828500,316956122878,0), (77069255,490321492904,0),
  (77239355,9601261706279,1), (77296055,7967520096779,0), (77679000,4805701634128,0), (79380000,13783192656628,1),
  (81081000,8748518637253,0), (81931500,13237264148503,1), (82909355,360916216904,1), (83022755,11105598039779,0),
  (85801055,1113084383654,1), (85900500,6160413117253,0), (85914455,11857766206529,1), (86184000,7656661621003,0),
  (87885000,2621987601628,0), (89302500,10103230120378,0), (90166955,1424465829029,0), (90847355,9843896598779,0),
  (91017455,4942671770279,1), (91854000,9557301612253,1), (92137500,11053550116003,1), (93228755,11287574209154,1),
  (93838500,6018876096628,0), (97240500,9961693099753,0), (98161655,9273704601404,1), (98501855,13483419986279,1),
  (98671955,8582195157779,0), (99012155,12791910542654,0), (99409055,1355719276154,1), (100359000,12408261599128,1),
  (101620355,7700621715029,0), (102343500,8869836083503,0), (103761000,2338913560378,0), (103774955,1667100721529,1),
  (104115155,5876816106404,0), (104171855,4243074496904,1), (105745500,12812653086628,1), (107573855,4303733220029,0),
  (108013500,10770476074753,1), (108707855,13665396155654,1), (108877955,8764171327154,0), (109615055,1537695445529,0),
  (109714500,5735802055378,1), (109728455,12282377268404,0), (109998000,7232050559128,1), (110565000,10224547566628,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_3 : {xs : List Point // Path 14012165041875 (75127500,5351630142253,0) xs} :=
  ⟨arc9_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_3_ok : Path 14012165041875 (75127500,5351630142253,0) arc9_3 := checkedArc9_3.property

private def arc9_4 : List Point := [
  (110848500,11720796070378,1), (112279955,8824830050279,0), (112549500,6686122051003,0), (112676855,11400803825654,1),
  (114321155,6058792275779,1), (114661355,10268507660654,0), (114718055,8634766051154,0), (115568555,12152971992404,1),
  (116872655,2601245057654,1), (117042755,11712185271029,0), (117652500,5594265034753,0), (119594255,8254638052904,0),
  (119821055,1719671614904,0), (119934455,12464353437779,0), (120331355,1028162171279,0), (121621500,12529579045378,1),
  (122826155,13216521604529,0), (123223055,1780330338029,0), (123606000,8991153529753,1), (124173000,11983650537253,0),
  (124456500,13479899041003,0), (124924055,8816742220529,1), (125037455,5549259001529,1), (125547755,4857749557904,0),
  (125874000,6948976517878,1), (127418855,6992936611904,0), (128099255,1400202339779,1), (128326055,8877400943654,1),
  (128425500,6403048009753,1), (128709000,7899296513503,1), (128836355,8185891500029,1), (130410000,2864622494128,1),
  (130877555,5419853725529,1), (132111000,11842113516628,0), (132521855,77842175654,0), (132961500,2318693986003,0),
  (133088855,11764756164404,0), (133812000,6807439497253,0), (135229500,276516974128,0), (136490855,11825414887529,0),
  (137794955,2273687952779,0), (138915000,5715582481003,0), (140686655,3025856119529,0), (141183000,3673405469128,0),
  (141466500,5169653972878,0), (141537155,6544062060779,0), (142033500,8162150980378,0), (143578355,3778024286279,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_4 : {xs : List Point // Path 14012165041875 (110565000,10224547566628,1) xs} :=
  ⟨arc9_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_4_ok : Path 14012165041875 (110565000,10224547566628,1) arc9_4 := checkedArc9_4.property

private def arc9_5 : List Point := [
  (144018000,4623725464753,0), (145435500,12104967983503,0), (145719000,13601216487253,1), (145959755,5221701896654,0),
  (146696855,12007391056904,1), (146810255,8739907837904,0), (147037055,2204941399904,0), (147420000,8566542467878,1),
  (148511255,1764154678529,0), (149121000,3531868448503,0), (149191655,10183585448279,1), (149971500,8020613959753,1),
  (150538500,11013110967253,1), (151232855,7417547673779,0), (151672500,2985939940378,0), (151743155,6726038230154,1),
  (152083355,10935753615029,0), (153090000,10467182459128,1), (157243055,2386917569279,0), (157356455,13131599392154,1),
  (159327000,1348154416003,0), (159397655,10365561617654,0), (159894000,4340651423503,1), (160645055,2447576292404,1),
  (161595000,13318142446003,0), (161878500,802225907878,0), (162289355,11117729784404,0), (163196555,13002194116154,1),
  (163296000,8283468426628,1), (163579500,9779716930378,1), (165280500,4745042911003,0), (166131000,9233788422253,1),
  (167052155,14005085005154,0), (167562455,13313575561529,1), (167902655,3511125904529,0), (168399000,7191611410378,1),
  (169533000,13176605425378,0), (170454155,53578686404,1), (170794355,4263294071279,1), (170950500,6645682902253,1),
  (172325255,2188765740404,1), (173175755,5706971681654,1), (173345855,805746853154,0), (173912855,12492660841904,0),
  (174352500,10588499905378,0), (174636000,12084748409128,0), (175613855,5516907682529,0), (178038000,2015400370378,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_5 : {xs : List Point // Path 14012165041875 (143578355,3778024286279,0) xs} :=
  ⟨arc9_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_5_ok : Path 14012165041875 (143578355,3778024286279,0) arc9_5 := checkedArc9_5.property

private def arc9_6 : List Point := [
  (178448855,7902817458779,0), (178505555,6269075849279,1), (179015855,5577566405654,0), (180660155,235554855779,0),
  (181156500,4461968869753,1), (181440000,5958217373503,0), (181907555,6329734572404,1), (183991500,5412288865378,0),
  (185692500,377614846003,1), (186160055,9908599236779,1), (187393500,9355105868503,1), (188314655,3875078243279,0),
  (188811000,2824183345378,1), (189165155,7393284184529,0), (191362500,2278254837253,1), (191773355,2301995356904,1),
  (192213000,6767000348503,0), (192496500,8263248852253,1), (195048000,7717320344128,0), (195898500,12206065855378,1),
  (196465500,1186397821003,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_6 : {xs : List Point // Path 14012165041875 (178038000,2015400370378,0) xs} :=
  ⟨arc9_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_6_ok : Path 14012165041875 (178038000,2015400370378,0) arc9_6 := checkedArc9_6.property

private def cycle9 : Orbit := (14012165041875, 1186397821003, (arc9_0 ++ (arc9_1 ++ (arc9_2 ++ (arc9_3 ++ (arc9_4 ++ (arc9_5 ++ arc9_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle9_ok : OrbitValid cycle9 :=
  ⟨by decide, by decide, (joinPath arc9_0_ok (joinPath arc9_1_ok (joinPath arc9_2_ok (joinPath arc9_3_ok (joinPath arc9_4_ok (joinPath arc9_5_ok arc9_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc10_0 : List Point := [
  (113400,10666514996534,0), (694355,12254006273662,0), (2395355,13224545843662,0), (2962355,8877337353037,0),
  (4946855,668190156787,1), (5216400,3751420560284,0), (5797355,1153459941787,0), (6804000,43150619909,0),
  (7087500,5886607614284,1), (7654500,3561356561159,0), (8065355,11788956063037,0), (10049855,3579808866787,1),
  (11467355,13730035203037,1), (11750855,4550348436787,0), (12190500,12983678219909,0), (12417300,6448711781909,0),
  (12601355,5035618221787,0), (13211100,11600659332659,0), (13451855,5520888006787,1), (14061600,1106700232034,1),
  (14118300,13485123664409,1), (14302355,6006157791787,1), (15152855,6491427576787,0), (16853855,7461967146787,1),
  (17633700,10278299168534,1), (17704355,7947236931787,0), (17860500,3743332730534,1), (17973900,475849511534,1),
  (18271355,3600028441162,1), (18484200,13796505109784,0), (18554855,8432506716787,1), (19121855,4085298226162,1),
  (19405355,8917776501787,1), (19845000,2611036565534,1), (21106355,9888316071787,1), (21673355,5541107581162,0),
  (21956855,10373585856787,0), (23374355,6511647151162,1), (23587200,6881410673534,1), (23657855,11344125426787,0),
  (23814000,346444235534,1), (24948000,9708107171159,0), (25075355,7482186721162,1), (25515000,7382856118034,0),
  (26365500,10901062059284,0), (27910355,13770474351787,0), (30618000,467761681784,1), (30901500,6311218676159,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_0 : {xs : List Point // Path 14012165041875 (0,13933998215534,0) xs} :=
  ⟨arc10_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_0_ok : Path 14012165041875 (0,13933998215534,0) arc10_0 := checkedArc10_0.property

private def arc10_1 : List Point := [
  (32162855,2184658234912,0), (33580355,12334884571162,1), (33679800,10330870061909,0), (33793200,7063386842909,1),
  (36004500,13408289281784,0), (36231300,6873322843784,1), (36344700,3605839624784,0), (36415355,4611007159912,0),
  (37535400,11333760950909,1), (37875600,1531311293909,0), (38116355,5581546729912,0), (38683355,1234338239287,0),
  (38966855,6066816514912,0), (39533855,1719608024287,1), (39817355,6552086299912,0), (40427100,12085929117659,0),
  (41234855,2690147594287,0), (41334300,13970393449409,1), (41518355,7522625869912,0), (41674500,4167943792409,0),
  (42298200,208951129784,0), (42978600,8628381899534,0), (43219355,8493165439912,0), (44069855,8978435224912,0),
  (46621355,10434244579912,0), (47741400,11515737120284,0), (48932100,5231493404534,1), (49612500,13650924174284,1),
  (49839300,7115957736284,0), (50023355,12375323719912,0), (51483600,1773946186409,0), (51540300,140204576909,1),
  (53992355,9969194369287,1), (54091800,10694822400659,1), (54275855,789507603037,1), (55736100,5352810850784,0),
  (57267000,3278282519909,0), (57493800,10755481123784,0), (58287600,1895263632659,1), (59138100,5413469573909,0),
  (59378855,3701126313037,1), (60158700,4030450686659,0), (60385500,11507649290534,1), (60796355,13851352649287,1),
  (61009200,7548656627909,1), (62937000,8050102072409,0), (65048855,2265536532412,1), (65148300,382839469409,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_1 : {xs : List Point // Path 14012165041875 (30901500,6311218676159,0) xs} :=
  ⟨arc10_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_1_ok : Path 14012165041875 (30901500,6311218676159,0) arc10_1 := checkedArc10_1.property

private def arc10_2 : List Point := [
  (65332355,7098014808037,1), (65899355,2750806317412,1), (66182855,7583284593037,1), (66339000,8110760795534,0),
  (66792600,9052992961409,1), (67033355,8068554378037,1), (67473000,3460258689284,0), (67600355,3721345887412,1),
  (67699800,10937457293159,0), (67883855,8553824163037,0), (68663700,11188180015409,0), (68734355,9039093948037,1),
  (69584855,9524363733037,1), (70151855,5177155242412,1), (70435355,10009633518037,0), (71215200,7730632797284,0),
  (71442000,1195666359284,1), (71852855,6147694812412,1), (72136355,10980173088037,1), (72703355,6632964597412,0),
  (72802800,4022362856909,0), (72986855,11465442873037,0), (73426500,63370194284,0), (73653300,7540568798159,1),
  (74404355,7603504167412,1), (74687855,12435982443037,1), (75354300,564815638784,0), (76955855,9059313522412,0),
  (77239355,13891791798037,1), (77508900,8543459687159,1), (78869700,11370156184784,0), (79096500,4835189746784,1),
  (79507355,10515122877412,1), (80060400,5085912469034,0), (80641355,1820705896162,0), (81761400,12122324351534,1),
  (82909355,12456202017412,1), (82952100,5838080635784,0), (83192855,3276515251162,0), (83859300,7722544967534,0),
  (84043355,3761785036162,0), (84893855,4247054821162,0), (85744355,4732324606162,1), (86184000,10799964187409,0),
  (86524200,997514530409,1), (86594855,5217594391162,0), (87374700,4515720471659,0), (87601500,11992919075534,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_2 : {xs : List Point // Path 14012165041875 (65148300,382839469409,1) xs} :=
  ⟨arc10_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_2_ok : Path 14012165041875 (65148300,382839469409,1) arc10_2 := checkedArc10_2.property

private def arc10_3 : List Point := [
  (88012355,1355655685537,0), (89713355,2326195255537,1), (89926200,1058173253534,0), (89996855,7158673531162,1),
  (90563855,2811465040537,1), (91287000,3884869751159,1), (91697855,8129213101162,1), (91854000,1559618698034,1),
  (92548355,8614482886162,0), (93158100,6020056805159,1), (95099855,10070292241162,1), (95256000,1620277421159,0),
  (96517355,6208353535537,0), (97367855,6693623320537,0), (97467300,7965179860034,1), (97651355,11526101596162,1),
  (98501855,12011371381162,1), (99352355,12496641166162,1), (100132200,1240149422909,1), (101322900,8968070749034,1),
  (102343500,7585051861784,1), (103604855,910825049287,1), (103874400,5510523530909,1), (105462000,1802253590534,1),
  (107573855,12516860740537,1), (107673300,8147156029409,1), (107786700,4879672810409,1), (107857355,3337173974287,1),
  (108637200,8397878751659,1), (108977400,12607594136534,0), (109317600,2805144479534,1), (109558355,4307713544287,1),
  (109998000,11224575249284,1), (110125355,13972670095537,1), (110848500,730616148659,0), (112776300,1232061593159,1),
  (113626800,4750267534409,1), (114080400,5692499700284,0), (114420600,9902215085159,1), (114661355,7219332254287,1),
  (117879300,8329132198784,1), (118913855,9645681179287,0), (120033900,2295611205284,0), (120374100,6505326590159,0),
  (120614855,10616220749287,1), (121054500,912592318034,1), (121181855,6269012258662,0), (121281300,8389790921909,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_3 : {xs : List Point // Path 14012165041875 (87601500,11992919075534,0) xs} :=
  ⟨arc10_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_3_ok : Path 14012165041875 (87601500,11992919075534,0) arc10_3 := checkedArc10_3.property

private def arc10_4 : List Point := [
  (122315855,11586760319287,1), (122982300,1414037762534,1), (124796700,5182966426034,1), (125136900,9392681810909,0),
  (125717855,13527839459287,0), (126284855,9180630968662,1), (126384300,1474696485659,1), (126497700,12219378308534,0),
  (126568355,944202412,0), (126837900,2416928651534,1), (127418855,486213987412,1), (127985855,10151170538662,0),
  (128836355,10636440323662,0), (128935800,12029314309409,0), (129559500,8070321646784,0), (129970355,1942023342412,0),
  (130580100,6687302759534,0), (131600700,5304283872284,1), (132111000,4612774428659,0), (132238355,12577519463662,0),
  (132678000,2287523375534,0), (134379000,9323935258034,1), (136490855,991703346787,0), (136774355,5824181622412,1),
  (137214000,11709845034284,1), (137341355,1476973131787,1), (137781000,9384593981159,0), (138475355,6794721192412,1),
  (139042355,2447512701787,1), (139325855,7279990977412,1), (139892855,2932782486787,1), (140105700,12462013201034,0),
  (141026855,8250530547412,1), (141593855,3903322056787,0), (141877355,8735800332412,0), (142997400,13214181367784,0),
  (143294855,4873861626787,1), (144428855,10191609687412,1), (145095300,8814401983784,0), (145279355,10676879472412,1),
  (145846355,6329670981787,0), (146980355,11647419042412,1), (148950900,9817292872784,1), (150098855,8756019906787,1),
  (150311700,12643989370409,0), (150538500,6109022932409,0), (150949355,9241289691787,1), (151502400,6359745654659,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_4 : {xs : List Point // Path 14012165041875 (121281300,8389790921909,1) xs} :=
  ⟨arc10_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_4_ok : Path 14012165041875 (121281300,8389790921909,1) arc10_4 := checkedArc10_4.property

private def arc10_5 : List Point := [
  (152083355,546872710537,1), (153713700,12704648093534,1), (154394100,7111913821409,1), (154634855,2002682065537,1),
  (155301300,8996378153159,1), (155485355,2487951850537,0), (155641500,13206093538034,1), (155925000,5037385490534,0),
  (156945600,3654366603284,1), (157626000,12073797373034,0), (158703300,9057036876284,0), (158816700,5789553657284,1),
  (159043500,13266752261159,0), (159454355,81822499912,0), (160744500,6290999101784,0), (161028000,12134456096159,1),
  (161155355,1052362069912,1), (161254800,5599489658159,1), (162289355,6370110130537,1), (162558900,10059927765284,0),
  (162899100,257478108284,0), (163990355,7340649700537,1), (164557355,2993441209912,0), (164840855,7825919485537,1),
  (165450600,10812095932034,0), (166258355,3963980779912,1), (166541855,8796459055537,0), (166698000,2894110606784,0),
  (166811400,13638792429659,0), (167108855,4449250564912,1), (167321700,12947282986034,0), (167661900,3144833329034,1),
  (168242855,9766998625537,0), (168809855,5419790134912,0), (169249500,13448728430534,0), (169943855,10737538195537,1),
  (173345855,12678617335537,1), (173912855,8331408844912,1), (174636000,12377090988659,0), (175046855,13649156905537,0),
  (175316400,6784356716534,1), (176563800,12878536433159,0), (176904000,3076086776159,1), (177598355,1092801218662,1),
  (178888500,1943790611159,1), (179015855,11243027554912,0), (179965800,12939195156284,1), (180419400,13881427322159,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_5 : {xs : List Point // Path 14012165041875 (151502400,6359745654659,0) xs} :=
  ⟨arc10_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_5_ok : Path 14012165041875 (151502400,6359745654659,0) arc10_5 := checkedArc10_5.property

private def arc10_6 : List Point := [
  (182417855,13184106694912,1), (183311100,621430447034,1), (184161600,4139636388284,0), (184218300,2505894778784,0),
  (184402355,4974959498662,1), (185182200,2756617501034,0), (185522400,6966332885909,1), (185862600,11176048270784,1),
  (186103355,5945499068662,1), (186372900,10484538827159,1), (187520855,2083560363037,0), (187960500,6776268886784,0),
  (188584200,2817276224159,0), (188924400,7026991609034,1), (190922855,4024639503037,1), (191206355,8857117778662,1),
  (192907355,9827657348662,0), (193474355,5480448858037,0), (193757855,10312927133662,1), (194608355,10798196918662,1),
  (196465500,13933998215534,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_6 : {xs : List Point // Path 14012165041875 (180419400,13881427322159,1) xs} :=
  ⟨arc10_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_6_ok : Path 14012165041875 (180419400,13881427322159,1) arc10_6 := checkedArc10_6.property

private def cycle10 : Orbit := (14012165041875, 13933998215534, (arc10_0 ++ (arc10_1 ++ (arc10_2 ++ (arc10_3 ++ (arc10_4 ++ (arc10_5 ++ arc10_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle10_ok : OrbitValid cycle10 :=
  ⟨by decide, by decide, (joinPath arc10_0_ok (joinPath arc10_1_ok (joinPath arc10_2_ok (joinPath arc10_3_ok (joinPath arc10_4_ok (joinPath arc10_5_ok arc10_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc11_0 : List Point := [
  (1941755,9958785225869,0), (5411795,2344902299219,1), (10208615,721674868394,1), (11535395,6712330364219,1),
  (11634840,6898794162583,0), (11736900,6585795151258,0), (12351875,12339033521294,0), (12658055,17601784339619,0),
  (13165740,2203808992708,0), (13573980,951812947408,1), (13678655,18329689017119,1), (14696640,22730720898208,1),
  (16128095,9987901412969,0), (19087835,2010066147569,1), (19189895,12171615445469,1), (20006375,17798318602544,0),
  (21432600,2072786150758,1), (21534660,1759787139433,1), (22149635,4193780180069,1), (22963500,22599698056258,0),
  (23677920,20408704976983,0), (23782595,15447186494219,1), (24494400,17904712886383,0), (24599075,21073889651294,0),
  (31028855,5482171459244,0), (32049455,6210076136744,1), (33781860,14643699931183,0), (34090655,7665885491744,0),
  (34396835,12928636310069,1), (34700400,11826708829258,1), (35006580,10887711795283,1), (36233915,19283244144644,1),
  (37560695,52002565094,1), (39803400,21398655338383,1), (40826615,22558815193394,1), (41234855,12761218234244,0),
  (41436360,16390671157183,1), (42048720,14512677089233,1), (42153395,3327573613844,0), (43888415,24742529225894,0),
  (45110520,5122706749483,1), (45113135,20571635423819,1), (48478500,20015636451133,0), (51951155,20404217347994,0),
  (53377380,4991683907533,0), (53581500,4365685884883,1), (53683560,4052686873558,0), (53686175,16597275884669,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_0 : {xs : List Point // Path 25221897075375 (0,17358784378258,0) xs} :=
  ⟨arc11_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_0_ok : Path 25221897075375 (0,17358784378258,0) arc11_0 := checkedArc11_0.property

private def arc11_1 : List Point := [
  (53992355,21860026702994,0), (54500040,1548694782958,1), (55012955,22587931380494,0), (55112400,24892597790383,0),
  (56643300,20197612620508,0), (59705100,10807642280758,0), (63685440,23822577914458,0), (64708655,4281128741369,1),
  (65216340,19127592744583,0), (65318400,18814593733258,0), (66543120,15058605597358,1), (67770455,6464842773869,1),
  (68278140,9737622404833,1), (68992560,7546629325558,0), (69911100,4729638223633,1), (71952300,23691555072508,1),
  (73585260,18683570891308,0), (74506415,21357772475519,0), (76647060,9293600551558,1), (76649675,7753234053044,0),
  (77259420,7415606483608,1), (80017655,15199698903869,0), (81854735,21554306738444,1), (82158300,17613551015383,1),
  (84304175,13212519134294,1), (85118040,8536579686958,0), (85222715,3778874513894,1), (85526280,7284583641658,1),
  (86141255,19567126968869,0), (86648940,3841594517083,1), (88179840,24368506422583,1), (88692755,21386888662619,1),
  (90425160,17482528173433,1), (91958675,18671804215544,1), (93486960,8092557833683,1), (94099320,6214563765733,1),
  (94915800,3710571675133,1), (95020475,20855518248044,1), (95630220,1519578595858,1), (96446700,24237483580633,1),
  (97163735,7250979825569,0), (98388455,3080086023494,0), (100531715,14697444676394,1), (100835280,10778526093658,0),
  (101756435,10526550874319,1), (101858495,20688100172219,1), (102060000,7022537957758,1), (103590900,2327552787883,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_1 : {xs : List Point // Path 25221897075375 (53686175,16597275884669,0) xs} :=
  ⟨arc11_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_1_ok : Path 25221897075375 (53686175,16597275884669,0) arc11_1 := checkedArc11_1.property

private def arc11_2 : List Point := [
  (105736775,3276620286419,1), (106550640,18472478534833,1), (108186215,20156729757644,0), (109512995,925488178094,1),
  (112574795,3109202210594,1), (113697455,13998656185994,1), (115636595,5292916243094,1), (117167495,6384773259344,1),
  (117779855,16910274895994,0), (117983975,12011476416419,0), (118797840,6134494251208,1), (119206080,4882498205908,1),
  (119310755,18002131912244,0), (122372555,20185845944744,1), (123390540,17271435816958,1), (123495215,5853402844769,1),
  (124002900,15393441749008,1), (124107575,16378904481419,0), (125329680,11324454601783,1), (127883795,14027772373094,1),
  (128595600,1308486239383,0), (130228560,21522399133558,0), (130840920,19644405065608,1), (130945595,16211486405594,0),
  (132371820,14949419895733,0), (134007395,18395200438094,0), (134211515,13496401958519,0), (135739800,4620452522008,1),
  (137270700,25147364427508,0), (137681555,5882519031869,1), (138191855,6246471370619,1), (138600095,21670771486844,0),
  (138699540,20765378268958,1), (139107780,19513382223658,1), (140332500,15757394087758,0), (140944860,13879400019808,0),
  (141761340,11375407929208,0), (143700480,5428426714033,1), (146152535,16968507270194,0), (147068460,20321356415683,1),
  (147071075,7534862649794,1), (148397855,13525518145619,0), (149520515,24414972121019,0), (150439055,14981327500619,1),
  (151459655,15709232178119,0), (151663775,10810433698544,1), (152477640,3732408815458,0), (155539440,19564335551083,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_2 : {xs : List Point // Path 25221897075375 (103590900,2327552787883,0) xs} :=
  ⟨arc11_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_2_ok : Path 25221897075375 (103590900,2327552787883,0) arc11_2 := checkedArc11_2.property

private def arc11_3 : List Point := [
  (157478580,13617354335908,1), (159213600,8296371143383,1), (160744500,3601385973508,1), (161155355,22624326614369,1),
  (161461535,2665180357319,1), (162377460,23815298867683,1), (164217155,24808040646869,0), (164520720,17242319629858,1),
  (166768655,1405905265244,1), (166868100,10043342369383,0), (169113420,3157364120233,1), (169419600,2218367086258,0),
  (169830455,3589619297744,1), (170034575,23912717893544,1), (170848440,23058278003083,0), (172175220,18989290855858,0),
  (172279895,20469728768969,1), (172379340,18363292833208,1), (173096375,874534850669,0), (173910240,13668307663333,0),
  (174318480,12416311618033,0), (175441140,8973322493458,1), (175849380,7721326448158,0), (177686460,2087344244308,1),
  (178301435,14675607536069,1), (179832335,15767464552319,0), (181669415,22122072386894,0), (182177100,13537284821383,1),
  (182894135,17951178584819,1), (183708000,8842299651508,1), (184422420,6651306572233,1), (186259500,1017324368383,1),
  (187688340,21857235285208,1), (189323915,2359460392769,0), (190548635,23410463666069,0), (190650695,8350115888594,0),
  (194526360,886301526433,0), (194835155,21423283896494,1), (195243395,11625686937344,0), (196059875,17252390094419,1),
  (196978415,7818745474019,0), (197281980,17657225296033,1), (199017000,12336242103508,1), (201262320,5450263854358,0),
  (201571115,11094316522769,0), (202183475,21619818159419,0), (202489655,1660671902369,0), (202793220,755278684483,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_3 : {xs : List Point // Path 25221897075375 (155539440,19564335551083,0) xs} :=
  ⟨arc11_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_3_ok : Path 25221897075375 (155539440,19564335551083,0) arc11_3 := checkedArc11_3.property

private def arc11_4 : List Point := [
  (204630300,20343193556008,0), (205551455,3844385934869,0), (205857635,9107136753194,1), (205959695,19268686051094,0),
  (210753900,1563252876508,1), (211366260,24907155883933,0), (212182740,22403163793333,0), (212287415,18737315636519,1),
  (214326000,15830184555508,0), (215349215,20921029669019,1), (215757455,11123432709869,0), (215856900,11135199385633,1),
  (217387800,6440214215758,1), (218102220,4249221136483,1), (218819255,13307146742369,0), (220449600,22272140951383,1),
  (224330495,7149073170719,1), (226062900,5057195328508,1), (227290235,24393134980694,0), (227593800,362210158633,0),
  (227899980,24645110200033,0), (229430880,19950125030158,1), (230658215,6617702756144,1), (231066455,22042002872369,1),
  (233720015,8801416788644,1), (236473020,23575090324108,0), (237394175,21510632457794,1), (238006535,6814237019069,0),
  (241371900,8551137780508,1), (242599235,10089808067819,0), (242902800,3856152610633,1), (244844555,6646818943244,1),
  (245862540,20001078357583,1), (245967215,17536272918644,1), (248005800,13428099119758,0), (248924340,10611108017833,0),
  (249437255,9922389991994,0), (251169660,3725129768683,1), (252700560,24252041674183,1), (253417595,2672459404094,1),
  (255764975,9391019577419,0), (256374720,12984077266483,0), (257091755,15381675073244,1), (257908235,21008378230319,0),
  (258211800,7350095062633,1), (259436520,3594106926733,0), (260967420,24121018832233,0), (261579780,22243024764283,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_4 : {xs : List Point // Path 25221897075375 (202793220,755278684483,0) xs} :=
  ⟨arc11_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_4_ok : Path 25221897075375 (202793220,755278684483,0) arc11_4 := checkedArc11_4.property

private def arc11_5 : List Point := [
  (263215355,19749103138244,0), (264335400,13792051458508,1), (266478660,7219072220683,0), (266481275,17034018691169,0),
  (267399815,7600374070769,1), (267703380,3463084084783,0), (269540460,23050998956308,1), (272911055,1442300499119,1),
  (275051700,6149052344758,1), (276279035,8888765349944,1), (276381095,19050314647844,0), (278011440,22293978091708,1),
  (278116115,15243373184519,0), (278524355,5445776225369,0), (279340835,11072479382444,1), (279647015,16335230200769,1),
  (281073240,12904007751958,0), (281175300,12591008740633,0), (281790275,2730691778294,1), (283318560,6018029502808,1),
  (284747400,1636043344258,1), (284849460,1323044332933,0), (286074180,22788953272408,1), (286995335,16531764463694,0),
  (287809200,17467970079883,1), (288220055,12360870661619,0), (289240655,13088775339119,1), (289444775,8189976859544,1),
  (290057135,18715478496194,1), (291585420,5887006660858,0), (291690095,4746987734969,1), (292506575,10373690892044,0),
  (293116320,1192021490983,0), (294751895,6930701767469,1), (294953400,20779936362508,1), (298936355,20003869775369,0),
  (299344595,10206272816219,0), (299852280,5755983818908,0), (301383180,1060998649033,1), (301689360,122001615058,0),
  (301998155,22187583807869,1), (302304335,2228437550819,1), (305366135,4412151583319,0), (305468195,14573700881219,0),
  (307710900,6876957022258,0), (309142355,2061019474994,1), (310877375,23475975087044,0), (311691240,19891892655958,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_5 : {xs : List Point // Path 25221897075375 (261579780,22243024764283,0) xs} :=
  ⟨arc11_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_5_ok : Path 25221897075375 (261579780,22243024764283,0) arc11_5 := checkedArc11_5.property

private def arc11_6 : List Point := [
  (311795915,14042330466644,1), (312204155,4244733507494,0), (313018020,15822905508733,0), (313222140,15196907486083,0),
  (315265955,6428447539994,1), (316998360,3615944067058,0), (318529260,24142855972558,1), (319958100,19760869814008,0),
  (320777195,270373968344,1), (321899855,11159827943744,1), (323121960,10057900462933,0), (323838995,2454088000844,0),
  (325265220,3484921225108,0), (327104915,24960900629144,0), (327513155,15163303669994,0), (328327020,19316847960733,0),
  (329857920,14621862790858,0), (330574955,17347017702494,1), (331493495,7913373082094,0), (331592940,9300879598333,1),
  (331697615,3014574602519,1), (332001180,8048883553033,0), (333024395,9005230098344,1), (333840875,14631933255419,1),
  (335062980,23880810288658,1), (335677955,20986541089994,0), (336185640,20437821164083,1), (336593880,19185825118783,1),
  (339961860,8856857745058,1), (341495375,20091218336669,1), (350068415,16116858797519,0), (350371980,2152855665283,1),
  (353538455,8502975870869,0), (353637900,17358784378258,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_6 : {xs : List Point // Path 25221897075375 (311691240,19891892655958,1) xs} :=
  ⟨arc11_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_6_ok : Path 25221897075375 (311691240,19891892655958,1) arc11_6 := checkedArc11_6.property

private def cycle11 : Orbit := (25221897075375, 17358784378258, (arc11_0 ++ (arc11_1 ++ (arc11_2 ++ (arc11_3 ++ (arc11_4 ++ (arc11_5 ++ arc11_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle11_ok : OrbitValid cycle11 :=
  ⟨by decide, by decide, (joinPath arc11_0_ok (joinPath arc11_1_ok (joinPath arc11_2_ok (joinPath arc11_3_ok (joinPath arc11_4_ok (joinPath arc11_5_ok arc11_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc12_0 : List Point := [
  (2041200,13993829276078,1), (2962355,25137013090879,0), (10616855,38239297285879,0), (14288400,14648943485828,1),
  (18271355,9305086355254,1), (18370800,855149847203,0), (20412000,14976500590703,0), (25004700,4713044637953,1),
  (25925855,22407370550254,1), (26025300,11773720009703,0), (26535600,15304057695578,1), (28066500,25895070753203,1),
  (29597400,36486083810828,0), (32659200,15631614800453,1), (33580355,35509654745254,0), (41234855,6575443814629,1),
  (41334300,33610860334703,0), (48889355,19677728009629,1), (51030000,16614286115078,1), (55622700,6350830162328,1),
  (56543855,32780012204629,0), (56643300,13411505534078,0), (63277200,17269400324828,0), (64198355,3845801274004,0),
  (71852855,16948085469004,1), (71952300,35248645859078,1), (72462600,38778983544953,1), (79507355,30050369664004,0),
  (79606800,4130720895953,0), (87161855,1116158733379,1), (89302500,29170641801953,0), (93895200,18907185849203,0),
  (94816355,14218442928379,1), (101549700,29825756011703,1), (102470855,27320727123379,1), (103080600,40416769069328,0),
  (104611500,8971287001328,1), (107163000,26622975430703,0), (110125355,40423011318379,1), (110224800,5768506420328,0),
  (110735100,9298844106203,0), (114817500,37541545593203,1), (117779855,11488800387754,0), (117879300,16687076582828,0),
  (122472000,6423620630078,0), (125533800,27605646745328,0), (126044100,31135984431203,0), (127575000,41726997488828,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_0 : {xs : List Point // Path 42036495125625 (0,41908973658203,0) xs} :=
  ⟨arc12_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_0_ok : Path 42036495125625 (0,41908973658203,0) arc12_0 := checkedArc12_0.property

private def arc12_1 : List Point := [
  (133088855,37693368777754,1), (133188300,38524216907828,1), (133698600,18059468078,1), (135229500,10609072525703,1),
  (136760400,21200085583328,0), (137781000,28260760955078,1), (139822200,345616572953,0), (140743355,8759157847129,1),
  (142884000,21527642688203,1), (147476700,11264186735453,1), (148397855,21861442042129,1), (148497300,18324862107203,0),
  (150538500,32446212850703,1), (152069400,1000730782703,1), (156052355,34963726237129,1), (159723900,11919300945203,1),
  (160744500,18979976316953,1), (162785700,33101327060453,1), (163706855,6029515306504,0), (163806300,40162002432203,0),
  (171361355,19131799501504,0), (176053500,40817116641953,0), (179015855,32234083696504,0), (179625600,23492985317453,1),
  (186670355,3299872765879,1), (186769800,30881217794078,1), (187280100,34411555479953,1), (190341900,13557086469578,1),
  (193403700,34739112584828,0), (194324855,16402156960879,0), (194424300,41799787956578,0), (196465500,13884643574453,1),
  (197996400,24475656632078,1), (199017000,31536332003828,1), (201979355,29504441155879,1), (205650900,35394226794578,0),
  (209633855,570230225254,0), (214326000,11336977203203,1), (216367200,25458327946703,1), (217288355,13672514420254,1),
  (217898100,36049341004328,0), (221980500,22255547365703,0), (224021700,36376898109203,1), (224942855,26774798615254,1),
  (232597355,39877082810254,1), (233207100,15849986203703,0), (239330700,16177543308578,0), (240251855,10942871879629,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_1 : {xs : List Point // Path 42036495125625 (127575000,41726997488828,0) xs} :=
  ⟨arc12_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_1_ok : Path 42036495125625 (127575000,41726997488828,0) arc12_1 := checkedArc12_1.property

private def arc12_2 : List Point := [
  (240861600,26768556366203,1), (247906355,24045156074629,1), (248005800,34156788842828,0), (252598500,23893332890078,0),
  (255560855,37147440269629,0), (255660300,3038863879703,0), (257701500,17160214623203,1), (259232400,27751227680828,0),
  (263215355,8213229339004,0), (266886900,38669797843328,1), (267907500,3693978089453,1), (269948700,17815328832953,0),
  (270869855,21315513534004,0), (270969300,24876004204703,0), (271479600,28406341890578,1), (273010500,38997354948203,0),
  (275562000,14612548251953,1), (278524355,34417797729004,1), (286178855,5483586798379,0), (290871000,36449688576953,1),
  (292912200,8534544194828,1), (293833355,18585870993379,1), (295974000,29716570310078,1), (301487855,31688155188379,0),
  (301587300,26513789729078,0), (303628500,40635140472578,1), (316796855,15856228452754,0), (317406600,9844772614328,1),
  (324451355,28958512647754,0), (331184700,21090899881703,1), (332105855,24301717129,0), (339760355,13126585912129,1),
  (341901000,11155001033828,1), (344452500,28806689463203,1), (347414855,26228870107129,1), (347514300,7952220452828,1),
  (355069355,39331154302129,1), (357210000,32992141358828,1), (362723855,10396943371504,0), (363333600,33319698463703,1),
  (370378355,23499227566504,0), (370988100,2201773500578,1), (377111700,2529330605453,0), (378032855,36601511761504,0),
  (385687355,7667300830879,1), (390379500,10245120186953,0), (393341855,20769585025879,1), (393441300,31427146302203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_2 : {xs : List Point // Path 42036495125625 (240251855,10942871879629,0) xs} :=
  ⟨arc12_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_2_ok : Path 42036495125625 (240251855,10942871879629,0) arc12_2 := checkedArc12_2.property

private def arc12_3 : List Point := [
  (400996355,33871869220879,0), (401095800,309221339078,1), (403137000,14430572082578,0), (404667900,25021585140203,0),
  (405688500,32082260511953,1), (408650855,4937658290254,0), (416305355,18039942485254,0), (416404800,22146361664078,1),
  (419976900,4822230339578,0), (423038700,26004256454828,0), (423959855,31142226680254,1), (428652000,22801475873828,0),
  (431614355,2208015749629,1), (431713800,1947006863453,1), (432224100,5477344549328,0), (436306500,33720046036328,1),
  (438347700,5804901654203,0), (439268855,15310299944629,1), (443961000,2602121073203,1), (446923355,28412584139629,0),
  (449064000,37905497931953,1), (454577855,41514868334629,0), (454677300,34702717350953,1), (459270000,24439261398203,1),
  (461311200,38560612141703,1), (464373000,17706143131328,1), (466924500,35357831560703,0), (469886855,25682941599004,0),
  (469986300,14503362550328,0), (470496600,18033700236203,0), (473558400,39215726351453,1), (476620200,18361257341078,0),
  (477541355,38785225794004,0), (481212900,8097801388328,1), (482233500,15158476760078,1), (484274700,29279827503578,0),
  (485195855,9851014863379,1), (485295300,36340502875328,1), (492850355,22953299058379,0), (496521900,29934941713328,1),
  (497542500,36995617085078,1), (500504855,36055583253379,0), (501114600,19671485760578,0), (504176400,40853511875828,0),
  (508159355,7121372322754,1), (508258800,27059718237203,1), (508769100,30590055923078,0), (511830900,9735586912703,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_3 : {xs : List Point // Path 42036495125625 (393441300,31427146302203,1) xs} :=
  ⟨arc12_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_3_ok : Path 42036495125625 (393441300,31427146302203,1) arc12_3 := checkedArc12_3.property

private def arc12_4 : List Point := [
  (515813855,20223656517754,1), (519485400,20654157075203,0), (523468355,33325940712754,1), (523567800,6860363436578,0),
  (525609000,20981714180078,0), (527139900,31572727237703,1), (530201700,10718258227328,1), (531122855,4391729782129,0),
  (538876800,28697503761578,0), (539387100,32227841447453,1), (543469500,18434047808828,1), (546431855,30596298172129,1),
  (554086355,1662087241504,0), (556227000,22619499704453,0), (561740855,14764371436504,0), (562350600,22947056809328,1),
  (563881500,33538069866953,1), (565412400,2092587798953,0), (569395355,27866655631504,1), (571536000,2420144903828,1),
  (573066900,13011157961453,0), (574087500,20071833333203,0), (577049855,40968939826504,0), (584704355,12034728895879,1),
  (585314100,13666272171203,0), (588375900,34848298286453,0), (589396500,41908973658203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_4 : {xs : List Point // Path 42036495125625 (511830900,9735586912703,1) xs} :=
  ⟨arc12_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_4_ok : Path 42036495125625 (511830900,9735586912703,1) arc12_4 := checkedArc12_4.property

private def cycle12 : Orbit := (42036495125625, 41908973658203, (arc12_0 ++ (arc12_1 ++ (arc12_2 ++ (arc12_3 ++ arc12_4)))))

set_option maxRecDepth 4096 in
private lemma cycle12_ok : OrbitValid cycle12 :=
  ⟨by decide, by decide, (joinPath arc12_0_ok (joinPath arc12_1_ok (joinPath arc12_2_ok (joinPath arc12_3_ok arc12_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc13_0 : List Point := [
  (3061800,43901084501206,1), (13608000,19422023481331,0), (14018855,15344039744783,0), (15309000,24340046110081,0),
  (15649200,25323650635831,1), (17690400,31225277790331,0), (20822855,40172121725408,1), (25925855,17565082222283,1),
  (34430855,34857484368533,0), (36131855,27321804534158,1), (41234855,4714765031033,0), (44226000,52975629480706,0),
  (49739855,22007167177283,1), (50349600,15709709626081,1), (51440855,14471487342908,0), (56133000,32430986563831,0),
  (58514400,39316218244081,0), (61646855,24228209654783,1), (64638000,2050298389456,0), (65048855,9156849986033,0),
  (68720400,13853552698456,0), (70151855,41520611801033,1), (75254855,18913572297908,1), (79606800,45328897522456,0),
  (87161855,21134614775408,1), (95666855,38427016921658,0), (100769855,15819977418533,1), (102400200,1288798111456,0),
  (112676855,18041019896033,1), (116078855,2969660227283,1), (116688600,42600188192956,1), (121181855,35333422042283,1),
  (122472000,4350663812581,1), (122812200,5334268338331,0), (124853400,11235895492831,1), (130636800,27957172430581,1),
  (130977000,28940776956331,1), (133088855,37554464519783,1), (136490855,22483104851033,0), (141593855,54846866666033,0),
  (143294855,47311186831658,0), (156492000,47740315069456,0), (166357800,21294044998081,1), (167108855,51753271786658,0),
  (168739200,28179276678331,0), (170780400,34080903832831,1), (172211855,29146232283533,0), (178605000,1733006606956,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_0 : {xs : List Point // Path 54970801318125 (0,35048643769456,0) xs} :=
  ⟨arc13_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_0_ok : Path 54970801318125 (0,35048643769456,0) arc13_0 := checkedArc13_0.property

private def arc13_1 : List Point := [
  (178945200,2716611132706,1), (186769800,25339515224956,1), (187110000,26323119750706,0), (187520855,16295915092283,1),
  (189151200,32224746905206,1), (194324855,41123997072908,0), (209633855,28273679881658,0), (213035855,13202320212908,1),
  (214326000,50040680492581,0), (216707400,1955110854706,0), (228344855,352003021658,0), (230045855,47787124505408,0),
  (232696800,48184523564956,0), (235078200,98953927081,1), (235148855,25180085002283,1), (239160600,11902208236081,0),
  (240251855,2573045499158,1), (243653855,42472487148533,1), (255560855,44693529626033,1), (267737400,39554187080956,1),
  (269168855,39378892269158,0), (273520800,1304662700581,0), (275562000,7206289855081,1), (275902200,8189894380831,1),
  (275972855,9236172931658,1), (281075855,41599934746658,0), (283046400,28845589421581,0), (284477855,26528575077908,0),
  (288829800,45566866359331,1), (290871000,51468493513831,0), (294683855,36285297389783,0), (299786855,13678257886658,0),
  (301417200,26989432493956,0), (301487855,6142578052283,0), (304889855,46042019701658,0), (309992855,23434980198533,1),
  (311283000,543162422581,1), (315095855,827940695408,1), (319447800,24149671040581,0), (319788000,25133275566331,1),
  (327002855,3048983172908,1), (329653800,53657806813081,0), (330404855,42948424822283,1), (335507855,20341385319158,1),
  (336117600,17375491484206,0), (340610855,52705147134158,1), (345713855,30098107631033,1), (346323600,46883627256706,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_1 : {xs : List Point // Path 54970801318125 (178605000,1733006606956,0) xs} :=
  ⟨arc13_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_1_ok : Path 54970801318125 (178605000,1733006606956,0) arc13_1 := checkedArc13_1.property

private def arc13_2 : List Point := [
  (347414855,22562427796658,0), (355509000,18470148133831,0), (355919855,39854829942908,1), (371838600,10712364051706,0),
  (377622000,27433640989456,0), (381434855,36761235063533,0), (382044600,40220499824206,1), (386537855,14154195560408,1),
  (387828000,1970975443831,1), (390209400,8856207124081,1), (391640855,46517957375408,0), (395992800,25577484061831,1),
  (401846855,1303878369158,1), (403547855,48738999852908,0), (406949855,33667640184158,0), (408580200,7000050196456,0),
  (408650855,26131960349783,0), (410621400,12901677350956,1), (417155855,43424362496033,1), (423889200,51262253855206,0),
  (431713800,18914356629331,1), (436136400,31701215464081,0), (437567855,7967005801658,0), (442670855,40330767616658,1),
  (443961000,54324119556331,0), (452466000,23943431381956,0), (454577855,42551810094158,0), (462672000,53451567154456,0),
  (464713200,4382392990831,0), (464783855,52308532406033,0), (468185855,37237172737283,0), (483494855,24386855546033,0),
  (484785000,7444258691956,1), (485125200,8427863217706,0), (487846800,16296699423706,0), (489888000,22198326578206,1),
  (490228200,23181931103956,0), (490298855,49214937526658,1), (495401855,26607898023533,0), (500434200,52690066876456,1),
  (509009855,21293260666658,1), (510640200,27227401330831,0), (510710855,13757580832283,0), (518464800,49850305423081,0),
  (519215855,31049982978533,1), (524318855,8442943475408,0), (531052200,31272871557706,0), (534524855,18199665787283,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_2 : {xs : List Point // Path 54970801318125 (346323600,46883627256706,0) xs} :=
  ⟨arc13_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_2_ok : Path 54970801318125 (346323600,46883627256706,0) arc13_2 := checkedArc13_2.property

private def arc13_3 : List Point := [
  (538876800,53895775649956,0), (539627855,50563427602283,0), (541328855,43027747767908,0), (543299400,11711833166581,1),
  (545340600,17613460321081,0), (549833855,5349348596033,0), (551124000,34334737258831,1), (554936855,37713110411033,1),
  (556637855,30177430576658,1), (560649600,6904862661706,0), (565142855,47469832722908,0), (570245855,24862793219783,0),
  (571946855,17327113385408,0), (582152855,27083835697283,0), (589226400,34556841506581,0), (595760855,21769198340408,1),
  (600863855,54132960155408,1), (605966855,31525920652283,1), (607257000,31717080053206,0), (615421800,352787353081,0),
  (621275855,18675603461033,0), (622976855,11139923626658,0), (626988600,33795341228581,0), (631071000,45598595537581,0),
  (631481855,28432325772908,1), (632772000,50516618166331,1), (633112200,51500222692081,1), (638285855,53260407753533,1),
  (640936800,19152325466206,1), (651142800,48660461238706,0), (651893855,47945770396658,0), (653594855,40410090562283,0),
  (657606600,12378145909831,1), (661348800,23197795693081,1), (663730200,30083027373331,1), (665771400,35984654527831,1),
  (682101000,28226870445706,0), (682511855,22245136014158,0), (683802000,33144893074456,0), (684212855,14709456179783,1),
  (689315855,47073217994783,1), (703533600,35223154249831,0), (707275800,46042804033081,1), (709317000,51944431187581,0),
  (723335855,6301223943533,1), (723945600,39268624476706,1), (725036855,53736345427283,1), (728438855,38664985758533,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_3 : {xs : List Point // Path 54970801318125 (534524855,18199665787283,0) xs} :=
  ⟨arc13_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_3_ok : Path 54970801318125 (534524855,18199665787283,0) arc13_3 := checkedArc13_3.property

private def arc13_4 : List Point := [
  (734151600,13805958931081,0), (738234000,25609213240081,1), (740275200,31510840394581,0), (748440000,146547694456,1),
  (748850855,3207629064158,1), (750141000,5064570323206,1), (752522400,11949802003456,1), (755654855,28035711044783,1),
  (767831400,1241204344081,0), (769262855,22721073687908,0), (770963855,15185393853533,0), (773955000,18946085807581,0),
  (776066855,47549155668533,0), (779468855,32477795999783,0), (784571855,9870756496658,1), (794367000,22991556034456,1),
  (796478855,12091798974158,0), (799880855,51991240623533,0), (808655400,9332144797831,1), (815189855,39140923432283,0),
  (818861400,38840280570331,1), (821993855,8998204094783,0), (825395855,48897645744158,0), (829067400,13377615024706,1),
  (830498855,26290606241033,0), (840704855,36047328552908,1), (850910855,45804050864783,0), (852611855,38268371030408,0),
  (860365800,48898430075581,0), (864788400,6714487592206,1), (866219855,32953733673533,0), (866829600,12616114746706,0),
  (871322855,10346694170408,0), (872613000,29337391684456,0), (874994400,36222623364706,0), (880777800,52943900302456,0),
  (881118000,53927504828206,0), (891324000,28464839282581,1), (901189800,2018569211206,0), (903641855,32081181271658,0),
  (906633000,17756241623206,0), (917249855,26766543914783,1), (918540000,52182400024456,1), (918880200,53166004550206,1),
  (922962600,9998457541081,0), (924053855,51594625895408,0), (928746000,26719734478831,0), (932558855,13916226723533,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_4 : {xs : List Point // Path 54970801318125 (728438855,38664985758533,0) xs} :=
  ⟨arc13_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_4_ok : Path 54970801318125 (728438855,38664985758533,0) arc13_4 := checkedArc13_4.property

private def arc13_5 : List Point := [
  (936910800,50326243096831,0), (937251000,51309847622581,1), (937661855,46279988538533,0), (942764855,23672949035408,1),
  (952970855,33429671347283,1), (954671855,25893991512908,0), (967528800,28909047778081,1), (973382855,52943115971033,1),
  (978485855,30336076467908,0), (979095600,7380800335456,1), (980186855,22800396633533,1), (982837800,18200450118706,0),
  (990392855,32557118945408,0), (993794855,17485759276658,0), (1000598855,42313841257283,1), (1003590000,23229524871331,1),
  (1005291000,28147547500081,0), (1023661800,26291390572456,0), (1024412855,46755926212283,1), (1025703000,32193017726956,0),
  (1026043200,33176622252706,1), (1034618855,1541847206033,0), (1035909000,6730352181331,0), (1036249200,7713956707081,1),
  (1039721855,33905609021033,1), (1044824855,11298569517908,0), (1049927855,43662331332908,1), (1051558200,51976160365831,1),
  (1053599400,2906986202206,0), (1055030855,21055291829783,0), (1055640600,8808613356706,1), (1059723000,20611867665706,1),
  (1060133855,53419053644783,1), (1061764200,26513494820206,1), (1065236855,30812014141658,1), (1066937855,23276334307283,1),
  (1069929000,50120003438206,0), (1071630000,67224748831,1), (1079794800,23673733366831,0), (1085648855,50325458765408,0),
  (1086258600,42362219356081,0), (1092382200,5096299501456,1), (1094423400,10997926655956,1), (1096464600,16899553810456,1),
  (1097555855,52546501242908,0), (1104629400,40506062428456,0), (1112864855,39696184051658,0), (1115856000,17994210460081,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_5 : {xs : List Point // Path 54970801318125 (932558855,13916226723533,1) xs} :=
  ⟨arc13_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_5_ok : Path 54970801318125 (932558855,13916226723533,1) arc13_5 := checkedArc13_5.property

private def arc13_6 : List Point := [
  (1117967855,17089144548533,1), (1126472855,34381546694783,1), (1127763000,52420368861331,1), (1131575855,11774507191658,0),
  (1132185600,10236426377956,0), (1137969000,26957703315706,1), (1140350400,33842934995956,1), (1146133800,50564211933706,0),
  (1152597600,14281896604831,1), (1153688855,23752271981033,0), (1158791855,1145232477908,0), (1160762400,37888405222831,0),
  (1162803600,43790032377331,0), (1166545800,54609682160581,1), (1167296855,18437634624158,1), (1168927200,6524112522706,0),
  (1173009600,18327366831706,0), (1174100855,43265716604783,1), (1176751800,29147016614956,1), (1177502855,28194356936033,0),
  (1178793000,35048643769456,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_6 : {xs : List Point // Path 54970801318125 (1115856000,17994210460081,0) xs} :=
  ⟨arc13_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_6_ok : Path 54970801318125 (1115856000,17994210460081,0) arc13_6 := checkedArc13_6.property

private def cycle13 : Orbit := (54970801318125, 35048643769456, (arc13_0 ++ (arc13_1 ++ (arc13_2 ++ (arc13_3 ++ (arc13_4 ++ (arc13_5 ++ arc13_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle13_ok : OrbitValid cycle13 :=
  ⟨by decide, by decide, (joinPath arc13_0_ok (joinPath arc13_1_ok (joinPath arc13_2_ok (joinPath arc13_3_ok (joinPath arc13_4_ok (joinPath arc13_5_ok arc13_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc14_0 : List Point := [
  (637655,49829549821988,1), (1166855,6358812887363,0), (1620455,71186812248488,0), (1771655,13393876798238,1),
  (2154600,63701435998891,1), (2414255,45681841131863,1), (2457000,77954887961641,0), (2867855,31107571922363,1),
  (3245855,45429770437988,0), (3250800,55818497935891,0), (3591000,12301929966016,1), (3855600,4923133290766,1),
  (3888455,77717734771613,0), (4115255,70430600166863,1), (4158000,19176585253516,0), (4498200,55062285854266,0),
  (4909055,44925629050238,1), (5135855,37638494445488,1), (5292000,32925895828516,0), (5405400,18420373171891,1),
  (5513855,51960692961113,1), (7214855,76709451996113,1), (7786800,31413471665266,0), (8348855,40273778972363,0),
  (8353800,38288126952766,1), (8651255,4090176642488,0), (9142655,14768807855738,1), (9482855,3838105948613,0),
  (10092600,1142072882641,1), (10206000,66038818796641,1), (11146055,3333964560863,0), (11907000,7260516088516,0),
  (11977655,3081893866988,1), (12393455,42656992805363,0), (13343400,35263278626266,0), (13527455,6221319781613,1),
  (13981055,71049319142738,0), (14931000,70392767145391,0), (15724800,48256377119641,1), (16022255,5465107699988,1),
  (16178400,69636555063766,1), (16329600,76763281045141,0), (16443000,62257758388516,0), (16475855,70293107061113,1),
  (16896600,4235667762016,1), (17577000,76007068963516,0), (18030600,17984978337016,1), (18517055,4708895618363,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_0 : {xs : List Point // Path 79402268570625 (0,21697292192266,0) xs} :=
  ⟨arc14_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_0_ok : Path 79402268570625 (0,21697292192266,0) arc14_0 := checkedArc14_0.property

private def arc14_1 : List Point := [
  (18630455,1065328315988,1), (19121855,11743959529238,1), (19240200,74998786188016,0), (19278000,17228766255391,1),
  (19731600,38608944199516,1), (20374200,9345828192391,1), (20714400,45231528793141,1), (20898455,7596250839113,1),
  (21616655,10987747447613,1), (22486055,35988577176488,1), (22869000,7833404029141,1), (23733455,75311605420988,0),
  (23776200,50593759917391,0), (24229800,71973937861516,1), (24451655,78703102029488,1), (24754055,42519499699613,1),
  (25094255,31588797792488,1), (25968600,34827883791391,1), (26114855,78198960641738,1), (26228255,74555393339363,1),
  (26492855,13118890586738,0), (26535600,41702539078891,0), (26611200,5564767784266,1), (27248855,41763287617988,0),
  (27518400,48325123672516,0), (27669600,55451849653891,1), (28236600,62326504941391,1), (28312200,26188733646766,0),
  (28496255,1684047291863,0), (28723055,73799181257738,0), (28917000,54695637572266,0), (28987655,12362678505113,1),
  (29106000,4052343621016,1), (29219400,68949089535016,0), (29630255,44650642838738,0), (30920400,10170786826891,0),
  (30991055,927835210238,0), (32054400,23920097401891,1), (32167800,9414574745266,1), (32465255,32963728849988,0),
  (32729855,50929494667988,0), (32956655,43642360063238,1), (33301800,23163885320266,0), (33372455,3815190430988,0),
  (33868800,30038540607766,0), (33906600,51670789245766,0), (34020000,37165266589141,1), (34619855,43138218675488,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_1 : {xs : List Point // Path 79402268570625 (18517055,4708895618363,1) xs} :=
  ⟨arc14_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_1_ok : Path 79402268570625 (18517055,4708895618363,1) arc14_1 := checkedArc14_1.property

private def arc14_2 : List Point := [
  (37001255,46025573896238,0), (38404800,5633514337141,0), (38588855,74417900233613,0), (39652200,4877302255516,0),
  (39992400,40763002856266,1), (40257000,33384206181016,0), (40630055,8833688790863,1), (40856855,1546554186113,0),
  (41234855,15868752701738,0), (41693400,61386968718766,0), (42331055,33582447825863,0), (42444455,29938880523488,1),
  (42935855,40617511736738,1), (43054200,46125233980516,1), (43465055,76549043372738,0), (43545600,9735391992016,0),
  (43848000,23988843954766,0), (44069855,4181838712988,1), (44112600,16610047279516,1), (44296655,76296972678863,0),
  (44372255,47400504953738,1), (45203855,47148434259863,1), (45813600,37234013142016,0), (47093855,39357158267363,1),
  (47698655,46392222178238,1), (48114455,6565052545988,0), (48341255,78680186511863,0), (48568055,71393051907113,0),
  (48832655,9956549154488,1), (49177800,56849696229016,1), (49475255,42244513488113,1), (50349600,12828986871391,1),
  (50425200,56093484147391,0), (51062855,70636839825488,1), (51332400,19451571465016,1), (51597000,12072774789766,0),
  (51743255,48775436011238,0), (52050600,33452952733891,1), (52083455,37844734104113,0), (52126200,76717450009891,0),
  (52196855,34201166801738,0), (52310255,30557599499363,0), (52731000,25822085364766,1), (53298000,32696740652266,1),
  (53708855,12087692293613,1), (54351455,44375656627238,1), (54842855,55054287840488,0), (55069655,47767153235738,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_2 : {xs : List Point // Path 79402268570625 (34619855,43138218675488,0) xs} :=
  ⟨arc14_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_2_ok : Path 79402268570625 (34619855,43138218675488,0) arc14_2 := checkedArc14_2.property

private def arc14_3 : List Point := [
  (55868400,74448813765016,1), (56203655,11331480211988,0), (56543855,400778304863,0), (56889000,23301378426016,1),
  (57073055,36332309940863,0), (57834000,8291714381641,0), (58433855,72011770882988,0), (59421600,43421202900766,0),
  (59454455,39219665161613,1), (59535000,28915680244141,1), (60475055,6427559440238,0), (61306655,6175488746363,0),
  (61949255,38463453079988,0), (62218800,56162230700266,0), (62332200,41656708043641,0), (62780855,38211382386113,1),
  (62937000,70163611969141,0), (63423455,70499346719738,0), (63466200,55406018618641,1), (63919800,76786196562766,1),
  (64217255,44994375603113,0), (64444055,37707240998363,1), (64524600,25890831917641,0), (64638000,11385309261016,0),
  (64827000,40144283880391,1), (65048855,44742304909238,1), (66225600,46514797780141,0), (67662000,74517560317891,0),
  (67775400,60012037661266,1), (68450855,14837554408613,0), (70151855,39586313443613,0), (70270200,58499613498016,0),
  (70340855,7046278416113,0), (71404200,72248924073016,0), (72198000,50112534047266,0), (72311400,35607011390641,0),
  (72576000,28228214715391,0), (73062455,78405200300363,0), (74163600,63357703234516,0), (74466000,77611155197266,1),
  (75217055,9177421555238,1), (75330455,5533854252863,1), (75411000,62601491152891,1), (75557255,77648988218738,1),
  (75600000,11958197201641,1), (75713400,76854943115641,0), (75864600,4579400526391,1), (76577855,44856882497363,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_3 : {xs : List Point // Path 79402268570625 (55069655,47767153235738,1) xs} :=
  ⟨arc14_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_3_ok : Path 79402268570625 (55069655,47767153235738,1) arc14_3 := checkedArc14_3.property

private def arc14_4 : List Point := [
  (77112000,3823188444766,0), (77522855,40961244501113,0), (77641200,68467863664891,0), (78165455,73249208834738,1),
  (78548400,31825950982516,0), (79186055,40457103113363,1), (79266600,45827332251391,0), (79790855,47492167024238,0),
  (79795800,31069738900891,1), (80017655,40205032419488,0), (80703000,73830094789141,0), (80924855,11056494000488,1),
  (81151655,3769359395738,1), (81648000,58820430744766,0), (82814855,3265218007988,0), (84289055,35301111647738,1),
  (84553655,53266877465738,1), (84785400,28044890574391,0), (85196255,6152573228738,0), (85423055,78267707194613,1),
  (86027855,5900502534863,0), (86032800,27288678492766,1), (86940000,70049034381016,1), (87280200,26532466411141,0),
  (87804455,1752793844738,0), (88031255,73867927810613,0), (88452000,61914025624141,1), (89429855,55398020604863,1),
  (90526055,73111715728988,1), (90682200,67780398136141,1), (91319855,47606744612363,1), (91476000,45644008110391,1),
  (91589400,31138485453766,1), (91740600,38265211435141,1), (91924655,54641808523238,0), (92264855,43711106616113,1),
  (92491655,36423972011363,1), (92836800,30382273372141,1), (92907455,75999070949738,0), (93441600,58889177297641,0),
  (93625655,79390567558238,1), (94084200,29626061290516,1), (94424400,65511761891266,0), (95671800,64755549809641,0),
  (95893655,6519221510738,1), (96125400,6733459183141,0), (96422855,42450753146738,0), (97027655,49485817057613,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_4 : {xs : List Point // Path 79402268570625 (76577855,44856882497363,1) xs} :=
  ⟨arc14_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_4_ok : Path 79402268570625 (76577855,44856882497363,1) arc14_4 := checkedArc14_4.property

private def arc14_5 : List Point := [
  (97556855,6015080122988,0), (99225000,33727938945391,1), (99414000,62486913564766,0), (99527400,47981390908141,0),
  (100661400,61730701483141,1), (101908800,60974489401516,0), (102433055,8146223262113,1), (102627000,74975870670391,0),
  (103609800,2196186693391,0), (104398655,50860748115113,0), (104781600,37577745906391,0), (105462000,29946878537266,1),
  (107163000,50570844399766,0), (107233655,39173834126363,0), (107649455,78748933064738,0), (108783455,42313260040988,1),
  (109620000,27426171598516,1), (109846800,77817394855891,1), (109960200,63311872199266,1), (110030855,2234019714863,1),
  (110144255,77992720983113,1), (110867400,26669959516891,1), (111018600,33796685498266,0), (111051455,48844182564113,1),
  (111278255,41557047959363,0), (111547800,19039092147766,1), (112152600,47545996073266,1), (112455000,61799448036016,0),
  (112903655,15800006148863,1), (113243855,4869304241738,0), (113546255,48087970482488,1), (114496200,38906845928641,1),
  (114604655,40548765183863,1), (114907055,4365162853988,1), (114949800,60287023872766,0), (115403400,2264933246266,1),
  (115554600,9391659227641,1), (115738655,4113092160113,0), (116645855,54366822311738,0), (116650800,1508721164641,1),
  (116872655,47079687706988,0), (117742055,72080517435863,1), (117898200,752509083016,1), (118989455,32001277109738,0),
  (119485800,35881997602141,1), (119783255,6496305993113,1), (119939400,57262175546266,1), (120123455,74967872656613,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_5 : {xs : List Point // Path 79402268570625 (97027655,49485817057613,1) xs} :=
  ⟨arc14_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_5_ok : Path 79402268570625 (97027655,49485817057613,1) arc14_5 := checkedArc14_5.property

private def arc14_6 : List Point := [
  (120204000,49883378871016,1), (120236855,71324305354238,0), (120841655,78359369265113,1), (121144055,42175766935238,1),
  (121753800,63380618752141,1), (122094000,19864050782266,0), (122504855,77855227877363,1), (122887800,77129929327141,1),
  (123001200,62624406670516,0), (123039000,4854386737891,1), (123109655,5488023217613,0), (123492600,26234564682016,1),
  (123606000,11729042025391,0), (123979055,30488852946488,0), (124583855,37523916857363,1), (124740000,25478352600391,1),
  (124886255,1340314527488,1), (125042400,39731804563141,0), (125496000,61111982507266,1), (126176400,53481115138141,0),
  (126511655,54985541287613,0), (126894600,67482496407016,0), (127154255,7871237050613,1), (127537200,38219380399891,0),
  (127607855,72699236411738,0), (127985855,7619166356738,0), (128331000,16082990374141,1), (128515055,43550697992738,0),
  (129124800,73348868919016,1), (129238200,58843346262391,0), (129649055,7115024968988,1), (129875855,79230158934863,0),
  (130032000,36706956236641,0), (130977000,21697292192266,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_6 : {xs : List Point // Path 79402268570625 (120123455,74967872656613,0) xs} :=
  ⟨arc14_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_6_ok : Path 79402268570625 (120123455,74967872656613,0) arc14_6 := checkedArc14_6.property

private def cycle14 : Orbit := (79402268570625, 21697292192266, (arc14_0 ++ (arc14_1 ++ (arc14_2 ++ (arc14_3 ++ (arc14_4 ++ (arc14_5 ++ arc14_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle14_ok : OrbitValid cycle14 :=
  ⟨by decide, by decide, (joinPath arc14_0_ok (joinPath arc14_1_ok (joinPath arc14_2_ok (joinPath arc14_3_ok (joinPath arc14_4_ok (joinPath arc14_5_ok arc14_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc15_0 : List Point := [
  (410855,54445482901577,1), (2111855,75069448764077,1), (4082400,28684877819314,0), (6123600,17547936253564,0),
  (6463800,15691779325939,0), (6804000,13835622398314,1), (7214855,57539077780952,1), (8164800,6410994687814,1),
  (8915855,78163043643452,1), (9865800,76532478620314,1), (10206000,74676321692689,0), (10616855,19384740935327,0),
  (11226600,69107850909814,1), (11566800,67251693982189,1), (11907000,65395537054564,1), (12317855,40008706797827,1),
  (13608000,56114752416439,0), (14018855,60632672660327,0), (15719855,1854369952202,0), (15989400,43121653923064,1),
  (17420855,22478335814702,1), (18030600,31984712357314,0), (18370800,30128555429689,1), (19121855,43102301677202,0),
  (20071800,20847770791564,1), (20822855,63726267539702,1), (21432600,13423143081064,0), (22113000,9710829225814,1),
  (22453200,7854672298189,1), (22523855,4947964831577,0), (22793400,5998515370564,0), (23473800,2286201515314,1),
  (23814000,430044587689,0), (24224855,25571930694077,1), (24494400,76119999303064,0), (25174800,72407685447814,1),
  (25515000,70551528520189,1), (25855200,68695371592564,0), (25925855,46195896556577,0), (26535600,64983057737314,1),
  (27216000,61270743882064,0), (27556200,59414586954439,1), (27626855,66819862419077,1), (28917000,51989959243939,1),
  (29327855,8041559710952,0), (29597400,48277645388689,1), (31028855,28665525573452,1), (31978800,35284546895314,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_0 : {xs : List Point // Path 79402268570625 (0,50958760950814,0) xs} :=
  ⟨arc15_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_0_ok : Path 79402268570625 (0,50958760950814,0) arc15_0 := checkedArc15_0.property

private def arc15_1 : List Point := [
  (32319000,33428389967689,0), (32659200,31572233040064,1), (32729855,49289491435952,1), (32999400,29716076112439,0),
  (33679800,26003762257189,0), (34020000,24147605329564,0), (34360200,22291448401939,0), (34430855,69913457298452,0),
  (34700400,20435291474314,0), (36131855,11135154590327,1), (36401400,11154506836189,0), (37832855,31759120452827,1),
  (38442600,17565270439,0), (39533855,52383086315327,1), (41164200,64570578420064,1), (41234855,73007052177827,0),
  (41504400,62714421492439,0), (41844600,60858264564814,1), (42184800,59002107637189,0), (42865200,55289793781939,0),
  (42935855,14228749469702,1), (43885800,49721322999064,0), (44226000,47865166071439,0), (44636855,34852715332202,0),
  (45246600,42296695288564,0), (45586800,40440538360939,1), (45927000,38584381433314,0), (46267200,36728224505689,0),
  (46337855,55476681194702,1), (46947600,33015910650439,1), (47628000,29303596795189,0), (48038855,76100647057202,1),
  (49739855,17322344349077,1), (51440855,37946310211577,1), (52390800,3317399808439,1), (52731000,1461242880814,0),
  (53141855,58570276074077,1), (53751600,75295040668564,0), (54091800,73438883740939,1), (54432000,71582726813314,1),
  (54772200,69726569885689,1), (54842855,79194241936577,1), (55452600,66014256030439,0), (56543855,20415939228452,0),
  (57834000,53021157537064,1), (58174200,51165000609439,1), (58244855,41039905090952,0), (59194800,45596529826564,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_1 : {xs : List Point // Path 79402268570625 (31978800,35284546895314,0) xs} :=
  ⟨arc15_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_1_ok : Path 79402268570625 (31978800,35284546895314,0) arc15_1 := checkedArc15_1.property

private def arc15_2 : List Point := [
  (59535000,43740372898939,0), (59945855,61663870953452,0), (61236000,34459588260814,0), (61576200,32603431333189,0),
  (61646855,2885568245327,1), (61916400,30747274405564,1), (62937000,25178803622689,1), (63277200,23322646695064,0),
  (63347855,23509534107827,1), (65048855,44133499970327,0), (65998800,8473391274064,1), (66339000,6617234346439,0),
  (66749855,64757465832827,0), (68380200,74882561351314,1), (68450855,5979163124702,0), (69741000,67457933640814,1),
  (70151855,26603128987202,0), (70761600,61889462857939,0), (71442000,58177149002689,0), (71852855,47227094849702,0),
  (73143000,48896364364564,1), (73553855,67851060712202,0), (75184200,37759422798814,1), (75254855,9072758004077,0),
  (75524400,35903265871189,0), (76545000,30334795088314,0), (76955855,29696723866577,1), (77225400,26622481233064,0),
  (77565600,24766324305439,0), (78246000,21054010450189,0), (78656855,50320689729077,1), (79606800,13629382739689,0),
  (79947000,11773225812064,0), (80357855,70944655591577,1), (81988200,636284246314,1), (82058855,12166352883452,1),
  (83759855,32790318745952,1), (84029400,68901611251189,1), (84709800,65189297395939,1), (85390200,61476983540689,0),
  (85460855,53414284608452,1), (87161855,74038250470952,0), (87431400,50340041974939,1), (88862855,15259947762827,1),
  (89132400,41059257336814,0), (89472600,39203100409189,1), (89812800,37346943481564,0), (90153000,35490786553939,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_2 : {xs : List Point // Path 79402268570625 (59194800,45596529826564,0) xs} :=
  ⟨arc15_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_2_ok : Path 79402268570625 (59194800,45596529826564,0) arc15_2 := checkedArc15_2.property

private def arc15_3 : List Point := [
  (90493200,33634629626314,0), (90563855,35883913625327,1), (91513800,28066158843439,0), (92264855,56507879487827,0),
  (92874600,20641531132939,0), (93214800,18785374205314,0), (93555000,16929217277689,0), (93895200,15073060350064,0),
  (93965855,77131845350327,1), (94575600,11360746494814,1), (94915800,9504589567189,0), (95256000,7648432639564,1),
  (95666855,18353542642202,0), (97367855,38977508504702,1), (98998200,66632975006314,0), (99068855,59601474367202,0),
  (100359000,59208347295814,0), (100699200,57352190368189,0), (100769855,823171659077,0), (101719800,51783719585314,1),
  (102470855,21447137521577,1), (104171855,42071103384077,0), (104781600,35078307236689,0), (105121800,33222150309064,1),
  (105462000,31365993381439,1), (105802200,29509836453814,1), (106482600,25797522598564,0), (107163000,22085208743314,0),
  (107573855,3916766538452,0), (107843400,18372894888064,1), (108864000,12804424105189,1), (109204200,10948267177564,0),
  (109274855,24540732400952,0), (109884600,7235953322314,0), (110565000,3523639467064,1), (110975855,45164698263452,1),
  (111245400,79213594182439,0), (112266000,73645123399564,0), (112606200,71788966471939,0), (112676855,65788664125952,1),
  (112946400,69932809544314,1), (113967000,64364338761439,1), (114377855,7010361417827,0), (114987600,58795867978564,0),
  (117028800,47658926412814,0), (117779855,48258293142827,1), (118049400,42090455629939,1), (119070000,36521984847064,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_3 : {xs : List Point // Path 79402268570625 (90153000,35490786553939,1) xs} :=
  ⟨arc15_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_3_ok : Path 79402268570625 (90153000,35490786553939,1) arc15_3 := checkedArc15_3.property

private def arc15_4 : List Point := [
  (119480855,68882259005327,0), (120430800,29097357136564,1), (121181855,10103956297202,1), (121451400,23528886353689,0),
  (121791600,21672729426064,0), (122882855,30727922159702,0), (123152400,14248101715564,1), (124513200,6823474005064,1),
  (124583855,51351888022202,0), (124853400,4967317077439,0), (125533800,1255003222189,1), (125874000,78801114865189,0),
  (126284855,71975853884702,0), (127985855,13197551176577,1), (128595600,63951859444189,1), (128935800,62095702516564,0),
  (129686855,33821517039077,1), (130977000,50958760950814,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_4 : {xs : List Point // Path 79402268570625 (119070000,36521984847064,0) xs} :=
  ⟨arc15_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_4_ok : Path 79402268570625 (119070000,36521984847064,0) arc15_4 := checkedArc15_4.property

private def cycle15 : Orbit := (79402268570625, 50958760950814, (arc15_0 ++ (arc15_1 ++ (arc15_2 ++ (arc15_3 ++ arc15_4)))))

set_option maxRecDepth 4096 in
private lemma cycle15_ok : OrbitValid cycle15 :=
  ⟨by decide, by decide, (joinPath arc15_0_ok (joinPath arc15_1_ok (joinPath arc15_2_ok (joinPath arc15_3_ok arc15_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc16_0 : List Point := [
  (5103000,13188134959892,0), (10616855,112139917740706,0), (15309000,81611174644892,0), (41234855,123058487903206,1),
  (45827555,49030582201456,0), (45927000,34661322946142,0), (51030000,68872842788642,0), (61236000,11186397096767,0),
  (66339000,45397916939267,0), (70321955,32543541256081,0), (81648000,21922991089892,0), (87161855,13326857770081,0),
  (91754555,65408437445206,1), (91854000,90346030774892,1), (107163000,66871104925517,0), (111656255,122949302201581,0),
  (116248955,48921396499831,1), (119920500,26290419154892,0), (120841655,101002976174956,1), (127575000,77607698918642,1),
  (134619755,5028744446581,0), (143805155,109191903796831,1), (148397855,35163998095081,0), (158193000,30657847219892,1),
  (160645055,89975220310831,0), (162175955,65299251743581,0), (173502000,7182921370517,0), (179015855,46082568257581,0),
  (180546755,21406599690331,1), (181156500,58500201134267,1), (189732155,125569759040581,1), (194324855,51541853338831,0),
  (196465500,35025275284892,1), (203510255,29595527312206,1), (206572055,106353075554581,0), (208102955,81677106987331,1),
  (219429000,62867629199267,1), (227083500,114184908963017,0), (231066455,89866034609206,0), (242392500,90709983113642,1),
  (244944000,107815743034892,0), (250047000,15917777500517,1), (252499055,122730930798331,0), (257701500,67235057264267,0),
  (258622655,24027056529331,1), (273010500,43760131414892,1), (275462555,4810373043331,1), (275562000,60865891336142,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_0 : {xs : List Point // Path 126109485376875 (0,105086100494267,0) xs} :=
  ⟨arc16_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_0_ok : Path 126109485376875 (0,105086100494267,0) arc16_0 := checkedArc16_0.property

private def arc16_1 : List Point := [
  (288319500,20285205565517,1), (290871000,37390965486767,0), (295364255,62351237799706,0), (304549655,40404911773081,1),
  (309142355,92486491448206,0), (311283000,48127559479892,1), (316796855,95216133988831,1), (321489000,116550599164892,0),
  (332105855,100675419070081,0), (336798000,93075673315517,1), (345883955,4701187341706,0), (359761500,120918027229892,0),
  (362723855,111593989232581,1), (364864500,29020061695517,1), (367416000,46125821616767,1), (368847455,12890114963581,1),
  (387828000,56862415609892,1), (391810955,21079042585456,1), (400996355,125242201935706,0), (403137000,33387489760517,1),
  (405688500,50493249681767,1), (408650855,1862359099456,1), (413243555,53943938774581,0), (413343000,101810529445517,0),
  (414774455,29267970207331,1), (428652000,78335603596142,0), (431614355,10051286721331,1), (433145255,111484803530956,1),
  (436306500,3543397983017,1), (437737955,37456897829206,0), (442330655,89538477504331,1), (446923355,15510571802581,1),
  (449064000,89072197589267,1), (451615500,106177957510517,1), (477541355,26429141965081,1), (483664955,53834753072956,1),
  (494991000,18647420041142,1), (500504855,34618069586956,1), (506628455,62023680694831,0), (517954500,46489773955517,0),
  (523468355,42806997208831,0), (524999255,18131028641581,1), (533263500,23014848106142,0), (548572500,125649407633642,0),
  (551024555,103077504505831,1), (556227000,50857202020517,1), (558778500,67962961941767,1), (571536000,27382276171142,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_1 : {xs : List Point // Path 126109485376875 (275562000,60865891336142,0) xs} :=
  ⟨arc16_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_1_ok : Path 126109485376875 (275562000,60865891336142,0) arc16_1 := checkedArc16_1.property

private def arc16_2 : List Point := [
  (574087500,44488036092392,0), (579190500,78699555934892,1), (580111655,12562557858706,0), (592358855,67373780074456,0),
  (593889755,42697811507206,1), (609808500,31749704236142,0), (625117500,8274778386767,0), (630631355,81021992777581,0),
  (632772000,59592058150517,1), (638285855,83751635318206,0), (640426500,110909337914267,0), (642878555,9723729616456,0),
  (648081000,36117132301142,0), (662780255,67264594372831,0), (665941500,29747966373017,1), (667372955,119346174047956,1),
  (686353500,40484560366142,1), (688805555,26101584860206,1), (694929155,53507195968081,1), (711769055,34290512482081,0),
  (713299955,9614543914831,0), (716971500,119644194044267,1), (719523000,10640468588642,1), (724626000,44851988431142,1),
  (734832000,113275028116142,1), (750141000,89800102266767,0), (754634255,100020304860331,1), (757795500,15007896653642,0),
  (763819655,78073978833706,1), (768412355,4046073131956,1), (770553000,100536696259892,1), (773104500,117642456181142,0),
  (776066855,6775715672581,1), (777597755,108209232482206,1), (788413500,94167530331767,0), (791375855,12235000753831,0),
  (801171000,53586844561142,0), (814339355,20423928375706,1), (837302855,28612855997581,1), (839443500,57954272626142,0),
  (854752500,34479346776767,0), (855673655,110829689321206,0), (862407000,85796626540517,1), (864958500,102902386461767,0),
  (869451755,14855457592831,0), (872513555,91613005835206,1), (880267500,79427460612392,0), (887922000,4635254999267,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_2 : {xs : List Point // Path 126109485376875 (571536000,27382276171142,0) xs} :=
  ⟨arc16_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_2_ok : Path 126109485376875 (571536000,27382276171142,0) arc16_2 := checkedArc16_2.property

private def arc16_3 : List Point := [
  (895477055,99801933457081,0), (895576500,55952534763017,1), (901600655,1098059188081,1), (903231000,107269814526767,0),
  (906193355,53179638863206,0), (915988500,66689128756142,0), (924564155,9286986809956,1), (931297500,43214202906767,0),
  (936811355,64098209025706,1), (946606500,19739277057392,0), (952120355,69557494106956,0), (961915500,122373836584892,0),
  (964367555,124368716322706,1), (964467000,13370111129267,1), (969570000,47581630971767,1), (977224500,98898910735517,0),
  (979776000,116004670656767,1), (982738355,80476064269456,0), (984269255,55800095702206,1), (993454655,33853769675581,1),
  (1005701855,88664991891331,1), (1007842500,51949059036767,1), (1010294555,14637086189581,0), (1015497000,103266338800517,1),
  (1030806000,79791412951142,0), (1038460500,4999207338017,1), (1041012000,22104967259267,0), (1048666500,73422247023017,1),
  (1051628855,105042847135081,0), (1056221555,31014941433331,0), (1056321000,124739526786767,1), (1066937855,110502132216331,0),
  (1071630000,101264600937392,1), (1076733000,9366635403017,0), (1079185055,39203869055206,0), (1085308655,66609480163081,0),
  (1102148555,47392796677081,0), (1109902500,105632029002392,1), (1115005500,13734063468017,0), (1122660000,65051343231767,1),
  (1125112055,55581724298956,0), (1126642955,30905755731706,1), (1131235655,82987335406831,0), (1135828355,8959429705081,0),
  (1137969000,41576417382392,1), (1143482855,11689072245706,0), (1149606455,39094683353581,1), (1154199155,91176263028706,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_3 : {xs : List Point // Path 126109485376875 (887922000,4635254999267,0) xs} :=
  ⟨arc16_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_3_ok : Path 126109485376875 (887922000,4635254999267,0) arc16_3 := checkedArc16_3.property

private def arc16_4 : List Point := [
  (1158791855,17148357326956,1), (1166446355,19877999867581,0), (1167977255,121311516677206,1), (1171138500,11732325604892,0),
  (1183896000,97261125211142,1), (1186447500,114366885132392,1), (1190940755,3390958922206,1), (1191550500,22468919598017,1),
  (1199205000,73786199361767,1), (1212373355,36255855111331,1), (1214514000,50311273512392,0), (1216966055,88337434786456,1),
  (1217065500,67417033433642,0), (1239929555,96526362408331,1), (1268095500,31203775728017,1), (1269016655,6011415761206,0),
  (1273609355,58092995436331,0), (1278301500,99626815413017,1), (1281263855,60822637976956,1), (1285856555,112904217652081,1),
  (1291059000,59046129642392,0), (1291980155,14200343383081,0), (1296572855,66281923058206,0), (1298713500,110363409406142,0),
  (1301265000,1359683950517,1), (1306368000,35571203793017,1), (1310350955,96417176706706,1), (1314022500,86888483556767,1),
  (1319536355,74470850680081,1), (1321677000,12096277943642,1), (1327190855,77200493220706,1), (1328721755,52524524653456,1),
  (1331783555,3172587518956,1), (1331883000,80519317628642,1), (1333314455,104606104328581,1), (1336986000,114730837471142,0),
  (1352295000,91255911621767,1), (1356277955,112795031950456,1), (1362501000,33569465929892,1), (1375258500,119098265536142,1),
  (1377710555,19550442762706,0), (1377810000,10094540080517,0), (1383834155,46956053870581,1), (1396081355,101767276086331,0),
  (1398222000,20831134073642,1), (1400674055,27739370384581,0), (1400773500,37936893994892,0), (1406797655,55144981492456,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_4 : {xs : List Point // Path 126109485376875 (1154199155,91176263028706,0) xs} :=
  ⟨arc16_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_4_ok : Path 126109485376875 (1154199155,91176263028706,0) arc16_4 := checkedArc16_4.property

private def arc16_5 : List Point := [
  (1411390355,107226561167581,0), (1413531000,123465693601142,0), (1416082500,14461968145517,1), (1421185500,48673487988017,0),
  (1423737000,65779247909267,1), (1431391500,117096527673017,1), (1436494500,25198562138642,0), (1442008355,118145131330081,0),
  (1444149000,76515841902392,0), (1448131955,19441257061081,1), (1451803500,1723636289267,1), (1464971855,224573575081,1),
  (1466502755,101658090384706,0), (1471095455,27630184682956,0), (1475688155,79711764358081,1), (1482421500,80883269967392,0),
  (1487935355,8413501196956,0), (1492627500,23196824275517,1), (1498651655,87900691979956,1), (1513039500,33933418268642,1),
  (1517022455,44008039926706,0), (1520694000,85250698032392,1), (1543657500,113093051946767,0), (1546209000,4089326491142,0),
  (1558356755,8304315495331,0), (1567542155,112467474845581,0), (1574275500,66143200248017,1), (1581320255,16493243117206,0),
  (1589584500,42668274398642,0), (1595098355,46628496765706,1), (1604893500,19193348549267,1), (1607345555,101439718981456,0),
  (1607445000,36299108470517,1), (1620202500,121827908076767,1), (1627247255,32871098360956,0), (1635511500,98352982227392,1),
  (1641025355,63006352009456,1), (1653272555,117817574225206,0), (1653372000,91983816299267,0), (1658475000,85850764892,1),
  (1666129500,51403130528642,1), (1681438500,27928204679267,0), (1691644500,96351244364267,0), (1696747500,4453278829892,0),
  (1699199555,8085944092081,0), (1719101255,65626808848456,0), (1719711000,32295632744267,0), (1722262500,49401392665517,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_5 : {xs : List Point // Path 126109485376875 (1406797655,55144981492456,1) xs} :=
  ⟨arc16_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_5_ok : Path 126109485376875 (1406797655,55144981492456,1) arc16_5 := checkedArc16_5.property

private def arc16_6 : List Point := [
  (1735020000,8820706894892,0), (1742064755,73815736470331,0), (1751250155,51869410443706,0), (1765638000,87980340573017,1),
  (1768090055,32652726957706,0), (1768189500,105086100494267,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_6 : {xs : List Point // Path 126109485376875 (1722262500,49401392665517,0) xs} :=
  ⟨arc16_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_6_ok : Path 126109485376875 (1722262500,49401392665517,0) arc16_6 := checkedArc16_6.property

private def cycle16 : Orbit := (126109485376875, 105086100494267, (arc16_0 ++ (arc16_1 ++ (arc16_2 ++ (arc16_3 ++ (arc16_4 ++ (arc16_5 ++ arc16_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle16_ok : OrbitValid cycle16 :=
  ⟨by decide, by decide, (joinPath arc16_0_ok (joinPath arc16_1_ok (joinPath arc16_2_ok (joinPath arc16_3_ok (joinPath arc16_4_ok (joinPath arc16_5_ok arc16_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc17_0 : List Point := [
  (3982955,64856470468847,0), (4493255,95901604964222,1), (4592700,11511068590954,0), (8575655,92043710173472,0),
  (12147755,57140680887347,0), (16230155,53282786096597,1), (18271355,51353838701222,0), (25415555,107657265505847,1),
  (29087100,45467821796329,0), (41234855,61180551847472,1), (45927000,76694932461079,1), (50519700,27888923834704,1),
  (70421400,110651685666454,1), (74404355,61362528016847,1), (75014100,61845677040079,1), (79606800,13039668413704,1),
  (81038255,86620820326097,1), (87161855,80833978139972,0), (93384900,118840613288329,0), (94816355,42073054063097,0),
  (95836955,104163323053847,0), (97367855,71189241163097,0), (102470855,3312129986222,0), (102570300,21228596035579,0),
  (107163000,98532072786079,0), (110125355,90660691286222,1), (117779855,51899767209347,1), (119410200,52455706700329,1),
  (120941100,78223532283829,1), (137781000,109450642948579,0), (139311900,9108983155204,0), (148497300,37606451279329,0),
  (153090000,114909928029829,1), (157072955,46294901192597,0), (162275400,17297910777079,0), (165237755,38579111611097,0),
  (165337200,68833561944079,1), (166868100,94601387527579,1), (169320155,34721216820347,1), (176974655,122069778120347,0),
  (179015855,120140830724972,1), (180036455,56121614338847,0), (188201255,48405824757347,1), (189831600,102790315149454,1),
  (211264200,85211417187829,0), (217387800,62173234144954,0), (234227700,93400344809704,1), (239741555,31227274368347,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_0 : {xs : List Point // Path 126109485376875 (0,60317077217329,0) xs} :=
  ⟨arc17_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_0_ok : Path 126109485376875 (0,60317077217329,0) arc17_0 := checkedArc17_0.property

private def arc17_1 : List Point := [
  (254129400,50053621264579,1), (255560855,110860046086847,0), (263314800,78551089388704,0), (267907500,29745080762329,0),
  (270869855,33338197933097,1), (275562000,32474723302954,1), (290871000,37934008384204,0), (302508455,66494255993222,0),
  (304649100,17625467881954,1), (308632055,60707413807097,0), (314755655,54920571620972,1), (321489000,48852578546704,0),
  (325471955,76320969139472,0), (325982255,107366103634847,0), (327612600,25814395503829,0), (330064655,103508208844097,0),
  (333636755,68605179557972,1), (339760355,62818337371847,1), (350576100,34003323125704,1), (359761500,62500791249829,0),
  (367416000,65230433790454,1), (372008700,16424425164079,1), (373539600,42192250747579,1), (375991655,123161635136597,0),
  (377522555,90187553245847,0), (380584355,24239389464347,0), (390379500,73419361412329,1), (391300655,45639786982847,1),
  (391910400,99187186995829,1), (394872755,10736757696722,0), (396503100,50381178369454,0), (401095800,1575169743079,1),
  (402527255,98085318996722,0), (405688500,78878646493579,1), (416305355,53537552733722,0), (425490755,107912032142972,1),
  (436306500,89797216656079,0), (442430100,66759033613204,0), (454067555,80906768607722,0), (455598455,47932686716972,1),
  (459270000,97986144277954,0), (463252955,9171762640097,1), (465393600,74947961235079,1), (469376555,3384920453972,0),
  (479072255,88804534358597,1), (482233500,106175071899829,0), (483764400,5833412106454,0), (500504855,5495844018722,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_1 : {xs : List Point // Path 126109485376875 (239741555,31227274368347,0) xs} :=
  ⟨arc17_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_1_ok : Path 126109485376875 (239741555,31227274368347,0) arc17_1 := checkedArc17_1.property

private def arc17_2 : List Point := [
  (509789700,65557990895329,0), (536736155,65839141783472,1), (538876800,50708735474329,0), (545921555,120213621192722,0),
  (551124000,4632369388579,1), (552045155,114426779006597,1), (552654900,30400194972079,0), (553576055,81452697115847,0),
  (555106955,48478615225097,0), (561230555,42691773038972,1), (577049855,122324544757472,1), (589396500,18280582091704,0),
  (597051000,21010224632329,1), (601643700,98313701382829,0), (614812055,23584275254597,0), (621545400,54966977837704,0),
  (624507755,109003889159222,0), (626138100,6160969211329,1), (636244655,66385070291597,0), (637775555,33410988400847,1),
  (639306455,436906510097,0), (639816755,31482041005472,0), (640837355,93572309996222,1), (647471255,118830602305472,1),
  (647570700,114691556626579,0), (653694300,91653373583704,1), (655125755,80069678228597,0), (670534200,122880484248454,1),
  (672065100,22538824455079,0), (686764355,113225736288722,0), (699011555,101652051916472,0), (699521855,6587701034972,0),
  (701052755,99723104521097,0), (702073355,35703888134972,0), (713399400,87722688325204,0), (714320555,24130203762722,1),
  (722584800,116220156449329,1), (724016255,109549817667347,1), (727177500,67414147822954,1), (734832000,70143790363579,0),
  (736362900,95911615947079,1), (750141000,75603075444829,0), (773104500,83792003066704,0), (777087455,59397185387597,0),
  (778618355,26423103496847,0), (784741955,20636261310722,0), (785252255,51681395806097,0), (790865555,14849419124597,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_2 : {xs : List Point // Path 126109485376875 (500504855,5495844018722,0) xs} :=
  ⟨arc17_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_2_ok : Path 126109485376875 (500504855,5495844018722,0) arc17_2 := checkedArc17_2.property

private def arc17_3 : List Point := [
  (796068000,91980930688579,0), (796989155,9062576938472,0), (800561255,100269033029222,1), (808215755,61508108952347,0),
  (814438800,22866381559954,1), (828216900,2557841057704,1), (831278700,54093492224704,0), (838323455,1528763526347,0),
  (854142755,81161535244847,1), (854242200,62282419846579,0), (858225155,77303640454097,1), (859756055,44329558563347,0),
  (860365800,39244236803704,0), (862817855,104490880158722,0), (864958500,116547713554204,0), (883329300,47433164425579,0),
  (884760755,52227324314222,1), (895576500,1356798339829,1), (910885500,6816083421079,1), (916399355,85383382374347,1),
  (923132700,86849202712204,0), (936301055,35048773925222,1), (937831955,2074692034472,0), (939362855,95210095520597,0),
  (941503500,17734653583579,0), (943034400,43502479167079,1), (944465855,27332984343722,0), (945486455,89423253334472,1),
  (945996755,120468387829847,0), (952219800,71999947291204,1), (964467000,25923581205454,0), (969059700,103227057955954,1),
  (992944355,76102597736222,1), (999067955,70315755550097,1), (1005701855,95574047859347,0), (1010394000,42301436449204,1),
  (1014986700,119604913199704,1), (1018969655,19981147100972,0), (1020500555,113116550587097,0), (1021010855,18052199705597,1),
  (1022541755,111187603191722,0), (1023562355,47168386805597,0), (1025703000,47760721530454,0), (1037950200,1684355444704,0),
  (1044073800,104755657778704,1), (1060913700,9873283066579,1), (1077143855,28060889021222,0), (1080205655,88222210616597,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_3 : {xs : List Point // Path 126109485376875 (790865555,14849419124597,1) xs} :=
  ⟨arc17_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_3_ok : Path 126109485376875 (790865555,14849419124597,1) arc17_3 := checkedArc17_3.property

private def arc17_4 : List Point := [
  (1083877200,18062210688454,1), (1085408100,43830036271954,0), (1089391055,16487204648972,1), (1090000800,121133513022454,1),
  (1094593500,72327504396079,0), (1097045555,103835765948972,0), (1102248000,75057146936704,1), (1108371600,52018963893829,1),
  (1112964300,3212955267454,1), (1117557000,80516432017954,1), (1125211500,83246074558579,1), (1126742400,109013900142079,1),
  (1146034355,57541028459972,0), (1149705900,117202827763954,1), (1150627055,84728268164597,1), (1159812455,12993262196972,1),
  (1161343355,106128665683097,1), (1168997855,67367741606222,0), (1171138500,99623929802329,1), (1175631755,92626033915472,1),
  (1175731200,50817921175954,1), (1181245055,55794057233972,0), (1183286255,53865109838597,0), (1198694700,59006848797829,0),
  (1225641155,108421565417222,1), (1227781800,44157593376829,1), (1228702955,42473401635722,0), (1232374500,121461070127329,0),
  (1235336855,67731693944972,0), (1240029000,124190712667954,0), (1242991355,28970769868097,0), (1244621700,75384704041579,1),
  (1250135555,85274196672722,0), (1250745300,52346520998704,0), (1255338000,3540512372329,0), (1259831255,44584325200472,1),
  (1265954855,38797483014347,1), (1269116100,109341457246954,0), (1278301500,11729439994204,0), (1285956000,14459082534829,0),
  (1287486900,40226908118329,0), (1290548700,91762559285329,1), (1292079600,117530384868829,0), (1305247955,33192616997597,0),
  (1306778855,218535106847,1), (1314433355,87567096406847,1), (1315043100,125719312490704,0), (1327190855,107038546529972,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_4 : {xs : List Point // Path 126109485376875 (1080205655,88222210616597,1) xs} :=
  ⟨arc17_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_4_ok : Path 126109485376875 (1080205655,88222210616597,1) arc17_4 := checkedArc17_4.property

private def arc17_5 : List Point := [
  (1329742355,10045248253097,1), (1336376255,35303540562347,0), (1336475700,108140414529079,1), (1342599300,85102231486204,1),
  (1354846500,39025865400454,1), (1359439200,116329342150954,0), (1365562800,93291159108079,1), (1370155500,44485150481704,1),
  (1386385655,51099072064097,0), (1396081355,10409200591847,1), (1398632855,39525387691847,0), (1400773500,55403720644204,0),
  (1401694655,99686709287222,1), (1403735855,97757761891847,1), (1406897100,32365537601329,1), (1420575755,113371317224222,1),
  (1423737000,63592648266079,1), (1425267900,89360473849579,0), (1429860600,40554465223204,0), (1434453300,117857941973704,1),
  (1446700500,71781575887954,1), (1455276155,80579211502847,1), (1457416800,126046869595579,1), (1475177855,30244603053722,1),
  (1475787600,56932320466954,1), (1481301455,24457760867597,1), (1481811755,55502895362972,1), (1482832355,117593164353722,1),
  (1485894155,51645000572222,0), (1487425055,18670918681472,0), (1488955955,111806322167597,0), (1497120755,104090532586097,1),
  (1517121900,122116184337079,1), (1526307300,24504167084329,1), (1539475655,32537502787847,0), (1540085400,4195626582079,0),
  (1542537455,92698824383222,1), (1544068355,59724742492472,0), (1547130155,119886064087847,1), (1549171355,117957116692472,0),
  (1553863500,109996571456704,1), (1566110700,63920205370954,0), (1586012400,20573481825829,1), (1599790500,264941323579,0),
  (1612037700,80298060614704,1), (1623675155,110605279449722,0), (1625716355,108676332054347,1), (1626736955,44657115668222,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_5 : {xs : List Point // Path 126109485376875 (1327190855,107038546529972,0) xs} :=
  ⟨arc17_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_5_ok : Path 126109485376875 (1327190855,107038546529972,0) arc17_5 := checkedArc17_5.property

private def arc17_6 : List Point := [
  (1632860555,38870273482097,1), (1642045955,93244752891347,1), (1648679855,118503045200597,0), (1657964700,96675915858454,0),
  (1677866400,53329192313329,0), (1700829900,61518119935204,0), (1703281955,35376331030097,0), (1704812855,2402249139347,0),
  (1709915855,60634623339347,1), (1710015300,90015588059329,0), (1710936455,122724892330097,1), (1717060055,116938050143972,1),
  (1725224855,109222260562472,1), (1726855200,121242698724079,1), (1737571500,49398507054829,0), (1761456155,43456072950347,1),
  (1762987055,10481991059597,1), (1764517955,103617394545722,1), (1768189500,60317077217329,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_6 : {xs : List Point // Path 126109485376875 (1626736955,44657115668222,1) xs} :=
  ⟨arc17_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_6_ok : Path 126109485376875 (1626736955,44657115668222,1) arc17_6 := checkedArc17_6.property

private def cycle17 : Orbit := (126109485376875, 60317077217329, (arc17_0 ++ (arc17_1 ++ (arc17_2 ++ (arc17_3 ++ (arc17_4 ++ (arc17_5 ++ arc17_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle17_ok : OrbitValid cycle17 :=
  ⟨by decide, by decide, (joinPath arc17_0_ok (joinPath arc17_1_ok (joinPath arc17_2_ok (joinPath arc17_3_ok (joinPath arc17_4_ok (joinPath arc17_5_ok arc17_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc18_0 : List Point := [
  (5103000,97408082397562,0), (24394955,33237994678766,0), (35721000,80484298645687,0), (38173055,117420170631641,1),
  (41234855,38042165550266,1), (42765755,61407905698016,0), (43375500,107780724051937,0), (52050600,21014486493937,1),
  (59605655,66212076569516,1), (61136555,89577816717266,1), (67359600,75607337306437,0), (76545000,57919253643187,0),
  (82569155,38369722655141,1), (84100055,61735462802891,0), (84709800,28184347567312,0), (102470855,89905373822141,0),
  (105632100,85979978960812,0), (107163000,40995469891312,1), (107673300,110073623786062,1), (111656255,103990329331766,0),
  (116248955,47978064398141,1), (142884000,84305798202562,0), (148397855,34220665993391,0), (151459655,80952146288891,1),
  (156052355,24939881355266,1), (162175955,118402841946266,1), (174423155,53109792374516,1), (175954055,76475532522266,0),
  (179015855,123207012817766,0), (196465500,23161805292562,0), (201979355,95364658903391,0), (208102955,62718134117516,0),
  (212795100,89801478517687,0), (221881055,20790824693516,1), (221980500,72113394854437,1), (222490800,15082063372312,1),
  (228104100,18284843953312,1), (237289500,596760290062,0), (245454300,96971339591062,1), (249437255,63045691222391,1),
  (253108800,124267764997312,0), (267808055,91215602241641,1), (267907500,109782461915062,0), (269948700,7766621363437,1),
  (276993455,105300557751266,0), (280665000,71203514007562,1), (285257700,62359472175937,0), (289240655,40007508179516,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_0 : {xs : List Point // Path 126109485376875 (0,37173970334437,0) xs} :=
  ⟨arc18_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_0_ok : Path 126109485376875 (0,37173970334437,0) arc18_0 := checkedArc18_0.property

private def arc18_1 : List Point := [
  (293833355,110104728622766,0), (309142355,91543159346516,0), (312204155,12165154265141,0), (316796855,82262374708391,0),
  (318327755,105628114856141,1), (320468400,36591646592437,1), (341291255,77785760941766,0), (344452500,4418259846937,0),
  (345883955,21773496008141,0), (360271800,1979779177312,0), (361802700,83104755484687,0), (364254755,49943407027391,0),
  (367416000,86307536065687,1), (383235300,83869055396062,0), (385687355,124844798342141,1), (400075200,93477397139062,1),
  (400996355,106283229065891,0), (410181755,120368184575516,1), (431614355,69160090513391,0), (433145255,92525830661141,0),
  (442940400,95005996961812,0), (450594900,122302422368062,0), (460701455,8671211813141,0), (465393600,107817119285812,1),
  (467434800,5801278734187,1), (472948655,69487647618266,1), (473048100,9004059315187,0), (477541355,13475382684641,0),
  (481212900,105378638616187,0), (482233500,117425461028812,1), (495912155,41645293703891,1), (496011600,90893335533937,0),
  (497443055,65011033851641,0), (499583700,70002471289687,0), (500504855,111742514147141,1), (506628455,79095989361266,0),
  (521016300,70766771201062,0), (522547200,25782262131562,0), (523468355,83900160232766,1), (528160500,28985042712562,1),
  (538777355,65338590956516,0), (543469500,83577893525062,1), (561740855,37496237042141,1), (564802655,84227717337641,0),
  (570926255,51581192551766,1), (579190500,778736459437,1), (584704355,9653883127766,1), (587865600,40121984278312,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_1 : {xs : List Point // Path 126109485376875 (289240655,40007508179516,1) xs} :=
  ⟨arc18_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_1_ok : Path 126109485376875 (289240655,40007508179516,1) arc18_1 := checkedArc18_1.property

private def arc18_2 : List Point := [
  (588375900,109200138173062,0), (593889755,23738838637391,0), (596030400,10387078202437,0), (602154000,82668012678187,0),
  (603684900,37683503608687,0), (615322355,98640229952141,0), (618993900,92276354421187,1), (621445955,65993705166266,1),
  (626138100,50494625932687,0), (627669000,5510116863187,1), (630631355,80078660675891,0), (639816755,94163616185516,1),
  (642978000,60102967675687,0), (643488300,3071636193562,1), (649101600,6274416774562,0), (656656655,98967787057016,1),
  (658187555,122333527204766,0), (660328200,12679977936562,0), (665941500,15882758517562,0), (667372955,10308997337516,0),
  (667982700,39976403342812,1), (683291700,94569254155312,0), (686353500,4600236016312,1), (702583655,43283079228266,0),
  (704114555,66648819376016,0), (709317000,86489512235062,1), (718502400,68801428571812,1), (727078055,38806465461641,1),
  (733811400,123394279384312,1), (742996800,105706195721062,0), (748510655,113707856776391,1), (748610100,108908976302062,1),
  (753103355,57695591842766,0), (756774900,79174070226187,0), (765960300,61485986562937,1), (767491200,16501477493437,1),
  (782800200,71094328305937,1), (786882600,119281617956437,0), (788413500,74297108886937,1), (788923800,17265777404812,0),
  (791375855,11291668652141,1), (794437655,58023148947641,1), (803722500,2780474322562,0), (805153955,95473844605016,1),
  (817401155,30180795033266,0), (837302855,81716446200266,1), (844957355,72435661562141,1), (847098000,73387228040062,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_2 : {xs : List Point // Path 126109485376875 (587865600,40121984278312,1) xs} :=
  ⟨arc18_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_2_ok : Path 126109485376875 (587865600,40121984278312,1) arc18_2 := checkedArc18_2.property

private def arc18_3 : List Point := [
  (870061500,29167018881937,0), (883229855,26031738371516,1), (886291655,72763218667016,1), (894555900,66071786031187,0),
  (909354600,51586482948937,0), (909864900,120664636843687,0), (910786055,68286604900391,0), (910885500,6601973879437,0),
  (911395800,75680127774187,1), (912926700,30695618704687,0), (915378755,12274339966766,0), (917009100,78882908355187,1),
  (924663600,106179333761437,1), (928235700,85288469517187,0), (932218655,17078510838266,0), (938342255,110541471429266,1),
  (942934955,54529206495641,1), (961305755,82699117514891,1), (969570000,5692093032562,0), (978145655,87503288386391,1),
  (994064400,42596860181812,1), (998047355,12929454176516,1), (1000188000,114877794657562,0), (1007232755,27014409686141,0),
  (1015497000,43361160093187,0), (1024072655,31818580557641,1), (1025603555,55184320705391,1), (1026213300,106798052737312,0),
  (1031826600,110000833318312,1), (1033357500,65016324248812,0), (1039991400,80265927242437,0), (1043974355,83354231724641,0),
  (1047036155,3976226643266,1), (1048567055,27341966791016,0), (1049176800,62577843579187,0), (1053159755,97439187234266,1),
  (1056831300,89874268985437,0), (1058362200,44889759915937,1), (1064485800,117170694391687,0), (1071630000,75388965903187,0),
  (1073671200,99482610728437,1), (1074592355,46231093172141,0), (1088980200,27965976164062,1), (1097555855,18388739257766,0),
  (1107351000,118699294214437,1), (1112864855,125936655358391,0), (1115926655,46558650277016,0), (1117457555,69924390424766,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_3 : {xs : List Point // Path 126109485376875 (847098000,73387228040062,1) xs} :=
  ⟨arc18_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_3_ok : Path 126109485376875 (847098000,73387228040062,1) arc18_3 := checkedArc18_3.property

private def arc18_4 : List Point := [
  (1124190900,2198150580562,0), (1126642955,84009345934391,1), (1131335100,86525907468937,1), (1138890155,18716296362641,1),
  (1138989600,113822332875187,1), (1149606455,56166992020016,1), (1154808900,111383852205562,0), (1158791855,70251947529641,0),
  (1163384555,14239682596016,0), (1171138500,51914040053812,0), (1177262100,124194974529562,1), (1184916600,25381914558937,1),
  (1186348055,112506814058516,1), (1186447500,106506890866312,0), (1203797700,59083901127187,1), (1209921300,5255350226062,0),
  (1213904255,28652195210516,0), (1219106700,113676751939687,1), (1237477500,78300584613187,1), (1241460455,70907061739391,1),
  (1264423955,43064707825016,0), (1268095500,61376800861312,1), (1276671155,103881143630141,1), (1276770600,100720048680187,1),
  (1282794755,71234618844266,1), (1292079600,29203414115812,0), (1296572855,29307309420266,0), (1299634655,76038789715766,1),
  (1299734100,56499839522062,1), (1308919500,38811755858812,0), (1315553400,54061358852437,0), (1319536355,1464955505891,0),
  (1327190855,118293656244641,0), (1331883000,120701032077562,1), (1345561655,20354081887016,0), (1347192000,49184397513187,0),
  (1364542200,1761407774062,0), (1365463355,71889733054016,1), (1368525155,118621213349516,1), (1392098400,74806642161187,1),
  (1396081355,34766594501516,1), (1405876500,48274516666312,0), (1414452155,62936505520766,0), (1414551600,87617764485187,0),
  (1419044855,6924240587141,0), (1431901800,40194774746062,0), (1437515100,43397555327062,0), (1442008355,105191372049641,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_4 : {xs : List Point // Path 126109485376875 (1117457555,69924390424766,1) xs} :=
  ⟨arc18_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_4_ok : Path 126109485376875 (1117457555,69924390424766,1) arc18_4 := checkedArc18_4.property

private def arc18_5 : List Point := [
  (1443539255,2447626820516,1), (1445679900,13662649251187,1), (1452824100,97990406139562,1), (1460478600,125286831545812,0),
  (1461910055,30617537839766,0), (1462009500,80302322476312,0), (1464050700,104395967301562,1), (1471705200,5582907330937,0),
  (1477828800,77863841806687,0), (1484873555,2775183925391,1), (1487014200,60175758143437,0), (1487935355,49506664220891,1),
  (1492627500,63378538724437,0), (1494058955,16860139435016,1), (1507837055,101042315387891,0), (1510898855,21664310306516,1),
  (1528348500,106688867035687,0), (1535393255,17187696539891,1), (1543657500,35172232471312,0), (1549171355,101369872492766,0),
  (1552332600,74515480290187,1), (1552842900,17484148808062,0), (1553764055,45357607559141,0), (1562949455,59442563068766,0),
  (1568151900,72076999620562,1), (1575806400,99373425026812,1), (1585912955,31600209154391,1), (1591115400,27856790462437,1),
  (1592136000,39903612875062,1), (1592646300,108981766769812,0), (1595098355,45685164664016,0), (1607955300,37465132205437,0),
  (1608876455,3757855240016,1), (1615609800,64761557611687,0), (1621123655,64574291045141,1), (1622754000,22979829123187,1),
  (1625716355,8562026111516,0), (1627247255,31927766259266,0), (1630408500,50276254529437,0), (1640104200,101666324760937,0),
  (1641025355,116109942212141,1), (1643166000,11697306621937,1), (1645618055,60097677278516,1), (1648679855,106829157574016,1),
  (1663988855,88267588297766,1), (1668581555,32255323364141,1), (1673784000,120883008246937,1), (1682969400,103194924583687,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_5 : {xs : List Point // Path 126109485376875 (1442008355,105191372049641,1) xs} :=
  ⟨arc18_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_5_ok : Path 126109485376875 (1442008355,105191372049641,1) arc18_5 := checkedArc18_5.property

private def arc18_6 : List Point := [
  (1689093000,49366373682562,1), (1690014155,107156714678891,0), (1692154800,85506840920437,0), (1698278400,31678290019312,1),
  (1699809300,112803266326687,0), (1705422600,116006046907687,0), (1713587400,86271140831812,0), (1714508555,102680100912266,1),
  (1716649200,122411608069687,1), (1717570355,23302095830891,0), (1720731600,44489412343312,1), (1723693955,116765056421891,1),
  (1746657455,88922702507516,0), (1755842855,103007658017141,0), (1758904655,23629652935766,0), (1760435555,46995393083516,0),
  (1763497355,93726873379016,1), (1765028255,117092613526766,0), (1768189500,37173970334437,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_6 : {xs : List Point // Path 126109485376875 (1682969400,103194924583687,1) xs} :=
  ⟨arc18_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_6_ok : Path 126109485376875 (1682969400,103194924583687,1) arc18_6 := checkedArc18_6.property

private def cycle18 : Orbit := (126109485376875, 37173970334437, (arc18_0 ++ (arc18_1 ++ (arc18_2 ++ (arc18_3 ++ (arc18_4 ++ (arc18_5 ++ arc18_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle18_ok : OrbitValid cycle18 :=
  ⟨by decide, by decide, (joinPath arc18_0_ok (joinPath arc18_1_ok (joinPath arc18_2_ok (joinPath arc18_3_ok (joinPath arc18_4_ok (joinPath arc18_5_ok arc18_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc19_0 : List Point := [
  (41234855,544624592399843,1), (53482055,1598921727290843,1), (54502655,972159404729468,1), (60626255,1499307972174968,1),
  (71852855,1036506178220468,1), (72873455,409743855659093,1), (115738655,1955922576370718,0), (133088855,2020269349861718,1),
  (145336055,930705233345843,0), (195345455,233408947534718,0), (206572055,1914468404987093,1), (224942855,1352052855916718,1),
  (237190055,262488739400843,1), (238210655,1779587668246343,1), (255560855,1843934441737343,1), (281075855,1181905137551093,0),
  (287199455,1709053704996593,1), (317817455,57074039410343,1), (336188255,1638519741746843,1), (421918655,443154680356343,1),
  (434165855,1497451815247343,0), (451516055,1561798588738343,1), (482134055,2053680174558968,0), (519896255,302086753856843,1),
  (531122855,1983146211309218,1), (532143455,1356383888747843,0), (544390655,266819772231968,0), (556637855,1321116907122968,1),
  (562761455,1848265474568468,1), (581132255,1285849925498093,0), (593379455,196285808982218,1), (617873855,161018827357343,1),
  (623997455,688167394802843,0), (665842055,717247186668968,1), (684212855,154831637598593,1), (703604255,1109515017373718,1),
  (714830855,646713223419218,1), (715851455,19950900857843,1), (746469455,511832486678468,1), (758716655,1566129621569468,1),
  (770963855,476565505053593,1), (776066855,1630476395060468,0), (807705455,1495595658319718,0), (849550055,1524675450185843,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_0 : {xs : List Point // Path 2143861251406875 (0,1,0) xs} :=
  ⟨arc19_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_0_ok : Path 2143861251406875 (0,1,0) arc19_0 := checkedArc19_0.property

private def arc19_1 : List Point := [
  (850570655,897913127624468,1), (856694255,1425061695069968,1), (867920855,962259901115468,1), (880168055,2016557036006468,1),
  (898538855,1454141486936093,0), (910786055,364577370420218,1), (911806655,1881676299265718,1), (960795455,1811142336015968,1),
  (1003660655,1213459805320718,0), (1009784255,1740608372766218,1), (1063876055,680124048116468,1), (1077143855,1107658860446093,1),
  (1094494055,1172005633937093,0), (1095514655,545243311375718,0), (1107761855,1599540446266718,1), (1125112055,1663887219757718,0),
  (1162874255,2056155050462468,0), (1187368655,2020888068837593,0), (1199615855,931323952321718,0), (1224110255,896056970696843,1),
  (1236357455,1950354105587843,1), (1248604655,860789989071968,0), (1291469855,263107458376718,0), (1322087855,754989044197343,1),
  (1358829455,1774019197463468,1), (1377200255,1211603648393093,1), (1389447455,122039531877218,1), (1413941855,86772550252343,1),
  (1431292055,151119323743343,1), (1450683455,1105802703518468,0), (1480280855,80585360493593,1), (1499672255,1035268740268718,1),
  (1510898855,572466946314218,0), (1524166655,1000001758643843,0), (1541516855,1064348532134843,1), (1553764055,2118645667025843,1),
  (1554784655,1491883344464468,1), (1676236055,1942310758901468,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_1 : {xs : List Point // Path 2143861251406875 (849550055,1524675450185843,0) xs} :=
  ⟨arc19_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_1_ok : Path 2143861251406875 (849550055,1524675450185843,0) arc19_1 := checkedArc19_1.property

private def arc19_2 : List Point := [
  (1706854055,290331093315218,0), (1720121855,717865905644843,0), (1750739855,1209747491465468,1), (1768090055,1274094264956468,0),
  (1775234255,1174480509840593,1), (1805852255,1666362095661218,0), (1817078855,1203560301706718,0), (1818099455,576797979145343,1),
  (1847696855,1695441887527343,0), (1867088255,506264015895593,1), (1890562055,1097759356832093,1), (1891582655,470997034270718,0),
  (1903829855,1525294169161718,1), (1909953455,2052442736607218,1), (1940571455,400463071020968,0), (1965065855,365196089396093,1),
  (1970168855,1519106979402968,1), (1989560255,329929107771218,1), (2000786855,2010988565223593,1), (2001807455,1384226242662218,1),
  (2020178255,821810693591843,0), (2044672655,786543711966968,0), (2056919855,1840840846857968,0), (2123258855,1834653657099218,1),
  (2135506055,745089540583343,1), (2153876855,182673991512968,0), (2166124055,1236971126403968,0), (2184494855,674555577333593,1),
  (2196742055,1728852712224593,1), (2197762655,1102090389663218,1), (2289616655,433873895718218,0), (2295740255,961022463163718,1),
  (2319214055,1552517804100218,0), (2350852655,1417637067359468,1), (2418212255,784687555039343,0), (2473324655,1241302159235093,0),
  (2479448255,1768450726680593,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_2 : {xs : List Point // Path 2143861251406875 (1676236055,1942310758901468,0) xs} :=
  ⟨arc19_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_2_ok : Path 2143861251406875 (1676236055,1942310758901468,0) arc19_2 := checkedArc19_2.property

private def arc19_3 : List Point := [
  (2552931455,1662649781805968,1), (2577425855,1627382800181093,0), (2643764855,1621195610422343,0), (2669279855,959166306236093,1),
  (2675403455,1486314873681593,1), (2687650655,396750757165718,0), (2705000855,461097530656718,1), (2717248055,1515394665547718,1),
  (2766236855,1444860702297968,0), (2778484055,355296585782093,0), (2779504655,1872395514627593,0), (2785628255,255682830666218,0),
  (2796854855,1936742288118593,0), (2810122655,220415849041343,1), (2870338055,1830941343243968,1), (2883605855,114614904166718,0),
  (2888708855,1268525794173593,0), (2889729455,641763471612218,0), (2962192055,1162724849298968,1), (2992810055,1654606435119593,0),
  (2993830655,1027844112558218,0), (3006077855,2082141247449218,1), (3054046055,494508355353968,1), (3061190255,394894600238093,1),
  (3116302655,851509204433843,0), (3128549855,1905806339324843,1), (3133652855,915855977924843,1), (3134673455,289093655363468,1),
  (3153044255,1870539357699968,1), (3177538655,1835272376075093,1), (3220403855,1237589845379843,1), (3251021855,1729471431200468,1),
  (3256124855,739521069800468,1), (3275516255,1694204449575593,1), (3287763455,604640333059718,1), (3312257855,569373351434843,0),
  (3318381455,1096521918880343,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_3 : {xs : List Point // Path 2143861251406875 (2479448255,1768450726680593,0) xs} :=
  ⟨arc19_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_3_ok : Path 2143861251406875 (2479448255,1768450726680593,0) arc19_3 := checkedArc19_3.property

private def arc19_4 : List Point := [
  (3330628655,6957802364468,1), (3347978855,71304575855468,1), (3421462055,2109364882387718,0), (3428606255,2009751127271843,1),
  (3452080055,457385216801468,0), (3536379000,1,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_4 : {xs : List Point // Path 2143861251406875 (3318381455,1096521918880343,1) xs} :=
  ⟨arc19_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_4_ok : Path 2143861251406875 (3318381455,1096521918880343,1) arc19_4 := checkedArc19_4.property

private def cycle19 : Orbit := (2143861251406875, 1, (arc19_0 ++ (arc19_1 ++ (arc19_2 ++ (arc19_3 ++ arc19_4)))))

set_option maxRecDepth 4096 in
private lemma cycle19_ok : OrbitValid cycle19 :=
  ⟨by decide, by decide, (joinPath arc19_0_ok (joinPath arc19_1_ok (joinPath arc19_2_ok (joinPath arc19_3_ok arc19_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc20_0 : List Point := [
  (410855,1689193355671768,0), (9596255,837217325891893,0), (30618000,992631785069726,1), (41234855,1952148920418643,0),
  (47358455,2098785317701018,1), (56543855,1246809287921143,1), (59194800,737100848033351,0), (76955855,306356444591143,0),
  (80017655,1451605268935768,0), (91854000,1976394956710976,1), (101039400,1052028806753726,0), (102470855,1274651641835518,1),
  (108594455,1421288039117893,0), (117779855,569312009338018,1), (131657400,1543910392574351,1), (132068255,1626084020132518,0),
  (141253655,774107990352643,1), (147377255,920744387635018,0), (154521455,1449130393032268,1), (162275400,2035791978394976,0),
  (165748055,1360653579482143,0), (178605000,1583508407030351,0), (183708000,1308178462765976,1), (184118855,1800562771329268,0),
  (200037600,855894891401351,1), (202489655,96610711769518,0), (214326000,1800060048586601,1), (215757455,771633114449143,0),
  (224942855,2063518336076143,1), (226984055,683156300899018,0), (242902800,1544529111550226,0), (245354855,1123065492746143,0),
  (252088200,620162961592976,0), (263725655,1562974684593268,1), (270459000,915291913085351,1), (304138800,384431031784601,0),
  (315365400,207477404684351,0), (315776255,1737453435790018,1), (321899855,1884089833072393,1), (331085255,1032113803292518,0),
  (345983400,699358990504976,0), (353127600,1171441569097601,1), (353538455,855160176192268,1), (362723855,3184146412393,0),
  (374560200,443828053468601,0), (376601400,1191240576325601,0), (392321255,354616524709393,1), (395383055,1499865349054018,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_0 : {xs : List Point // Path 2143861251406875 (0,500750199249101,0) xs} :=
  ⟨arc20_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_0_ok : Path 2143861251406875 (0,500750199249101,0) arc20_0 := checkedArc20_0.property

private def arc20_1 : List Point := [
  (405178200,935709639289226,0), (408650855,31026500326768,0), (423959855,1469548119236143,1), (426610800,208096123660226,0),
  (429062855,1234434908403643,0), (447433655,1674344100250768,0), (466414200,1919472810930476,1), (469886855,1497390473150518,0),
  (484785000,70740511015976,0), (489888000,1939271818158476,1), (499484255,1848822851447518,0), (505607855,1995459248729893,0),
  (506217600,1486988246793851,0), (508669655,996846821667643,0), (566843855,1317961970146768,0), (579700800,523642801356476,1),
  (583173455,994371945764143,0), (585214655,1757871161993893,0), (598071600,818771752848851,1), (607257000,2038266854298476,0),
  (631141655,1785713515908268,0), (642978000,110957244447851,0), (659307600,1802534924490101,1), (668903855,903420256310518,1),
  (673596000,602838830268476,1), (682781400,1822333931718101,1), (683192255,1960192267105018,1), (689315855,2106828664387393,1),
  (729729000,1861931946174101,1), (730139855,225922977727393,0), (732790800,839189479052726,0), (734832000,1586602001909726,1),
  (759737255,577355356024393,0), (762799055,1722604180369018,1), (778108055,1017264547871518,0), (781779600,1626200016365726,1),
  (791375855,1692286950551143,1), (805253400,1645999023593726,0), (805664255,605197709938768,1), (821583000,1193715452229101,0),
  (826686000,918385507964726,0), (830158655,1191743299068268,0), (833830200,1390468086557351,0), (852201000,1685597038049726,1),
  (857304000,1410267093785351,0), (885271055,367609623202768,0), (885880800,1154736156748976,1), (913437000,525498958284101,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_1 : {xs : List Point // Path 2143861251406875 (395383055,1499865349054018,0) xs} :=
  ⟨arc20_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_1_ok : Path 2143861251406875 (395383055,1499865349054018,0) arc20_1 := checkedArc20_1.property

private def arc20_2 : List Point := [
  (925684200,722251592612351,0), (927725400,1469664115469351,0), (937321655,542088374399518,1), (947116800,2138499328390226,1),
  (950589455,1217110777079143,0), (956302200,1214133178432976,1), (958343400,1961545701289976,1), (996105600,781648614296351,0),
  (1004681255,11227493098768,0), (1011825455,539613498496018,0), (1017538200,54035098667351,1), (1019579400,801447621524351,0),
  (1021010855,1831498720123018,1), (1023052055,451136684945893,0), (1041422855,891045876793018,1), (1073061455,2005977471319768,0),
  (1087959600,113432120351351,0), (1100206800,310184754679601,0), (1102658855,213548598209893,0), (1118577600,605313706171976,1),
  (1127153255,800094187339393,1), (1130215055,1945343011684018,1), (1142051400,625112713399976,1), (1145524055,1240003379186518,1),
  (1149606455,623140560239143,0), (1222678800,133849846555226,1), (1258810655,736984851800143,0), (1272078455,1412007254479768,0),
  (1302285600,1412741969688851,1), (1327190855,587873578614268,0), (1356788255,939305956911268,0), (1379241455,762352329811018,1),
  (1386995400,272442897151226,1), (1388426855,2054237551438018,0), (1408838855,1113784708108018,1), (1417613400,764324482971851,1),
  (1418024255,261808678328143,0), (1418634000,1138030744400351,1), (1424757600,1236407061564476,0), (1433333255,1700330297237518,0),
  (1436395055,701717870175268,0), (1439046000,36710967342851,1), (1440477455,84855051227893,1), (1448231400,1256206068792476,0),
  (1455786455,1523376670137268,0), (1469664000,528592553163476,0), (1485993600,76308981798851,1), (1488445655,876196621372018,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_2 : {xs : List Point // Path 2143861251406875 (913437000,525498958284101,1) xs} :=
  ⟨arc20_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_2_ok : Path 2143861251406875 (913437000,525498958284101,1) arc20_2 := checkedArc20_2.property

private def arc20_3 : List Point := [
  (1498240800,273061616127101,0), (1500282000,1020474138984101,1), (1501713455,1551219024051643,0), (1510898855,699242994271768,0),
  (1528858800,764943201947726,1), (1531310855,1902651402348643,1), (1568662200,332458637811101,0), (1570703400,1079871160668101,1),
  (1571724000,1453577422096601,1), (1590094800,1748706373588976,0), (1639083600,391855659495101,1), (1639494455,1634746085794768,0),
  (1691134200,156123729686726,1), (1694196000,1277242513972226,0), (1694606855,810612409929268,1), (1699709855,575499199096768,1),
  (1700730455,957248807211643,0), (1709915855,105272777431768,0), (1712566800,1572371465464601,0), (1715018855,2014020818006143,0),
  (1733389655,310068758446393,1), (1742575055,1601953980073393,0), (1743184800,2064253051285226,0), (1748698655,1748590377355768,0),
  (1755432000,117144434206601,1), (1755842855,133115131346143,0), (1757884055,896614347575893,0), (1775844000,1159685908555976,0),
  (1794625655,1776432731270143,1), (1806462000,1651567494376601,0), (1823202455,1746115501452268,0), (1832387855,894139471672393,0),
  (1899336600,1357057261860101,1), (1905460200,1455433579024226,1), (1908522000,432691111902851,0), (1917097655,421438174103893,0),
  (1928934000,1475232586252226,1), (1953839255,1301256557798143,0), (1954859855,1683006165913018,0), (1959552000,1967114172072851,1),
  (1960572600,196959182094476,1), (1968737400,1042748022115601,1), (2005889855,1475735308994893,1), (2016095855,1005508887329893,0),
  (2018746800,59603569450226,0), (2029973400,2026511193756851,1), (2048755055,358328838564643,0), (2054878655,504965235847018,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_3 : {xs : List Point // Path 2143861251406875 (1488445655,876196621372018,0) xs} :=
  ⟨arc20_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_3_ok : Path 2143861251406875 (1488445655,876196621372018,0) arc20_3 := checkedArc20_3.property

private def arc20_4 : List Point := [
  (2076311255,2090123252038768,1), (2082024000,1790779263948476,0), (2083044600,20624273970101,1), (2091620255,1384783619541268,0),
  (2112642000,138799598362226,0), (2114073455,1207829992441018,0), (2116114655,1971329208670768,0), (2121827400,1358294699811851,0),
  (2141218800,2027129912732726,0), (2143260000,630681184182851,0), (2150404200,1102763762775476,0), (2171227055,1147195532805268,0),
  (2199803855,1116878302987393,0), (2202454800,867031832967101,1), (2213681400,690078205866851,0), (2214702000,1063784467295351,0),
  (2244299400,1181959791687476,0), (2245320000,1555666053115976,0), (2250833855,909607446069268,0), (2266752600,828052537486976,0),
  (2303494200,1418310440471726,0), (2305535400,21861711921851,0), (2309008055,1230722594548393,1), (2321255255,1523995389113143,1),
  (2334112200,1910192026292351,1), (2337174000,887449559170976,0), (2359017455,641702129515393,1), (2373305855,1698474140309893,0),
  (2389224600,651717629362601,0), (2397800255,141158478032518,0), (2429028000,219233065225976,1), (2459646000,711114651046601,0),
  (2477407055,2047431642703393,0), (2492716055,1342092010205893,1), (2508634800,1498125188359601,1), (2551500000,42898157101601,1),
  (2558034455,47731912675393,1), (2602530000,1577321217271601,1), (2603550600,1951027478700101,1), (2603961455,75574266589768,1),
  (2619270455,1514095885499143,1), (2624983200,1223413963071101,0), (2651929655,866915836733893,1), (2663766000,417223137505976,1),
  (2665197455,1541938239413518,0), (2672951400,1636718238955601,0), (2679485855,454848998801143,0), (2688671255,1746734220428143,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_4 : {xs : List Point // Path 2143861251406875 (2054878655,504965235847018,0) xs} :=
  ⟨arc20_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_4_ok : Path 2143861251406875 (2054878655,504965235847018,0) arc20_4 := checkedArc20_4.property

private def arc20_5 : List Point := [
  (2689691855,2128483828543018,0), (2695404600,1282810984755101,1), (2697856655,894758190648268,1), (2703569400,2128599824776226,0),
  (2703980255,1041394587930643,1), (2722351055,1481303779777768,1), (2725002000,1400986309147226,1), (2737660055,775964147280268,1),
  (2747455200,1047079054946726,0), (2755620000,1892867894967851,1), (2756030855,1215873339127393,1), (2756640600,122712904989476,1),
  (2784196800,1637336957931476,0), (2787669455,186943682247268,1), (2835637655,978285252391393,1), (2839309200,378862561001726,1),
  (2841350400,1126275083858726,0), (2847474000,1224651401022851,0), (2848494600,1598357662451351,0), (2857680000,673991512494101,0),
  (2869927200,870744146822351,1), (2876050800,969120463986476,1), (2887688255,1152764003588143,1), (2888298000,1165873098314726,0),
  (2894832455,1681150008985393,0), (2896873655,300787973808268,1), (2919326855,123834346708018,0), (2933204400,458058589913726,1),
  (2933615255,1180606357502518,1), (2934635855,1562355965617393,1), (2939738855,1327242754784893,1), (2940348600,930141168506351,0),
  (2942800655,328630327722643,0), (2980562855,1590198319531768,0), (2994440400,1441821761554976,0), (2998522800,792785555862101,0),
  (3010160255,1941630697828768,1), (3019345655,1089654668048893,1), (3025058400,1933703347375601,0), (3032202600,261924674561351,1),
  (3032613455,1764677070728518,0), (3041388000,1481419776010976,1), (3041798855,912701040948643,0), (3043840055,1676200257178393,0),
  (3078540455,1792519424642893,0), (3084253200,26192744752976,0), (3092418000,871981584774101,1), (3093438600,1245687846202601,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_5 : {xs : List Point // Path 2143861251406875 (2688671255,1746734220428143,0) xs} :=
  ⟨arc20_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_5_ok : Path 2143861251406875 (2688671255,1746734220428143,0) arc20_5 := checkedArc20_5.property

private def arc20_6 : List Point := [
  (3102624000,321321696245351,0), (3114871200,518074330573601,1), (3118343855,1673725381274893,0), (3126508655,439999743380143,1),
  (3145489200,1009955916394226,1), (3151612800,1108332233558351,1), (3176107200,1501837502214851,1), (3187744655,1906363716203893,0),
  (3194478000,1796966453707226,0), (3201012455,437524867476643,1), (3214890000,695646676649726,0), (3239384400,1089151945306226,1),
  (3255104255,1375502834903143,1), (3262248455,1903888840300393,1), (3267961200,833621008269851,0), (3270002400,1581033531126851,0),
  (3273475055,1815412026750268,0), (3291845855,111459967190518,0), (3298579200,1325502594090476,1), (3306744000,27430182704726,0),
  (3320011800,597889078461476,0), (3334711055,1137914748167143,1), (3353081855,1577823940014268,1), (3359815200,165404514324851,0),
  (3362267255,725847910234393,0), (3368390855,872484307516768,0), (3369000600,1384899615774476,0), (3380638055,1165757102081518,1),
  (3399618600,1876781201595101,1), (3453710400,244600543236851,1), (3457183055,1926781442407768,0), (3512905200,480951192021101,1),
  (3522501455,632421344877268,0), (3536379000,500750199249101,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_6 : {xs : List Point // Path 2143861251406875 (3093438600,1245687846202601,0) xs} :=
  ⟨arc20_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_6_ok : Path 2143861251406875 (3093438600,1245687846202601,0) arc20_6 := checkedArc20_6.property

private def cycle20 : Orbit := (2143861251406875, 500750199249101, (arc20_0 ++ (arc20_1 ++ (arc20_2 ++ (arc20_3 ++ (arc20_4 ++ (arc20_5 ++ arc20_6)))))))

set_option maxRecDepth 4096 in
private lemma cycle20_ok : OrbitValid cycle20 :=
  ⟨by decide, by decide, (joinPath arc20_0_ok (joinPath arc20_1_ok (joinPath arc20_2_ok (joinPath arc20_3_ok (joinPath arc20_4_ok (joinPath arc20_5_ok arc20_6_ok rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20]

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
    (fun _ h => nomatch h))))))))))))))))))))))

private def lifts : List ℕ := [12726, 16506, 16821, 18711, 22176, 22491, 35721, 41076, 44856, 60291, 63756, 69426, 73206, 73521, 78876, 86751, 88641, 98091, 103761, 130221, 134001, 139356, 148806, 160461, 163926, 164241, 168021, 171801, 173691, 179361, 183141, 190701, 192591, 205506, 211176, 217161, 220626, 220941, 230391, 234171, 237951, 239526, 249291, 262206, 262521, 264411, 267876, 271656, 277326, 281106, 281421, 296541, 309771, 311661, 328356, 332451, 337806, 338121, 341901, 347256, 358911, 366471, 370251, 377811, 381591, 385371, 398601, 408051, 419391, 425061, 428841, 436401, 441756, 447741, 456876, 462861, 466326, 470421, 475776, 479556, 479871, 517356, 526806, 530901, 540351, 545706, 547911, 557361, 560826, 561141, 570276, 576261, 583506, 583821, 587601, 589491, 598941, 606501, 608076, 614061, 617526, 617841, 623511, 631071, 634851, 655326, 659106, 664776, 668556, 674226, 678006, 678321, 706671, 708561, 715806, 725571, 746361, 763371, 765261, 787941, 795501, 815976, 823851, 825741, 829521, 834876, 838656, 853776, 857556, 857871, 859761, 863226, 867321, 885906, 890001, 891576, 891891, 914256, 923706, 924021, 927801, 942606, 944811, 961821, 965601, 967176, 967491, 973161, 980721, 993951, 1003401, 1004976, 1010961, 1014741, 1022301, 1024191, 1027971, 1033326, 1056006, 1058211, 1065456]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [12726, 16506, 16821, 18711, 22176, 22491, 35721, 41076, 44856, 60291, 63756, 69426, 73206, 73521, 78876, 86751, 88641, 98091, 103761, 130221, 134001, 139356, 148806]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows22 cycles batch0 [
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,0,51), (15,0,64), (6,0,47), (12,0,16), (18,0,5), (11,0,36), (5,0,71), (4,0,75), (8,0,16), (7,0,14), (17,0,10), (16,0,4), (10,0,65), (9,0,81), (13,0,11), (14,0,105), (20,0,4), (19,0,1), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,46,13), (15,23,116), (6,173,24), (12,132,145), (18,157,164), (11,55,104), (5,274,43), (4,261,27), (8,207,235), (7,46,75), (17,70,84), (16,60,71), (10,181,270), (9,121,200), (13,231,246), (14,152,269), (20,257,265), (19,0,2), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,42,59), (15,136,9), (6,51,104), (12,14,30), (18,268,283), (11,62,112), (5,61,151), (4,148,237), (8,86,114), (7,207,232), (17,260,271), (16,244,255), (10,301,73), (9,42,139), (13,130,146), (14,55,185), (20,177,182), (19,0,3), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,154,34), (6,135,201), (12,187,207), (18,47,57), (11,92,149), (5,38,136), (4,117,213), (8,188,218), (7,233,259), (17,137,146), (16,118,130), (10,75,176), (9,248,28), (13,96,111), (14,129,264), (20,309,316), (19,0,4), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,70,82), (15,75,190), (6,21,88), (12,214,21), (18,90,102), (11,146,216), (5,210,3), (4,162,278), (8,244,277), (7,134,173), (17,11,27), (16,3,12), (10,144,254), (9,111,223), (13,129,153), (14,46,220), (20,3,12), (19,0,5), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,66,45), (15,185,90), (6,96,177), (12,104,127), (18,208,217), (11,152,219), (5,310,113), (4,47,173), (8,119,156), (7,283,21), (17,200,214), (16,178,191), (10,260,61), (9,30,159), (13,21,40), (14,258,133), (20,234,243), (19,0,6), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,12,37), (15,76,47), (6,78,205), (12,1,43), (18,150,171), (11,27,139), (5,157,23), (4,144,5), (8,288,55), (7,186,240), (17,274,290), (16,251,266), (10,271,142), (9,226,100), (13,72,107), (14,145,103), (20,185,193), (19,0,7), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,42,59), (15,6,9), (6,51,190), (12,203,30), (18,279,305), (11,113,235), (5,300,200), (4,154,50), (8,159,216), (7,105,183), (17,30,53), (16,6,28), (10,100,4), (9,280,184), (13,71,113), (14,139,143), (20,10,29), (19,0,8), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,1,21), (15,36,62), (6,20,167), (12,121,164), (18,134,159), (11,177,311), (5,257,177), (4,90,1), (8,82,154), (7,167,238), (17,97,123), (16,69,93), (10,287,205), (9,74,295), (13,307,41), (14,267,309), (20,268,285), (19,0,9), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,9,82), (15,57,160), (6,166,165), (12,81,143), (18,274,6), (11,84,268), (5,184,180), (4,37,32), (8,227,38), (7,242,39), (17,235,270), (16,189,227), (10,187,186), (9,89,87), (13,216,259), (14,126,271), (20,249,273), (19,0,10), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,57,82), (15,189,101), (6,48,57), (12,110,177), (18,17,51), (11,143,2), (5,31,44), (4,83,102), (8,283,96), (7,151,246), (17,110,148), (16,77,108), (10,251,274), (9,253,264), (13,247,306), (14,42,227), (20,275,298), (19,0,11), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,83,67), (15,17,173), (6,95,127), (12,185,49), (18,253,298), (11,227,109), (5,279,6), (4,300,30), (8,25,138), (7,228,38), (17,54,96), (16,14,55), (10,213,257), (9,242,284), (13,151,205), (14,252,174), (20,23,50), (19,0,12), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,44,29), (15,48,7), (6,63,102), (12,102,183), (18,111,147), (11,288,183), (5,238,301), (4,240,302), (8,236,68), (7,277,98), (17,121,161), (16,82,114), (10,77,149), (9,26,101), (13,70,139), (14,94,27), (20,279,302), (19,0,13), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,41,74), (15,159,120), (6,144,191), (12,199,71), (18,223,263), (11,294,189), (5,17,87), (4,129,195), (8,113,222), (7,140,256), (17,298,42), (16,260,291), (10,195,267), (9,270,23), (13,264,26), (14,308,247), (20,195,216), (19,0,14), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,69,13), (15,97,85), (6,110,176), (12,179,59), (18,43,87), (11,46,286), (5,173,264), (4,146,238), (8,270,108), (7,66,198), (17,60,107), (16,15,61), (10,41,133), (9,19,124), (13,263,29), (14,298,279), (20,27,56), (19,0,15), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,71,67), (15,49,82), (6,126,11), (12,112,205), (18,169,219), (11,176,102), (5,185,317), (4,218,38), (8,281,132), (7,30,179), (17,68,119), (16,18,67), (10,207,26), (9,160,279), (13,19,95), (14,179,223), (20,134,160), (19,0,16), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,50,5), (15,65,109), (6,7,98), (12,62,162), (18,249,306), (11,206,142), (5,162,302), (4,187,10), (8,100,240), (7,58,211), (17,259,300), (16,197,254), (10,298,131), (9,44,190), (13,286,56), (14,246,311), (20,256,292), (19,0,17), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,38,37), (15,139,16), (6,25,148), (12,53,166), (18,41,93), (11,21,318), (5,42,242), (4,18,220), (8,59,206), (7,202,59), (17,265,8), (16,201,261), (10,126,3), (9,146,4), (13,114,192), (14,285,117), (20,261,296), (19,0,18), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,62,21), (15,188,95), (6,70,19), (12,136,39), (18,280,32), (11,108,93), (5,294,205), (4,246,152), (8,89,253), (7,276,161), (17,206,269), (16,137,199), (10,79,304), (9,133,33), (13,305,91), (14,195,56), (20,7,48), (19,0,19), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,40,5), (15,183,12), (6,36,66), (12,161,109), (18,175,245), (11,198,256), (5,296,28), (4,105,153), (8,140,60), (7,70,280), (17,46,117), (16,271,45), (10,93,148), (9,195,238), (13,112,217), (14,245,319), (20,212,240), (19,0,20), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,0,51), (15,0,64), (6,0,47), (12,80,16), (18,30,107), (11,249,1), (5,250,320), (4,41,107), (8,66,274), (7,127,43), (17,108,186), (16,33,104), (10,279,33), (9,286,45), (13,37,155), (14,81,177), (20,153,187), (19,0,21), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,28,74), (15,147,24), (6,175,32), (12,60,3), (18,156,231), (11,5,100), (5,82,181), (4,56,150), (8,215,157), (7,55,279), (17,176,256), (16,95,167), (10,120,212), (9,39,145), (13,36,158), (14,66,209), (20,300,19), (19,0,22), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,14,21), (15,5,157), (6,193,76), (12,50,9), (18,244,27), (11,159,277), (5,290,116), (4,208,39), (8,179,124), (7,196,143), (17,181,272), (16,97,174), (10,258,81), (9,140,268), (13,164,285), (14,112,4), (20,304,28), (19,0,23), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows22_sound cycles_valid certificate0

private def batch1 : List ℕ := [160461, 163926, 164241, 168021, 171801, 173691, 179361, 183141, 190701, 192591, 205506, 211176, 217161, 220626, 220941, 230391, 234171, 237951, 239526, 249291, 262206, 262521, 264411]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows22 cycles batch1 [
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,61,37), (15,207,201), (6,170,93), (12,111,83), (18,229,21), (11,10,170), (5,252,143), (4,223,110), (8,116,79), (7,219,185), (17,258,40), (16,154,253), (10,291,184), (9,46,246), (13,149,275), (14,136,122), (20,31,82), (19,0,24), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,25,37), (15,129,138), (6,52,199), (12,130,115), (18,276,63), (11,64,229), (5,106,8), (4,272,180), (8,166,139), (7,115,86), (17,136,229), (16,41,129), (10,45,263), (9,217,130), (13,183,10), (14,52,69), (20,58,109), (19,0,25), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,20,34), (6,135,73), (12,13,207), (18,85,180), (11,69,233), (5,209,117), (4,159,65), (8,39,8), (7,268,241), (17,9,106), (16,218,10), (10,164,72), (9,154,57), (13,68,210), (14,266,286), (20,286,9), (19,0,26), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,66,45), (15,55,90), (6,96,54), (12,139,127), (18,242,34), (11,132,309), (5,165,93), (4,95,16), (8,252,226), (7,23,7), (17,80,172), (16,281,79), (10,30,276), (9,241,174), (13,304,144), (14,101,155), (20,221,269), (19,0,27), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,27,5), (15,84,137), (6,65,33), (12,52,35), (18,100,200), (11,193,49), (5,118,66), (4,26,293), (8,178,165), (7,81,65), (17,139,241), (16,44,134), (10,211,162), (9,24,283), (13,230,69), (14,243,2), (20,158,211), (19,0,28), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,7,29), (15,102,163), (6,150,122), (12,4,215), (18,183,278), (11,218,82), (5,99,53), (4,309,273), (8,284,271), (7,106,92), (17,15,116), (16,222,17), (10,302,259), (9,234,194), (13,199,39), (14,317,97), (20,290,17), (19,0,29), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,33,13), (15,142,19), (6,204,194), (12,97,93), (18,118,213), (11,310,195), (5,30,13), (4,216,203), (8,27,23), (7,194,192), (17,273,64), (16,160,265), (10,261,244), (9,230,216), (13,93,234), (14,216,36), (20,36,94), (19,0,30), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,77,59), (15,174,77), (6,168,172), (12,218,2), (18,272,68), (11,38,259), (5,299,304), (4,151,158), (8,238,242), (7,247,250), (17,29,132), (16,228,26), (10,130,137), (9,308,11), (13,17,175), (14,39,211), (20,293,26), (19,0,31), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,83,67), (15,17,173), (6,95,127), (12,37,49), (18,289,89), (11,156,70), (5,211,256), (4,17,68), (8,90,103), (7,60,74), (17,159,268), (16,49,149), (10,179,222), (9,211,257), (13,181,32), (14,11,241), (20,169,220), (19,0,32), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,63,5), (15,31,198), (6,183,18), (12,213,5), (18,62,168), (11,188,106), (5,193,244), (4,304,43), (8,193,209), (7,87,100), (17,38,144), (16,229,36), (10,272,7), (9,110,165), (13,148,303), (14,91,6), (20,295,34), (19,0,33), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,12,37), (15,25,47), (6,78,162), (12,17,43), (18,204,13), (11,57,22), (5,246,51), (4,191,311), (8,201,241), (7,128,170), (17,234,43), (16,111,225), (10,159,278), (9,52,175), (13,302,176), (14,47,80), (20,318,65), (19,0,34), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,39,21), (15,79,123), (6,133,29), (12,107,135), (18,139,252), (11,147,126), (5,183,10), (4,96,249), (8,231,279), (7,214,257), (17,175,291), (16,56,165), (10,113,266), (9,41,196), (13,198,67), (14,253,21), (20,70,126), (19,0,35), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,60,51), (15,13,98), (6,62,179), (12,72,118), (18,187,2), (11,240,236), (5,214,79), (4,201,71), (8,141,192), (7,158,213), (17,294,115), (16,170,290), (10,188,59), (9,271,156), (13,284,165), (14,71,186), (20,52,118), (19,0,36), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,24,51), (15,151,30), (6,146,71), (12,100,140), (18,228,49), (11,296,303), (5,64,266), (4,252,133), (8,186,256), (7,50,113), (17,180,301), (16,58,173), (10,253,145), (9,142,12), (13,16,203), (14,304,141), (20,73,130), (19,0,37), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,20,13), (15,46,146), (6,28,158), (12,198,24), (18,39,162), (11,301,312), (5,169,55), (4,138,20), (8,67,127), (7,209,265), (17,57,183), (16,237,59), (10,57,262), (9,65,260), (13,213,99), (14,214,40), (20,303,54), (19,0,38), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,6,45), (15,121,58), (6,43,208), (12,192,28), (18,136,258), (11,119,158), (5,56,306), (4,292,230), (8,21,97), (7,41,123), (17,67,198), (16,242,66), (10,196,139), (9,161,94), (13,35,225), (14,249,165), (20,307,62), (19,0,39), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,50,5), (15,152,109), (6,7,184), (12,108,162), (18,295,121), (11,181,226), (5,5,283), (4,228,185), (8,230,31), (7,96,189), (17,133,266), (16,1,125), (10,69,23), (9,252,209), (13,261,162), (14,86,17), (20,231,313), (19,0,40), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,11,51), (15,182,158), (6,178,164), (12,12,85), (18,145,281), (11,237,298), (5,281,259), (4,165,141), (8,162,249), (7,163,245), (17,197,22), (16,62,188), (10,248,225), (9,35,3), (13,196,94), (14,224,192), (20,179,239), (19,0,41), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,79,29), (15,88,72), (6,180,171), (12,90,150), (18,115,240), (11,261,321), (5,161,144), (4,245,227), (8,105,190), (7,24,122), (17,199,26), (16,63,190), (10,219,204), (9,301,291), (13,260,166), (14,79,50), (20,80,148), (19,0,42), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,62,21), (15,59,95), (6,70,92), (12,178,39), (18,19,155), (11,87,184), (5,147,188), (4,288,317), (8,219,41), (7,18,136), (17,86,225), (16,249,84), (10,167,197), (9,15,60), (13,283,189), (14,23,83), (20,312,69), (19,0,43), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,11,51), (15,53,158), (6,178,39), (12,201,85), (18,149,303), (11,292,94), (5,206,305), (4,175,275), (8,225,71), (7,62,195), (17,282,120), (16,124,272), (10,51,158), (9,276,73), (13,145,55), (14,300,146), (20,11,101), (19,0,44), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,8,13), (15,162,56), (6,55,121), (12,91,181), (18,266,113), (11,295,99), (5,303,95), (4,61,167), (8,104,228), (7,220,47), (17,157,299), (16,7,147), (10,173,277), (9,213,302), (13,34,248), (14,210,48), (20,242,2), (19,0,45), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,72,37), (15,178,81), (6,140,9), (12,36,137), (18,44,194), (11,320,135), (5,284,80), (4,25,143), (8,205,49), (7,243,79), (17,35,182), (16,183,34), (10,265,63), (9,112,219), (13,301,218), (14,272,142), (20,64,137), (19,0,46), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows22_sound cycles_valid certificate1

private def batch2 : List ℕ := [267876, 271656, 277326, 281106, 281421, 296541, 309771, 311661, 328356, 332451, 337806, 338121, 341901, 347256, 358911, 366471, 370251, 377811, 381591, 385371, 398601, 408051, 419391]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows22 cycles batch2 [
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,38,37), (15,99,16), (6,25,106), (12,70,166), (18,88,233), (11,52,203), (5,135,267), (4,74,205), (8,263,111), (7,153,284), (17,222,66), (16,72,211), (10,10,146), (9,269,96), (13,33,253), (14,206,89), (20,89,159), (19,0,47), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,81,82), (15,128,69), (6,195,82), (12,196,92), (18,243,92), (11,107,271), (5,94,245), (4,2,161), (8,183,40), (7,204,45), (17,285,134), (16,128,278), (10,192,32), (9,62,210), (13,258,191), (14,29,250), (20,15,106), (19,0,48), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,23,67), (15,172,140), (6,40,156), (12,65,172), (18,184,31), (11,201,44), (5,24,207), (4,229,94), (8,212,80), (7,278,146), (17,232,83), (16,74,223), (10,156,13), (9,55,232), (13,163,89), (14,242,204), (20,93,170), (19,0,49), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,68,29), (15,203,193), (6,4,134), (12,190,96), (18,37,196), (11,252,116), (5,295,186), (4,166,44), (8,144,10), (7,35,206), (17,292,147), (16,131,285), (10,16,218), (9,158,34), (13,90,18), (14,74,57), (20,20,112), (19,0,50), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,64,74), (15,100,92), (6,83,17), (12,77,193), (18,148,4), (11,260,123), (5,81,287), (4,48,259), (8,13,173), (7,197,57), (17,174,21), (16,11,164), (10,143,24), (9,83,275), (13,282,215), (14,287,274), (20,252,16), (19,0,51), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,75,5), (15,3,80), (6,153,132), (12,148,73), (18,181,40), (11,175,73), (5,222,191), (4,108,78), (8,5,181), (7,116,9), (17,125,289), (16,262,117), (10,235,203), (9,169,138), (13,300,244), (14,236,26), (20,320,99), (19,0,52), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,110,34), (6,135,157), (12,58,207), (18,130,304), (11,47,319), (5,60,98), (4,200,234), (8,172,88), (7,13,224), (17,196,61), (16,20,187), (10,242,280), (9,38,77), (13,53,3), (14,106,316), (20,259,38), (19,0,53), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,1,21), (15,125,62), (6,20,45), (12,11,164), (18,210,71), (11,76,29), (5,36,83), (4,172,210), (8,278,194), (7,34,252), (17,77,253), (16,200,76), (10,20,67), (9,243,282), (13,14,273), (14,178,92), (20,79,166), (19,0,54), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,80,13), (15,150,177), (6,81,169), (12,158,123), (18,203,74), (11,9,13), (5,48,189), (4,303,120), (8,207,158), (7,138,75), (17,28,215), (16,140,25), (10,86,221), (9,285,116), (13,108,74), (14,277,1), (20,37,128), (19,0,55), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,39,21), (15,79,123), (6,133,29), (12,170,135), (18,167,50), (11,72,90), (5,108,261), (4,131,282), (8,9,251), (7,42,288), (17,281,158), (16,88,270), (10,76,230), (9,306,164), (13,229,206), (14,19,96), (20,208,306), (19,0,56), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,66,45), (15,8,90), (6,96,14), (12,152,127), (18,299,177), (11,162,196), (5,254,119), (4,147,321), (8,168,128), (7,269,231), (17,37,228), (16,143,35), (10,231,92), (9,72,247), (13,228,209), (14,5,125), (20,41,139), (19,0,57), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,63,5), (15,119,198), (6,183,91), (12,34,5), (18,103,296), (11,168,200), (5,39,226), (4,29,214), (8,42,2), (7,129,85), (17,218,105), (16,27,208), (10,39,216), (9,299,181), (13,125,102), (14,235,31), (20,272,59), (19,0,58), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,24,51), (15,151,30), (6,146,71), (12,165,140), (18,259,146), (11,221,266), (5,311,199), (4,285,174), (8,257,214), (7,187,154), (17,284,168), (16,91,277), (10,217,99), (9,103,289), (13,51,30), (14,59,207), (20,210,311), (19,0,59), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,52,74), (15,87,1), (6,114,61), (12,146,131), (18,80,275), (11,308,39), (5,146,57), (4,294,207), (8,125,98), (7,110,84), (17,45,242), (16,146,43), (10,54,286), (9,166,78), (13,50,38), (14,53,240), (20,46,147), (19,0,60), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,15,5), (15,73,45), (6,89,75), (12,202,195), (18,64,264), (11,165,250), (5,109,84), (4,306,284), (8,65,51), (7,137,126), (17,112,6), (16,207,110), (10,88,71), (9,76,50), (13,31,27), (14,76,34), (20,95,191), (19,0,61), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,20,13), (15,131,146), (6,28,35), (12,20,24), (18,77,286), (11,280,66), (5,15,33), (4,183,193), (8,196,202), (7,244,248), (17,247,142), (16,37,240), (10,147,161), (9,266,278), (13,195,197), (14,41,64), (20,280,75), (19,0,62), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,65,59), (15,161,195), (6,198,16), (12,147,155), (18,234,142), (11,6,140), (5,293,1), (4,115,149), (8,123,136), (7,4,12), (17,303,210), (16,98,2), (10,9,46), (9,61,93), (13,124,128), (14,189,239), (20,218,1), (19,0,63), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,71,67), (15,4,82), (6,126,174), (12,191,205), (18,251,161), (11,130,282), (5,203,271), (4,298,60), (8,265,286), (7,108,139), (17,131,39), (16,216,123), (10,58,135), (9,255,2), (13,281,292), (14,163,256), (20,100,204), (19,0,64), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,32,29), (15,35,132), (6,87,152), (12,106,125), (18,110,20), (11,192,24), (5,160,247), (4,239,8), (8,184,210), (7,172,199), (17,194,104), (16,280,186), (10,240,17), (9,40,143), (13,211,223), (14,296,127), (20,33,144), (19,0,65), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,76,74), (15,68,184), (6,58,131), (12,8,33), (18,265,178), (11,243,91), (5,112,229), (4,178,287), (8,113,148), (7,225,256), (17,263,167), (16,42,259), (10,107,220), (9,152,251), (13,143,161), (14,131,292), (20,288,87), (19,0,66), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,23,67), (15,172,140), (6,40,156), (12,134,172), (18,214,137), (11,124,8), (5,269,134), (4,266,130), (8,281,47), (7,117,179), (17,25,251), (16,103,23), (10,119,297), (9,6,198), (13,194,219), (14,315,260), (20,223,24), (19,0,67), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,8,13), (15,28,56), (6,55,207), (12,129,181), (18,7,230), (11,275,191), (5,163,73), (4,103,12), (8,234,18), (7,254,25), (17,33,264), (16,107,32), (10,256,172), (9,114,18), (13,12,52), (14,38,72), (20,224,32), (19,0,68), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,58,67), (15,124,205), (6,155,138), (12,84,141), (18,179,108), (11,121,68), (5,21,313), (4,225,196), (8,11,102), (7,121,218), (17,230,156), (16,287,219), (10,174,153), (9,95,67), (13,106,156), (14,158,265), (20,45,165), (19,0,69), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows22_sound cycles_valid certificate2

private def batch3 : List ℕ := [425061, 428841, 436401, 441756, 447741, 456876, 462861, 466326, 470421, 475776, 479556, 479871, 517356, 526806, 530901, 540351, 545706, 547911, 557361, 560826, 561141, 570276, 576261]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows22 cycles batch3 [
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,0,51), (15,167,64), (6,0,2), (12,159,16), (18,117,45), (11,213,179), (5,270,273), (4,127,132), (8,43,142), (7,212,10), (17,170,102), (16,232,163), (10,134,138), (9,88,90), (13,297,47), (14,54,217), (20,114,225), (19,0,70), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,46,13), (15,199,116), (6,173,187), (12,76,145), (18,270,209), (11,270,244), (5,233,248), (4,63,87), (8,259,72), (7,260,68), (17,239,166), (16,289,230), (10,1,22), (9,183,206), (13,227,280), (14,201,77), (20,49,173), (19,0,71), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,49,21), (15,44,2), (6,100,143), (12,119,200), (18,287,224), (11,58,56), (5,137,202), (4,254,308), (8,110,217), (7,73,193), (17,55,296), (16,113,57), (10,48,109), (9,69,136), (13,88,152), (14,172,104), (20,228,53), (19,0,72), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,78,45), (15,194,180), (6,68,129), (12,99,186), (18,105,48), (11,144,161), (5,288,59), (4,267,35), (8,266,101), (7,6,131), (17,124,65), (16,172,116), (10,199,289), (9,137,220), (13,87,157), (14,167,144), (20,74,198), (19,0,73), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,16,74), (15,134,153), (6,206,74), (12,64,157), (18,153,98), (11,234,272), (5,321,122), (4,54,181), (8,169,12), (7,239,78), (17,255,195), (16,292,250), (10,281,83), (9,53,173), (13,180,243), (14,275,305), (20,55,180), (19,0,74), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,4,59), (15,103,165), (6,136,44), (12,168,69), (18,135,83), (11,53,110), (5,105,272), (4,318,179), (8,255,112), (7,226,77), (17,75,23), (16,119,75), (10,300,157), (9,212,68), (13,105,185), (14,102,200), (20,138,267), (19,0,75), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,27,5), (15,40,137), (6,65,197), (12,138,35), (18,185,140), (11,145,222), (5,139,22), (4,113,310), (8,160,26), (7,166,22), (17,204,155), (16,247,195), (10,64,264), (9,144,10), (13,193,270), (14,222,49), (20,122,246), (19,0,76), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,75,5), (15,175,80), (6,153,85), (12,163,73), (18,226,186), (11,204,290), (5,308,213), (4,160,62), (8,204,83), (7,63,234), (17,85,41), (16,121,83), (10,128,29), (9,293,207), (13,226,8), (14,150,314), (20,142,274), (19,0,77), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,33,13), (15,104,19), (6,204,151), (12,176,93), (18,199,151), (11,262,35), (5,47,291), (4,296,224), (8,6,176), (7,270,157), (17,24,288), (16,65,22), (10,112,40), (9,9,256), (13,49,142), (14,197,85), (20,315,127), (19,0,78), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,61,37), (15,33,201), (6,170,137), (12,156,83), (18,18,284), (11,17,138), (5,198,149), (4,312,269), (8,166,52), (7,205,86), (17,94,50), (16,122,89), (10,268,215), (9,82,27), (13,48,147), (14,187,118), (20,146,283), (19,0,79), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,67,34), (6,135,113), (12,74,207), (18,173,141), (11,74,209), (5,154,121), (4,255,221), (8,91,273), (7,255,156), (17,154,118), (16,182,145), (10,136,98), (9,179,157), (13,279,73), (14,12,281), (20,86,219), (19,0,80), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,18,45), (15,176,148), (6,15,203), (12,169,98), (18,292,250), (11,81,215), (5,253,232), (4,140,111), (8,252,149), (7,111,7), (17,32,295), (16,68,31), (10,252,227), (9,118,84), (13,179,265), (14,238,198), (20,317,133), (19,0,81), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,48,37), (15,155,111), (6,202,99), (12,46,15), (18,239,227), (11,12,251), (5,14,192), (4,236,88), (8,201,161), (7,217,170), (17,188,173), (16,196,179), (10,66,233), (9,231,85), (13,178,299), (14,183,121), (20,98,232), (19,0,82), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,35,67), (15,10,18), (6,10,149), (12,40,18), (18,33,24), (11,164,101), (5,227,123), (4,77,291), (8,163,130), (7,53,17), (17,193,185), (16,198,185), (10,206,104), (9,305,225), (13,296,135), (14,226,237), (20,103,237), (19,0,83), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,76,74), (15,156,184), (6,58,8), (12,57,33), (18,3,302), (11,223,182), (5,278,204), (4,215,139), (8,247,220), (7,261,237), (17,138,130), (16,136,132), (10,190,118), (9,31,267), (13,122,254), (14,268,320), (20,260,111), (19,0,84), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,62,21), (15,11,95), (6,70,56), (12,48,39), (18,94,91), (11,43,25), (5,172,140), (4,51,22), (8,200,189), (7,97,89), (17,145,141), (16,137,135), (10,15,304), (9,133,104), (13,242,91), (14,321,120), (20,264,115), (19,0,85), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,6,45), (15,164,58), (6,43,42), (12,29,28), (18,221,220), (11,129,128), (5,316,315), (4,67,66), (8,74,73), (7,28,27), (17,213,212), (16,205,204), (10,170,169), (9,189,188), (13,241,97), (14,310,156), (20,108,254), (19,0,86), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,68,29), (15,78,193), (6,4,13), (12,94,96), (18,114,116), (11,167,173), (5,77,89), (4,242,257), (8,50,58), (7,216,221), (17,276,279), (16,267,268), (10,70,78), (9,307,17), (13,103,249), (14,283,153), (20,145,305), (19,0,87), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,53,59), (15,149,106), (6,23,60), (12,89,101), (18,207,212), (11,313,14), (5,282,27), (4,81,142), (8,7,28), (7,52,71), (17,283,286), (16,269,275), (10,209,273), (9,107,168), (13,224,86), (14,16,255), (20,149,310), (19,0,88), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,17,59), (15,71,43), (6,105,161), (12,116,128), (18,246,256), (11,34,80), (5,133,215), (4,126,204), (8,64,84), (7,251,274), (17,162,171), (16,144,153), (10,275,36), (9,265,32), (13,257,126), (14,248,213), (20,172,6), (19,0,89), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,14,21), (15,181,157), (6,193,38), (12,210,9), (18,58,66), (11,41,86), (5,239,318), (4,9,97), (8,219,246), (7,102,136), (17,44,48), (16,30,39), (10,74,160), (9,203,274), (13,159,13), (14,164,123), (20,91,235), (19,0,90), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,2,5), (15,144,166), (6,123,1), (12,113,133), (18,38,52), (11,187,254), (5,19,152), (4,280,92), (8,15,56), (7,88,135), (17,169,184), (16,148,162), (10,91,223), (9,51,177), (13,85,251), (14,289,9), (20,174,14), (19,0,91), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,25,37), (15,86,138), (6,52,154), (12,75,115), (18,86,104), (11,278,42), (5,58,220), (4,73,232), (8,205,261), (7,26,79), (17,293,4), (16,274,286), (10,175,14), (9,277,135), (13,177,44), (14,100,182), (20,154,319), (19,0,92), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows22_sound cycles_valid certificate3

private def batch4 : List ℕ := [583506, 583821, 587601, 589491, 598941, 606501, 608076, 614061, 617526, 617841, 623511, 631071, 634851, 655326, 659106, 664776, 668556, 674226, 678006, 678321, 706671, 708561, 715806]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows22 cycles batch4 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,34,82), (15,32,130), (6,103,30), (12,6,56), (18,294,9), (11,61,180), (5,190,62), (4,53,256), (8,183,245), (7,282,45), (17,246,267), (16,210,238), (10,96,299), (9,236,129), (13,140,15), (14,171,299), (20,119,281), (19,0,93), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,31,45), (15,145,21), (6,189,108), (12,117,151), (18,101,124), (11,65,185), (5,286,168), (4,262,145), (8,63,120), (7,145,208), (17,122,140), (16,96,115), (10,224,102), (9,170,56), (13,28,212), (14,73,212), (20,25,196), (19,0,94), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,75,5), (15,175,80), (6,153,85), (12,19,73), (18,257,285), (11,125,248), (5,241,142), (4,194,99), (8,272,48), (7,200,262), (17,187,209), (16,152,176), (10,85,305), (9,261,172), (13,256,150), (14,215,67), (20,282,131), (19,0,95), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,55,29), (15,191,105), (6,34,182), (12,194,25), (18,36,60), (11,155,287), (5,219,125), (4,163,76), (8,94,164), (7,227,1), (17,63,92), (16,38,64), (10,182,89), (9,167,75), (13,222,115), (14,280,157), (20,97,255), (19,0,96), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,42,59), (15,52,9), (6,51,27), (12,188,30), (18,131,160), (11,304,137), (5,104,63), (4,313,279), (8,45,133), (7,64,160), (17,71,100), (16,40,73), (10,6,284), (9,250,215), (13,46,240), (14,10,261), (20,102,266), (19,0,97), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,47,67), (15,112,113), (6,185,186), (12,7,88), (18,144,176), (11,95,276), (5,11,12), (4,188,189), (8,182,282), (7,178,271), (17,202,238), (16,156,193), (10,53,56), (9,147,149), (13,208,109), (14,294,295), (20,289,150), (19,0,98), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,31,45), (15,15,21), (6,189,196), (12,86,151), (18,109,143), (11,117,306), (5,208,217), (4,270,276), (8,131,223), (7,44,159), (17,203,240), (16,158,194), (10,27,38), (9,106,115), (13,278,184), (14,154,170), (20,181,44), (19,0,99), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,52,74), (15,171,1), (6,114,141), (12,47,131), (18,158,198), (11,214,89), (5,243,280), (4,59,101), (8,36,145), (7,281,93), (17,19,59), (16,282,21), (10,101,151), (9,13,63), (13,64,267), (14,259,13), (20,163,21), (19,0,100), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,16,74), (15,93,153), (6,206,37), (12,82,157), (18,206,237), (11,265,153), (5,96,155), (4,104,164), (8,87,198), (7,190,8), (17,211,254), (16,161,202), (10,168,226), (9,192,245), (13,101,7), (14,193,270), (20,184,51), (19,0,101), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,12,37), (15,202,47), (6,78,119), (12,175,43), (18,15,53), (11,273,163), (5,197,255), (4,307,52), (8,250,76), (7,37,164), (17,91,127), (16,46,87), (10,288,35), (9,127,180), (13,295,207), (14,98,188), (20,107,278), (19,0,102), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,39,21), (15,27,123), (6,133,192), (12,41,135), (18,248,300), (11,31,264), (5,126,223), (4,212,299), (8,278,117), (7,124,252), (17,31,76), (16,284,29), (10,243,19), (9,120,202), (13,190,104), (14,312,135), (20,167,30), (19,0,103), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,44,29), (15,94,7), (6,63,145), (12,87,183), (18,262,10), (11,150,75), (5,37,171), (4,84,211), (8,129,267), (7,236,76), (17,160,208), (16,109,151), (10,294,108), (9,297,131), (13,45,262), (14,276,166), (20,42,222), (19,0,104), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,3,74), (15,122,60), (6,31,124), (12,209,105), (18,122,166), (11,210,148), (5,309,145), (4,14,171), (8,53,191), (7,287,142), (17,227,278), (16,166,215), (10,165,308), (9,99,240), (13,277,202), (14,113,18), (20,297,164), (19,0,105), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,44,29), (15,179,7), (6,63,26), (12,54,183), (18,269,29), (11,205,207), (5,275,221), (4,91,28), (8,197,85), (7,148,20), (17,245,297), (16,171,236), (10,94,43), (9,239,182), (13,294,232), (14,43,114), (20,194,72), (19,0,106), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,3,74), (15,208,60), (6,31,209), (12,182,105), (18,128,191), (11,257,274), (5,235,195), (4,24,297), (8,125,14), (7,201,84), (17,302,62), (16,239,293), (10,282,239), (9,21,290), (13,221,172), (14,191,278), (20,129,321), (19,0,107), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,30,59), (15,37,133), (6,77,69), (12,45,189), (18,61,129), (11,20,51), (5,166,158), (4,248,233), (8,159,61), (7,275,183), (17,252,7), (16,175,248), (10,238,229), (9,8,304), (13,121,65), (14,95,228), (20,197,78), (19,0,108), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,73,21), (15,70,187), (6,46,50), (12,173,114), (18,218,290), (11,78,120), (5,120,127), (4,184,190), (8,82,275), (7,33,238), (17,3,81), (16,243,5), (10,105,116), (9,123,132), (13,43,298), (14,232,90), (20,132,5), (19,0,109), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,15,5), (15,115,45), (6,89,117), (12,38,195), (18,152,225), (11,172,224), (5,54,92), (4,85,123), (8,115,29), (7,118,31), (17,261,20), (16,177,257), (10,68,95), (9,117,155), (13,239,200), (14,132,28), (20,202,85), (19,0,110), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,60,51), (15,143,98), (6,62,94), (12,167,118), (18,11,79), (11,225,297), (5,2,65), (4,15,79), (8,37,248), (7,181,90), (17,12,93), (16,246,13), (10,245,303), (9,208,259), (13,174,134), (14,263,205), (20,140,13), (19,0,111), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,56,13), (15,38,206), (6,142,181), (12,55,211), (18,125,201), (11,230,302), (5,110,175), (4,226,286), (8,196,121), (7,29,248), (17,201,277), (16,120,192), (10,52,111), (9,151,197), (13,62,23), (14,180,111), (20,61,245), (19,0,112), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,14,21), (15,50,157), (6,193,118), (12,32,9), (18,99,192), (11,18,178), (5,90,297), (4,57,268), (8,70,35), (7,155,112), (17,226,1), (16,127,214), (10,163,49), (9,102,292), (13,138,120), (14,306,149), (20,67,263), (19,0,113), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,78,45), (15,66,180), (6,68,6), (12,208,186), (18,182,267), (11,45,211), (5,67,285), (4,19,243), (8,175,147), (7,180,152), (17,103,192), (16,9,101), (10,249,155), (9,294,204), (13,100,84), (14,61,231), (20,189,83), (19,0,114), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,2,5), (15,14,166), (6,123,80), (12,144,133), (18,75,170), (11,166,15), (5,196,128), (4,320,264), (8,151,134), (7,133,109), (17,47,143), (16,258,47), (10,180,121), (9,258,199), (13,61,54), (14,128,33), (20,152,43), (19,0,115), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows22_sound cycles_valid certificate4

private def batch5 : List ℕ := [725571, 746361, 763371, 765261, 787941, 795501, 815976, 823851, 825741, 829521, 834876, 838656, 853776, 857556, 857871, 859761, 863226, 867321, 885906, 890001, 891576, 891891, 914256]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows22 cycles batch5 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,70,82), (15,200,190), (6,21,12), (12,23,21), (18,288,81), (11,317,202), (5,187,176), (4,46,40), (8,269,268), (7,125,119), (17,244,34), (16,133,235), (10,127,115), (9,272,262), (13,81,79), (14,82,58), (20,71,277), (19,0,116), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,154,34), (6,135,201), (12,187,207), (18,247,57), (11,316,255), (5,249,32), (4,3,106), (8,1,32), (7,132,165), (17,137,249), (16,20,130), (10,183,280), (9,38,148), (13,293,3), (14,234,60), (20,201,110), (19,0,117), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,12,37), (15,76,47), (6,78,205), (12,1,43), (18,54,171), (11,247,245), (5,46,236), (4,33,222), (8,95,152), (7,80,144), (17,274,90), (16,139,266), (10,55,241), (9,5,201), (13,274,308), (14,244,208), (20,84,301), (19,0,118), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,77,59), (15,91,77), (6,168,84), (12,174,2), (18,133,254), (11,279,283), (5,26,225), (4,315,199), (8,199,262), (7,103,174), (17,150,275), (16,24,141), (10,154,31), (9,224,108), (13,237,266), (14,318,288), (20,206,120), (19,0,119), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,9,82), (15,57,160), (6,166,165), (12,81,143), (18,172,6), (11,305,48), (5,74,70), (4,253,250), (8,39,135), (7,149,241), (17,235,58), (16,92,227), (10,295,293), (9,191,187), (13,118,169), (14,230,68), (20,151,66), (19,0,120), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,15,5), (15,115,45), (6,89,117), (12,122,195), (18,189,23), (11,96,194), (5,298,16), (4,119,156), (8,178,285), (7,253,65), (17,52,191), (16,207,53), (10,34,71), (9,76,119), (13,272,27), (14,203,99), (20,22,251), (19,0,121), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,54,45), (15,169,209), (6,130,22), (12,171,67), (18,35,188), (11,85,241), (5,265,97), (4,192,13), (8,34,174), (7,99,249), (17,69,223), (16,217,70), (10,283,110), (9,221,49), (13,291,63), (14,140,194), (20,230,162), (19,0,122), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,56,13), (15,126,206), (6,142,59), (12,103,211), (18,163,16), (11,212,60), (5,276,148), (4,271,136), (8,44,195), (7,69,230), (17,82,237), (16,220,80), (10,140,5), (9,29,218), (13,42,127), (14,7,137), (20,35,271), (19,0,123), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,38,37), (15,139,16), (6,25,148), (12,53,166), (18,238,93), (11,238,97), (5,258,132), (4,235,114), (8,153,17), (7,94,258), (17,265,111), (16,102,261), (10,228,106), (9,237,126), (13,6,92), (14,87,218), (20,157,90), (19,0,124), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,81,82), (15,170,69), (6,195,128), (12,180,92), (18,97,255), (11,299,171), (5,212,111), (4,176,69), (8,77,237), (7,162,19), (17,16,178), (16,159,19), (10,90,307), (9,20,235), (13,236,22), (14,225,78), (20,104,18), (19,0,125), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,1), (3,26,21), (15,108,26), (6,163,111), (12,160,78), (18,222,76), (11,54,267), (5,40,289), (4,186,109), (8,231,118), (7,82,257), (17,89,250), (16,226,86), (10,247,178), (9,91,1), (13,235,25), (14,219,109), (20,236,176), (19,0,126), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,71,67), (15,135,82), (6,126,86), (12,79,205), (18,72,235), (11,111,4), (5,314,260), (4,121,64), (8,163,46), (7,141,17), (17,151,5), (16,283,142), (10,117,62), (9,185,141), (13,173,255), (14,45,273), (20,186,121), (19,0,127), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,81,82), (15,41,69), (6,195,5), (12,149,92), (18,106,277), (11,23,293), (5,129,164), (4,182,202), (8,150,62), (7,61,264), (17,101,280), (16,231,100), (10,214,236), (9,263,287), (13,188,289), (14,301,24), (20,247,183), (19,0,128), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,43,45), (15,74,118), (6,160,188), (12,68,216), (18,261,138), (11,79,33), (5,88,130), (4,112,157), (8,74,276), (7,114,27), (17,165,36), (16,288,157), (10,80,129), (9,59,105), (13,117,220), (14,134,202), (20,190,124), (19,0,129), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,40,5), (15,183,12), (6,36,66), (12,161,109), (18,70,245), (11,83,40), (5,194,240), (4,314,45), (8,230,155), (7,266,189), (17,46,219), (16,168,45), (10,200,246), (9,288,25), (13,5,119), (14,35,107), (20,113,40), (19,0,130), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,19,29), (15,197,39), (6,120,159), (12,124,63), (18,154,26), (11,115,71), (5,174,231), (4,289,23), (8,50,264), (7,2,221), (17,233,98), (16,54,224), (10,290,37), (9,193,244), (13,271,83), (14,110,196), (20,227,171), (19,0,131), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,68,29), (15,117,193), (6,4,53), (12,142,96), (18,202,67), (11,174,141), (5,18,100), (4,11,89), (8,105,33), (7,203,122), (17,109,287), (16,234,106), (10,44,114), (9,47,128), (13,4,123), (14,30,147), (20,250,188), (19,0,132), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,25,37), (15,42,138), (6,52,112), (12,154,115), (18,165,42), (11,231,217), (5,78,178), (4,155,258), (8,185,122), (7,104,36), (17,51,236), (16,169,52), (10,25,125), (9,79,171), (13,136,245), (14,84,221), (20,116,47), (19,0,133), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,0,51), (15,83,64), (6,0,125), (12,44,16), (18,236,127), (11,199,232), (5,69,262), (4,265,137), (8,225,187), (7,235,195), (17,190,78), (16,0,181), (10,185,65), (9,0,205), (13,187,11), (14,251,233), (20,200,141), (19,0,134), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,42,59), (15,6,9), (6,51,190), (12,61,30), (18,211,95), (11,258,314), (5,124,20), (4,86,295), (8,30,287), (7,150,107), (17,135,14), (16,244,126), (10,177,73), (9,42,254), (13,2,146), (14,307,313), (20,57,314), (19,0,135), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,21), (3,25,37), (15,129,138), (6,52,199), (12,130,115), (18,174,63), (11,285,11), (5,319,228), (4,168,70), (8,263,229), (7,15,284), (17,136,18), (16,245,129), (10,152,50), (9,303,229), (13,78,214), (14,161,175), (20,258,205), (19,0,136), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,22,82), (15,20,34), (6,135,73), (12,13,207), (18,293,180), (11,291,16), (5,103,7), (4,49,277), (8,137,109), (7,175,147), (17,9,207), (16,118,10), (10,269,176), (9,248,163), (13,269,111), (14,62,88), (20,178,123), (19,0,137), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,42,59), (15,96,9), (6,51,64), (12,26,30), (18,216,120), (11,315,103), (5,45,72), (4,93,118), (8,99,107), (7,49,56), (17,216,113), (16,6,206), (10,292,4), (9,280,298), (13,252,113), (14,70,254), (20,207,156), (19,0,138), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows22_sound cycles_valid certificate5

private def batch6 : List ℕ := [923706, 924021, 927801, 942606, 944811, 961821, 965601, 967176, 967491, 973161, 980721, 993951, 1003401, 1004976, 1010961, 1014741, 1022301, 1024191, 1027971, 1033326, 1056006, 1058211, 1065456]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows22 cycles batch6 [
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,27,5), (15,168,137), (6,65,109), (12,22,35), (18,8,215), (11,133,284), (5,251,4), (4,251,316), (8,54,78), (7,191,215), (17,224,129), (16,8,212), (10,123,191), (9,66,150), (13,77,238), (14,115,63), (20,209,161), (19,0,139), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,24,51), (15,63,30), (6,146,200), (12,126,140), (18,123,28), (11,136,289), (5,35,115), (4,134,209), (8,211,239), (7,40,67), (17,99,306), (16,184,99), (10,237,2), (9,296,71), (13,268,137), (14,20,282), (20,125,81), (19,0,140), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,69,13), (15,97,85), (6,110,176), (12,31,59), (18,282,190), (11,197,28), (5,307,86), (4,72,170), (8,143,170), (7,95,130), (17,163,74), (16,256,155), (10,103,201), (9,97,186), (13,204,66), (14,169,151), (20,68,8), (19,0,141), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,83,67), (15,107,173), (6,95,3), (12,10,49), (18,197,112), (11,98,307), (5,29,201), (4,241,98), (8,258,19), (7,171,223), (17,243,153), (16,14,233), (10,82,257), (9,242,109), (13,24,205), (14,199,291), (20,214,175), (19,0,142), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,60,51), (15,13,98), (6,62,179), (12,72,118), (18,82,2), (11,134,19), (5,107,292), (4,100,281), (8,233,4), (7,48,101), (17,294,217), (16,81,290), (10,296,166), (9,70,249), (13,186,59), (14,176,284), (20,253,215), (19,0,143), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,50,5), (15,152,109), (6,7,184), (12,108,162), (18,193,121), (11,67,3), (5,224,182), (4,124,80), (8,42,126), (7,3,85), (17,133,56), (16,197,125), (10,171,131), (9,44,300), (13,171,56), (14,190,124), (20,135,105), (19,0,144), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,11,51), (15,182,158), (6,178,164), (12,12,85), (18,46,281), (11,131,77), (5,179,153), (4,58,31), (8,257,57), (7,54,154), (17,197,126), (16,263,188), (10,42,12), (9,153,125), (13,98,290), (14,15,290), (20,77,39), (19,0,145), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,11), (3,79,29), (15,88,72), (6,180,171), (12,90,150), (18,12,240), (11,154,105), (5,50,34), (4,135,122), (8,197,3), (7,229,20), (17,199,128), (16,264,190), (10,8,306), (9,113,92), (13,170,60), (14,181,160), (20,287,241), (19,0,146), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,76,74), (15,196,184), (6,58,49), (12,184,33), (18,126,55), (11,160,114), (5,156,138), (4,21,4), (8,75,167), (7,83,184), (17,79,305), (16,136,78), (10,132,118), (9,31,14), (13,58,254), (14,93,65), (20,203,168), (19,0,147), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,17,59), (15,22,43), (6,105,115), (12,51,128), (18,59,301), (11,246,220), (5,85,102), (4,247,263), (8,106,203), (7,169,267), (17,13,262), (16,85,16), (10,84,97), (9,22,43), (13,250,160), (14,297,3), (20,262,226), (19,0,148), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,23,67), (15,89,140), (6,40,72), (12,95,172), (18,69,14), (11,37,32), (5,312,49), (4,116,177), (8,243,69), (7,273,91), (17,149,88), (16,203,138), (10,141,189), (9,228,273), (13,116,20), (14,262,37), (20,143,117), (19,0,149), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,53,59), (15,192,106), (6,23,97), (12,212,101), (18,22,271), (11,242,281), (5,159,277), (4,206,6), (8,123,260), (7,176,12), (17,220,164), (16,269,209), (10,150,273), (9,107,227), (13,168,86), (14,148,8), (20,88,60), (19,0,150), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,40,5), (15,54,12), (6,36,147), (12,206,109), (18,119,65), (11,63,127), (5,41,218), (4,42,217), (8,81,224), (7,11,168), (17,231,177), (16,271,221), (10,285,148), (9,195,54), (13,288,217), (14,184,130), (20,92,63), (19,0,151), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,23,67), (15,172,140), (6,40,156), (12,65,172), (18,78,31), (11,88,157), (5,237,101), (4,125,301), (8,25,177), (7,188,38), (17,232,179), (16,273,223), (10,255,124), (9,162,16), (13,57,287), (14,32,303), (20,299,270), (19,0,152), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,46,13), (15,114,116), (6,173,101), (12,27,145), (18,132,84), (11,186,269), (5,268,167), (4,231,128), (8,213,93), (7,120,286), (17,49,304), (16,94,51), (10,18,232), (9,80,281), (13,154,80), (14,159,162), (20,276,248), (19,0,153), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,7), (3,4,59), (15,141,165), (6,136,79), (12,153,69), (18,291,241), (11,239,7), (5,230,141), (4,169,82), (8,146,22), (7,182,51), (17,114,73), (16,150,112), (10,202,122), (9,178,98), (13,75,9), (14,293,14), (20,213,192), (19,0,154), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,17), (3,10,67), (15,204,51), (6,67,41), (12,197,120), (18,1,260), (11,30,151), (5,131,91), (4,34,305), (8,281,171), (7,285,179), (17,248,205), (16,276,241), (10,250,208), (9,64,7), (13,233,182), (14,257,44), (20,96,76), (19,0,155), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,3), (3,75,5), (15,3,80), (6,153,132), (12,148,73), (18,73,40), (11,59,190), (5,114,76), (4,319,290), (8,100,280), (7,16,211), (17,125,87), (16,152,117), (10,28,305), (9,261,233), (13,201,150), (14,25,138), (20,217,199), (19,0,156), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,19), (3,36,51), (15,29,127), (6,116,107), (12,66,204), (18,232,205), (11,118,253), (5,68,52), (4,260,244), (8,24,208), (7,72,263), (17,189,152), (16,213,180), (10,210,193), (9,58,36), (13,133,76), (14,173,302), (20,155,136), (19,0,157), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,5), (3,64,74), (15,186,92), (6,83,90), (12,42,193), (18,56,25), (11,208,26), (5,216,234), (4,274,283), (8,180,92), (7,5,210), (17,257,221), (16,279,252), (10,47,60), (9,122,134), (13,132,82), (14,168,22), (20,308,291), (19,0,158), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,13), (3,80,13), (15,150,177), (6,81,169), (12,158,123), (18,96,74), (11,228,122), (5,263,75), (4,198,7), (8,20,254), (7,32,272), (17,28,2), (16,48,25), (10,194,11), (9,86,214), (13,1,276), (14,75,116), (20,238,229), (19,0,159), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,15), (3,57,82), (15,61,101), (6,48,139), (12,217,177), (18,297,273), (11,263,169), (5,25,170), (4,55,197), (8,1,232), (7,222,165), (17,95,72), (16,105,90), (10,87,234), (9,222,48), (13,167,141), (14,51,108), (20,294,284), (19,0,160), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,9), (3,66,45), (15,8,90), (6,96,14), (12,152,127), (18,195,177), (11,50,300), (5,150,9), (4,36,219), (8,266,221), (7,177,131), (17,37,17), (16,50,35), (10,21,198), (9,176,37), (13,131,110), (14,119,229), (20,244,233), (19,0,161), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows22_sound cycles_valid certificate6

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows rows0 (append_rows rows1 rows2)) (append_rows (append_rows rows3 rows4) (append_rows rows5 rows6)))

end PascalColumnTwentyTwo

open PascalColumnTwentyTwo

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := allRows
