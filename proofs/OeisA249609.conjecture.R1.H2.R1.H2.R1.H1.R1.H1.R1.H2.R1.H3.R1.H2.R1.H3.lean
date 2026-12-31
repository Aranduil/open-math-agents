import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387451

/-!
# Even digit weight in column 23 for 136 residues of 3240 r + 209

Write the falling factorial in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 23! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 2992 nonzero starting fractions
lie on 132 cycles. The kernel checks all 4181 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece is paired with its proof of validity. The general verifier is adapted from
the column 22 argument in PR 386609. The cycle tables and references
below are specific to this column 23 statement.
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
  | r :: rs, ws :: wss => checkRow23 orbs (3240 * r + 209 - 90) ws && checkRows23 orbs rs wss
  | _, _ => false

private theorem checkRows23_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows23 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows23, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow23_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows23_sound horbs h.2 r hr'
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


private def cycle0 : Orbit := (23, 15, [
  (1,7,1), (2,14,1), (3,5,0), (4,10,0),
  (5,20,0), (6,17,1), (7,11,0), (8,22,0),
  (9,21,1), (10,19,0), (11,15,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle0 : {o : Orbit // OrbitValid o} :=
  ⟨cycle0, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle0_ok : OrbitValid cycle0 := checkedCycle0.property

private def cycle1 : Orbit := (7436429, 3998639, [
  (119,1310131,1), (360,118763,0), (479,340162,0), (720,3351993,1),
  (839,4866684,1), (1080,5615254,0), (1199,3573392,0), (1440,4968608,0),
  (1559,7129945,0), (1800,3028670,0), (1919,2926746,0), (2160,4645285,0),
  (2279,5190007,1), (2520,2058701,1), (2639,4543361,1), (2880,1735378,1),
  (2999,2603423,0), (3240,765409,1), (3359,4220038,0), (3600,5291931,1),
  (3719,1633454,1), (3960,3998639,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (231905038365, 201178594063, [
  (8759,114998314154,1), (83160,201178594063,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property

private def cycle3 : Orbit := (231905038365, 173679972913, [
  (38999,155329625174,0), (83160,173679972913,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle3 : {o : Orbit // OrbitValid o} :=
  ⟨cycle3, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle3_ok : OrbitValid cycle3 := checkedCycle3.property

private def cycle4 : Orbit := (231905038365, 18771073768, [
  (54119,84749830889,1), (83160,18771073768,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle4 : {o : Orbit // OrbitValid o} :=
  ⟨cycle4, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle4_ok : OrbitValid cycle4 := checkedCycle4.property

private def cycle5 : Orbit := (231905038365, 204845076883, [
  (76799,215826591704,0), (83160,204845076883,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle5 : {o : Orbit // OrbitValid o} :=
  ⟨cycle5, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle5_ok : OrbitValid cycle5 := checkedCycle5.property

private def cycle6 : Orbit := (231905038365, 132432041188, [
  (1199,205743763949,0), (83160,132432041188,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle6 : {o : Orbit // OrbitValid o} :=
  ⟨cycle6, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle6_ok : OrbitValid cycle6 := checkedCycle6.property

private def cycle7 : Orbit := (231905038365, 115016247793, [
  (31439,4087208849,0), (83160,115016247793,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle7 : {o : Orbit // OrbitValid o} :=
  ⟨cycle7, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle7_ok : OrbitValid cycle7 := checkedCycle7.property

private def cycle8 : Orbit := (231905038365, 138848386123, [
  (16319,225909419459,0), (83160,138848386123,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle8 : {o : Orbit // OrbitValid o} :=
  ⟨cycle8, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle8_ok : OrbitValid cycle8 := checkedCycle8.property

private def cycle9 : Orbit := (231905038365, 16021211653, [
  (23879,64584175379,1), (83160,16021211653,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle9 : {o : Orbit // OrbitValid o} :=
  ⟨cycle9, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle9_ok : OrbitValid cycle9 := checkedCycle9.property

private def cycle10 : Orbit := (231905038365, 168180248683, [
  (61679,185578108439,1), (83160,168180248683,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle10 : {o : Orbit // OrbitValid o} :=
  ⟨cycle10, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle10_ok : OrbitValid cycle10 := checkedCycle10.property

private def cycle11 : Orbit := (231905038365, 71018453953, [
  (46559,125081141909,0), (83160,71018453953,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle11 : {o : Orbit // OrbitValid o} :=
  ⟨cycle11, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle11_ok : OrbitValid cycle11 := checkedCycle11.property

private def cycle12 : Orbit := (231905038365, 196595490538, [
  (69239,165412452929,1), (83160,196595490538,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle12 : {o : Orbit // OrbitValid o} :=
  ⟨cycle12, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle12_ok : OrbitValid cycle12 := checkedCycle12.property

private def cycle13 : Orbit := (550905634125, 469008304064, [
  (291060,322100134964,0), (466139,458142511207,0), (590879,426662189257,0), (1455300,285373092689,0),
  (1547219,185313054307,0), (1746360,138464923589,0), (2037420,542462388614,0), (2046179,59391766507,1),
  (2461979,505362994132,0), (2586719,473882672182,0), (2669879,452895790882,1), (2877779,400428587632,1),
  (2910600,101737881314,0), (3201660,505735346339,1), (3418319,264013859182,1), (3626219,211546655932,0),
  (3917279,138092571382,1), (4365900,469008304064,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle13 : {o : Orbit // OrbitValid o} :=
  ⟨cycle13, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle13_ok : OrbitValid cycle13 := checkedCycle13.property

private def cycle14 : Orbit := (550905634125, 485702414189, [
  (80579,264387143632,1), (291060,338794245089,1), (1327979,500489558257,1), (1660619,416542033057,0),
  (1746360,155159033714,0), (2575379,185686338757,1), (2991179,80751932257,1), (3201660,522429456464,1),
  (3531719,495242837932,0), (4030679,369321550132,0), (4365900,485702414189,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle14 : {o : Orbit // OrbitValid o} :=
  ⟨cycle14, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle14_ok : OrbitValid cycle14 := checkedCycle14.property

private def cycle15 : Orbit := (550905634125, 218596652189, [
  (291060,71688483089,1), (760979,246552442132,0), (1301519,110137713682,0), (1384679,89150832382,1),
  (1455300,34961440814,1), (1717319,5203307182,1), (2341019,398707331557,1), (2910600,402231863564,1),
  (3047879,220318840507,0), (3201660,255323694464,0), (3380519,136371315307,1), (3671579,62917230757,1),
  (3796319,31436908807,1), (3879479,10450027507,1), (4365900,218596652189,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle15 : {o : Orbit // OrbitValid o} :=
  ⟨cycle15, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle15_ok : OrbitValid cycle15 := checkedCycle15.property

private def cycle16 : Orbit := (550905634125, 442297727864, [
  (159959,330437753257,0), (866819,152049262207,0), (873180,1573220564,0), (1164240,405570685589,0),
  (1199459,68101737007,1), (1739999,482592642682,1), (2031059,409138558132,0), (2363699,325191032932,0),
  (2654759,251736948382,1), (2779499,220256626432,0), (3783780,185208431939,1), (4074840,38300262839,1),
  (4317959,382904956507,0), (4365900,442297727864,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle16 : {o : Orbit // OrbitValid o} :=
  ⟨cycle16, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle16_ok : OrbitValid cycle16 := checkedCycle16.property

private def cycle17 : Orbit := (550905634125, 157755895289, [
  (583319,133221439732,0), (999119,28287033232,0), (1207019,526725464107,1), (1455300,525026318039,0),
  (1622819,421791057607,1), (1830719,369323854357,0), (2662319,159455041357,0), (2910600,341391106664,1),
  (3493919,500491862482,1), (4365900,157755895289,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle17 : {o : Orbit // OrbitValid o} :=
  ⟨cycle17, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle17_ok : OrbitValid cycle17 := checkedCycle17.property

private def cycle18 : Orbit := (550905634125, 235290762314, [
  (42779,400221207382,1), (291060,88382593214,1), (458579,295286800882,0), (582120,492380058239,1),
  (874379,190352394382,0), (1746360,455653015964,0), (1830719,499908893557,1), (2037420,308744846864,1),
  (2246519,394974487057,0), (2329679,373987605757,0), (2910600,418925973689,1), (2953379,216585996007,0),
  (3036539,195599114707,0), (3201660,272017804589,0), (3452339,90664708207,1), (3492720,125109635489,1),
  (3868139,536635935832,0), (4200779,452688410632,1), (4365900,235290762314,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle18 : {o : Orbit // OrbitValid o} :=
  ⟨cycle18, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle18_ok : OrbitValid cycle18 := checkedCycle18.property

private def cycle19 : Orbit := (550905634125, 174450005414, [
  (280919,421479987232,1), (488819,369012783982,1), (904619,264078377482,1), (1320419,159143970982,0),
  (1455300,541720428164,1), (2152019,500180792107,1), (2910600,358085216789,1), (3815219,80443166107,0),
  (4365900,174450005414,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle19 : {o : Orbit // OrbitValid o} :=
  ⟨cycle19, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle19_ok : OrbitValid cycle19 := checkedCycle19.property

private def cycle20 : Orbit := (550905634125, 372182465339, [
  (99479,59142910207,1), (1455300,188547253964,0), (2095319,106363393132,0), (2619540,151820211689,0),
  (3201660,408909507614,0), (3259559,363452689057,0), (3342719,342465807757,0), (3758519,237531401257,0),
  (3883259,206051079307,0), (4365900,372182465339,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle20 : {o : Orbit // OrbitValid o} :=
  ⟨cycle20, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle20_ok : OrbitValid cycle20 := checkedCycle20.property

private def cycle21 : Orbit := (550905634125, 18267330689, [
  (23879,212645771257,1), (291060,422264795714,0), (1354439,427761304582,0), (1455300,385537753439,0),
  (1746360,238629584339,1), (1811819,312333457432,1), (2227619,207399050932,0), (2435519,154931847682,0),
  (2726579,81477763132,0), (3492720,458991837989,0), (4365900,18267330689,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle21 : {o : Orbit // OrbitValid o} :=
  ⟨cycle21, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle21_ok : OrbitValid cycle21 := checkedCycle21.property

private def cycle22 : Orbit := (550905634125, 525768278489, [
  (20099,60159073432,1), (435899,506130301057,0), (873180,85043771189,1), (1164240,489041236214,1),
  (1433819,254287725457,0), (1455300,342133067114,0), (1974359,117872997007,0), (2328480,452314193939,1),
  (2619540,305406024839,1), (2722799,479896699432,1), (3512819,280521327082,0), (3783780,268678982564,0),
  (4053359,144106598632,0), (4365900,525768278489,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle22 : {o : Orbit // OrbitValid o} :=
  ⟨cycle22, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle22_ok : OrbitValid cycle22 := checkedCycle22.property

private def cycle23 : Orbit := (550905634125, 168514321814, [
  (129719,33510711307,0), (212879,12523830007,1), (582120,425603617739,0), (1455300,535784744564,0),
  (1746360,388876575464,0), (1751339,175172160082,0), (2037420,241968406364,0), (2083979,91224634882,1),
  (2375039,17770550332,1), (2416619,7277109682,1), (2832419,453248337307,1), (2910600,352149533189,1),
  (3123479,379794252757,0), (3201660,205241364089,1), (3206639,358807371457,0), (3248219,348313930807,0),
  (3492720,58333194989,0), (3747179,222392643007,1), (4038239,148938558457,0), (4365900,168514321814,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle23 : {o : Orbit // OrbitValid o} :=
  ⟨cycle23, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle23_ok : OrbitValid cycle23 := checkedCycle23.property

private def cycle24 : Orbit := (550905634125, 141061785164, [
  (1455300,508332207914,0), (2133119,320589495607,1), (2910600,324696996539,0), (2964719,110720682607,0),
  (3796319,451757503732,1), (4365900,141061785164,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle24 : {o : Orbit // OrbitValid o} :=
  ⟨cycle24, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle24_ok : OrbitValid cycle24 := checkedCycle24.property

private def cycle25 : Orbit := (550905634125, 491638097789, [
  (980219,391617231232,0), (3475019,312916426357,0), (4365900,491638097789,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle25 : {o : Orbit // OrbitValid o} :=
  ⟨cycle25, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle25_ok : OrbitValid cycle25 := checkedCycle25.property

private def cycle26 : Orbit := (550905634125, 257920556039, [
  (16319,206634048232,1), (432119,101699641732,1), (640019,49232438482,0), (1455300,74285344664,0),
  (1471619,390269259607,0), (2910600,441555767414,0), (3550619,416502861232,1), (3758519,364035657982,0),
  (4365900,257920556039,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle26 : {o : Orbit // OrbitValid o} :=
  ⟨cycle26, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle26_ok : OrbitValid cycle26 := checkedCycle26.property

private def cycle27 : Orbit := (550905634125, 7508904164, [
  (1225919,506713269982,1), (1455300,374779326914,0), (2889119,86975643982,0), (2910600,191144115539,1),
  (3928619,375545261857,0), (4365900,7508904164,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle27 : {o : Orbit // OrbitValid o} :=
  ⟨cycle27, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle27_ok : OrbitValid cycle27 := checkedCycle27.property

private def cycle28 : Orbit := (550905634125, 40897124414, [
  (413219,417125001982,1), (1036919,259723392232,0), (1452719,154788985732,0), (2910600,224532335789,1),
  (3947519,76088180857,1), (4155419,23620977607,1), (4365900,40897124414,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle28 : {o : Orbit // OrbitValid o} :=
  ⟨cycle28, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle28_ok : OrbitValid cycle28 := checkedCycle28.property

private def cycle29 : Orbit := (550905634125, 539123566589, [
  (110819,235561288882,1), (859259,46679357182,0), (1067159,545117788057,0), (1164240,502396524314,0),
  (1455300,355488355214,0), (1774019,366729297007,0), (2397719,209327687257,0), (4074840,135126101564,1),
  (4365900,539123566589,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle29 : {o : Orbit // OrbitValid o} :=
  ⟨cycle29, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle29_ok : OrbitValid cycle29 := checkedCycle29.property

private def cycle30 : Orbit := (550905634125, 141803745614, [
  (73019,273988849207,1), (821459,85106917507,1), (1029359,32639714257,1), (1985699,342196213432,1),
  (2328480,68349661064,0), (2619540,472347126089,1), (2900459,111340519132,1), (3025199,79860197182,0),
  (3191519,37886434582,1), (3316259,6406112632,1), (3524159,504844543507,1), (3783780,435620083814,0),
  (3856799,420897018307,0), (3939959,399910137007,1), (4074840,288711914714,1), (4365900,141803745614,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle30 : {o : Orbit // OrbitValid o} :=
  ⟨cycle30, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle30_ok : OrbitValid cycle30 := checkedCycle30.property

private def cycle31 : Orbit := (550905634125, 458249877539, [
  (1455300,274614666164,0), (1585019,270196094857,1), (2000819,165261688357,0), (2624519,7860078607,1),
  (4365900,458249877539,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle31 : {o : Orbit // OrbitValid o} :=
  ⟨cycle31, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle31_ok : OrbitValid cycle31 := checkedCycle31.property

private def cycle32 : Orbit := (550905634125, 207838225664, [
  (507719,500699242732,1), (1455300,24203014289,0), (2794619,474465641107,1), (4249919,107195218357,1),
  (4365900,207838225664,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle32 : {o : Orbit // OrbitValid o} :=
  ⟨cycle32, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle32_ok : OrbitValid cycle32 := checkedCycle32.property

private def cycle33 : Orbit := (550905634125, 241226445914, [
  (110819,545700756982,1), (1455300,57591234539,0), (2397719,519467155357,0), (3021419,362065545607,0),
  (4365900,241226445914,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle33 : {o : Orbit // OrbitValid o} :=
  ⟨cycle33, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle33_ok : OrbitValid cycle33 := checkedCycle33.property


private def arc34_0 : List Point := [
  (469919,4317468399011,1), (567000,7485933927622,0), (648900,6507168274372,0), (850500,1665807211372,1),
  (923519,4619517733136,1), (932400,4279904389372,0), (1020600,5575028613997,1), (1036919,3886635929636,1),
  (1134000,875688458872,1), (1304100,4425623578372,0), (1402319,5038149331136,0), (1701000,373309803247,1),
  (1969319,295881464261,0), (2154600,3492412453372,1), (2397719,2277779950136,1), (2819819,1984993600511,0),
  (3175200,3953418749122,1), (3200400,4066821182497,1), (3386819,7302741661136,0), (3458700,648296014747,0),
  (3483900,6510278978122,0), (3953819,6153336625511,0), (4042019,4226013708761,1), (4520819,4644645306761,0),
  (4706100,333492795247,0), (4901400,1841112649372,0), (5743019,1496371168136,0), (5938319,1591489576136,0),
  (6083219,3609161155136,1), (6520500,2390601185122,1), (6577200,8124872477872,0), (6690600,7377681437122,1),
  (6974100,4431844985872,1), (7257600,4001012516497,1), (7711200,8197974015997,1), (7824600,7810069258372,1),
  (8108100,6301377939622,1), (8634719,1490771901386,0), (8870400,3354470023747,1), (8958600,7883170796497,0),
  (9355500,5986574720122,0), (9695700,7337864429122,0), (10335719,7743286438886,0), (10562519,1966087434386,1),
  (10619219,6629654496386,0), (10659600,2064599432122,1), (10757819,3857637258011,0), (11186219,1887386629511,0)
]

set_option maxRecDepth 4096 in
private def checkedArc34_0 : {xs : List Point // Path 8263584511875 (0,84014354497,0) xs} :=
  ⟨arc34_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_0_ok : Path 8263584511875 (0,84014354497,0) arc34_0 := checkedArc34_0.property

private def arc34_1 : List Point := [
  (11226600,5514369890872,0), (11696519,2900853911261,0), (11891819,6588835150511,1), (11980019,709363119386,1),
  (12036719,3576498765761,1), (12474000,5199566671372,1), (12603719,630662314511,1), (12757500,816585087622,1),
  (12830519,7428483219386,0), (12927600,5803665339622,0), (13025819,7882887910511,0), (13170719,7744841790761,1),
  (13211100,2857828888372,0), (13891500,3763976890747,0), (14061600,6236053160872,1), (14531519,3261695546261,1),
  (14540400,6594267979372,0), (14726819,2638241388011,1), (14928419,1415181800261,1), (15390900,5661056854372,1),
  (15674400,918788987497,0), (15722219,237158290136,0), (16516019,2651997611261,1), (16808400,2069749374997,0),
  (17577000,1756017620122,1), (17747100,7820956721497,1), (18273719,2789490717011,0), (18330419,4938053797136,0),
  (18509400,4874048805622,0), (18792900,131780938747,0), (19067519,6641475170636,0), (19124219,1604312588261,0),
  (19278000,2763885635122,0), (19845000,4417224678247,1), (19918019,785575361261,1), (19974719,5449142423261,0),
  (20015100,7967159797747,0), (20258219,2179792782011,1), (20485019,8259041120636,0), (20582100,3153345744622,0),
  (20865600,7033948672747,1), (21627900,4087040756872,0), (21675719,1641641033261,1), (21814319,7133208306761,0),
  (22283100,3442641193372,0), (22566600,496804742122,0), (22761900,7034432559997,0), (23612400,5382648868747,0)
]

set_option maxRecDepth 4096 in
private def checkedArc34_1 : {xs : List Point // Path 8263584511875 (11186219,1887386629511,0) xs} :=
  ⟨arc34_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_1_ok : Path 8263584511875 (11186219,1887386629511,0) arc34_1 := checkedArc34_1.property

private def arc34_2 : List Point := [
  (23943719,4229746553261,0), (24179400,928121098747,1), (24664500,3560225795122,1), (24850919,7708135486511,1),
  (24948000,2051534476372,1), (25021019,6249526498136,0), (25077719,7320230728886,0), (25783319,3398808454886,1),
  (25798500,3633327333247,1), (25928219,5775766317011,0), (26535600,3088020965872,0), (26730900,4595640819997,1),
  (27014400,3446235784372,0), (27102600,5459932575247,1), (27272700,2183428315372,0), (27581400,6896006243122,0),
  (28139519,5856022473761,0), (28406700,2615816136622,0), (28423019,5460963097511,1), (29046719,5382262292636,1),
  (29087100,6755540687122,1), (29484000,8092521158872,0), (29752319,6490847982386,1), (30407519,539829765011,0),
  (30504600,8194241171497,0), (30618000,5291332431997,0), (30901500,1986209697622,1), (31169819,5952696233636,1),
  (31638600,1081617047122,0), (31654919,382428155261,0), (31922100,6399365107747,0), (32108519,684477489386,1),
  (32221919,8215180197761,0), (32489100,4819127602747,1), (32587319,1103109087386,1), (32959019,6685025023136,0),
  (33056100,5313549622,1), (33154319,4624425732386,1), (33866219,821970595136,0), (34093019,7979077783136,1),
  (34360200,4346922773497,1), (35040600,5612357058997,1), (35138819,2218296381761,0), (35519400,5611285594372,0),
  (35607600,4032119553997,0), (35850719,212272660136,1), (36086400,2234616673747,0), (36190919,3402921496511,1)
]

set_option maxRecDepth 4096 in
private def checkedArc34_2 : {xs : List Point // Path 8263584511875 (23612400,5382648868747,0) xs} :=
  ⟨arc34_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_2_ok : Path 8263584511875 (23612400,5382648868747,0) arc34_2 := checkedArc34_2.property

private def arc34_3 : List Point := [
  (36288000,5297553839497,0), (36369900,1085211638122,1), (36644519,8016406228136,1), (36653400,6043673415622,0),
  (36701219,6212820193886,0), (36741600,6620225073997,1), (36839819,3440802955511,0), (37406819,5165688184886,0),
  (37478700,3559914724747,0), (37503900,3673317158122,1), (37592100,6046300232122,1), (37705500,2784105209497,0),
  (37973819,4734855715511,1), (38442600,4394516540872,1), (38637900,4824277545622,0), (39107819,5310335909261,0),
  (39488400,298203589372,0), (39819719,5819316169511,1), (40046519,5431411411886,1), (40103219,34962546386,1),
  (40330019,7192069734386,1), (40622400,2886309109372,0), (41472900,2312384267497,1), (41804219,2694614252636,1),
  (42323400,660600576247,1), (42411600,5907873915247,1), (42427919,2615913447761,1), (42606900,7774780052497,0),
  (42793319,7360289680511,1), (42881519,7229398179386,1), (43360319,5133025795511,0), (43561919,5347111340261,0),
  (43927319,2187189344261,1), (44112600,6197169363997,0), (44128919,7071996569636,1), (44355719,3809801547011,0),
  (44874900,3250261448122,0), (45061319,7792677501761,1), (45628319,3050409634886,0), (45725400,6987772003747,0),
  (45813600,737884282747,0), (46283519,4644403363136,0), (47061000,423081063247,0), (47417519,1986307008761,0),
  (47993400,2463253399372,1), (48041219,1907606203886,1), (48251700,6230453894122,0), (48551519,4717504901261,1)
]

set_option maxRecDepth 4096 in
private def checkedArc34_3 : {xs : List Point // Path 8263584511875 (36190919,3402921496511,1) xs} :=
  ⟨arc34_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_3_ok : Path 8263584511875 (36190919,3402921496511,1) arc34_3 := checkedArc34_3.property

private def arc34_4 : List Point := [
  (48664919,1828905399011,0), (48746819,2656905610511,0), (48762000,2149521644497,0), (49313819,1866786858011,1),
  (49385700,1992120034747,0), (49410900,1386949901872,0), (49499100,5915650674622,0), (49597319,4346017746761,0),
  (49742219,6363689325761,0), (50025719,4172198533886,0), (50309219,5932856856386,1), (51030000,4810728702622,0),
  (51111900,1676245350622,0), (51443219,6508337050136,1), (51726719,5035418824511,0), (51953519,6803231765636,1),
  (52164000,931681126372,1), (53566319,2767335593636,1), (53654519,1199298960011,0), (53711219,2629289473886,0),
  (53994719,2234230097636,0), (54278219,1120598155136,0), (54505019,373407114386,1), (54561719,6114833025761,0),
  (54618419,2155529292761,0), (54715500,3521341998247,0), (54983819,1869897561761,0), (55339200,3363940388497,1),
  (55364400,1321625123122,1), (55550819,1079778809261,1), (56019600,3551515824622,1), (56214900,7214853377497,0),
  (56303100,1324251939622,1), (56401319,613173246761,1), (56498400,1394726661247,1), (56602919,5497980472136,1),
  (56781900,604607908747,1), (57323700,1425971952247,1), (57396719,727094130761,1), (57437100,6786647724622,0),
  (57535319,6218661404261,1), (57623519,8243487601886,1), (57680219,5721329001386,0), (57963719,4248410775761,1),
  (58004100,1972833671497,1), (58530719,3458292023261,0), (58814219,5937522912011,0), (58952819,3165505673636,1)
]

set_option maxRecDepth 4096 in
private def checkedArc34_4 : {xs : List Point // Path 8263584511875 (48551519,4717504901261,1) xs} :=
  ⟨arc34_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_4_ok : Path 8263584511875 (48551519,4717504901261,1) arc34_4 := checkedArc34_4.property

private def arc34_5 : List Point := [
  (59381219,2991686460761,0), (59535000,5538633380122,0), (60102000,3239823308872,1), (60272100,7149044711497,1),
  (60653819,5825157379886,0), (60937319,2555807738636,1), (61317900,3052731759997,0), (61422419,5249124172136,1),
  (61519500,6834241491997,1), (61787819,292770760511,1), (61876019,2676883241261,1), (62086500,2379713721997,1),
  (62216219,4789673228261,1), (62256600,1977499727122,1), (62540100,8013820353997,1), (62735400,8084295075622,0),
  (62823600,1475121071497,1), (62993700,713620793497,0), (63350219,1053718024511,1), (63860519,7456479553136,1),
  (63917219,4934320952636,1), (64071000,1160317851997,1), (64127700,1505294897872,1), (64339319,689385488636,0),
  (64484219,7377778748261,0), (64767719,2671283974511,0), (64808100,7800737147122,0), (64906319,8162851248011,0),
  (64921500,4897828407622,1), (65205000,1592705673247,1), (65278019,4044037539386,1), (65488500,84014354497,0)
]

set_option maxRecDepth 4096 in
private def checkedArc34_5 : {xs : List Point // Path 8263584511875 (58952819,3165505673636,1) xs} :=
  ⟨arc34_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc34_5_ok : Path 8263584511875 (58952819,3165505673636,1) arc34_5 := checkedArc34_5.property

private def cycle34 : Orbit := (8263584511875, 84014354497, (arc34_0 ++ (arc34_1 ++ (arc34_2 ++ (arc34_3 ++ (arc34_4 ++ arc34_5))))))

set_option maxRecDepth 4096 in
private lemma cycle34_ok : OrbitValid cycle34 :=
  ⟨by decide, by decide, (joinPath arc34_0_ok (joinPath arc34_1_ok (joinPath arc34_2_ok (joinPath arc34_3_ok (joinPath arc34_4_ok arc34_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle35 : Orbit := (14874452121375, 105975362908, [
  (16391279,9953324125529,0), (17962560,5347448967583,1), (24074820,2482739670133,1), (24249899,5986803559829,0),
  (28066500,3647511582283,1), (32108519,2020282994129,1), (35601239,6868252574429,0), (37047780,13705474445308,0),
  (40914720,4607661401758,1), (48274380,247636811683,1), (50519700,6480740557783,1), (53887680,955944055558,0),
  (56133000,7189047801658,0), (59500980,1664251299433,1), (63542999,1028652852704,0), (71401619,11936584408379,1),
  (74894339,1910101867304,0), (87567480,5205787518808,1), (102661020,12399041084383,0), (102836099,10944954266954,0),
  (110694719,6978433701254,1), (115633980,8747323738183,0), (117879300,105975362908,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle35 : {o : Orbit // OrbitValid o} :=
  ⟨cycle35, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle35_ok : OrbitValid cycle35 := checkedCycle35.property

private def cycle36 : Orbit := (14874452121375, 6685113794158, [
  (6899699,1479393826079,1), (14594580,2576931779683,0), (18251039,2360842840679,0), (46192799,11395695240329,0),
  (48274380,6826775242933,0), (50519700,13059878989033,1), (52141320,12603414320758,0), (57754620,13311721564633,1),
  (59500980,8243389730683,1), (74594520,562191174883,0), (85485899,6437544533204,0), (87567480,11784925950058,1),
  (91434420,2687112906508,0), (93344519,2471023967504,0), (96837239,7318993547804,1), (98794080,13201540437808,0),
  (102661020,4103727394258,1), (117879300,6685113794158,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle36 : {o : Orbit // OrbitValid o} :=
  ⟨cycle36, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle36_ok : OrbitValid cycle36 := checkedCycle36.property

private def cycle37 : Orbit := (14874452121375, 2860814603908, [
  (6083219,10133620514879,1), (9575939,107137973804,0), (14594580,13627084710808,1), (16839900,4985736335533,1),
  (37517699,9141990373454,0), (40914720,7362500642758,1), (44906400,8527272554908,0), (45376319,5175469807754,0),
  (48869039,10023439388054,0), (56133000,9943887042658,1), (59500980,4419090540433,0), (63367920,10195729618258,0),
  (76340880,6544012272058,0), (81954180,7252319515933,1), (84669419,217319100629,1), (85821120,13028958593758,0),
  (88162139,5065288680929,1), (106652700,1444200116158,1), (115633980,11502162979183,0), (116103899,14100141080579,0),
  (117879300,2860814603908,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle37 : {o : Orbit // OrbitValid o} :=
  ⟨cycle37, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle37_ok : OrbitValid cycle37 := checkedCycle37.property

private def cycle38 : Orbit := (14874452121375, 8186277209833, [
  (4490640,5778032580658,1), (7858620,253236078433,0), (18330419,7248878285279,0), (24698520,2378157810058,1),
  (26189039,3282357719579,1), (69604920,8044615761058,0), (73340759,9232138568129,1), (75218220,8752923004933,1),
  (94303440,2236496361283,0), (103284720,12294459224308,0), (104775239,8240508426704,0), (111143340,4361418092908,0),
  (112633859,4273987861004,0), (117879300,8186277209833,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle38 : {o : Orbit // OrbitValid o} :=
  ⟨cycle38, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle38_ok : OrbitValid cycle38 := checkedCycle38.property

private def cycle39 : Orbit := (14874452121375, 4579665068008, [
  (7319279,4634580639704,0), (11226600,5996279555758,0), (15177899,668060074004,0), (16839900,6704586799633,0),
  (18670619,5516029654304,0), (24199560,2344562209558,0), (38753759,3642950498279,1), (39293100,9537815775133,0),
  (41039460,4469483941183,1), (46612379,14550882053954,0), (54470999,10584361488254,1), (57963719,557878947179,1),
  (61746300,12371044750633,1), (66860640,1777916414458,0), (74719260,8719327404433,0), (78046859,13559251912529,1),
  (78087240,3194530902208,1), (80332560,9427634648308,0), (85905479,9592731346829,0), (89313840,4611145389958,0),
  (91559160,10844249136058,0), (97256819,10474180361429,1), (101039400,2454743336383,1), (102785760,12260863623808,1),
  (105031080,3619515248533,0), (112266000,3871357824133,0), (116257680,5036129736283,1), (117339959,8601101205404,0),
  (117879300,4579665068008,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle39 : {o : Orbit // OrbitValid o} :=
  ⟨cycle39, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle39_ok : OrbitValid cycle39 := checkedCycle39.property

private def cycle40 : Orbit := (14874452121375, 14392380047383, [
  (1320419,1008619920554,0), (12972960,10740662701183,0), (15218280,2099314325908,0), (21403559,14009992885904,1),
  (22453200,2351156901508,0), (24199560,12157277188933,0), (29812860,12865584432808,0), (37120799,6076951754504,0),
  (40613519,10924921334804,1), (41039460,14282198920558,0), (44407440,8757402418333,0), (67359600,8017614852508,1),
  (68555279,5085321613079,1), (74719260,3657590262433,0), (76413899,1118801047379,0), (78087240,13007245881583,0),
  (79906619,5966770627679,0), (80332560,4365897506308,1), (82577880,10599001252408,0), (89812800,10850843828008,1),
  (95426100,11559151071883,1), (106652700,12975765559633,0), (107848379,127170905954,0), (110644380,14140537471783,1),
  (117879300,14392380047383,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle40 : {o : Orbit // OrbitValid o} :=
  ⟨cycle40, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle40_ok : OrbitValid cycle40 := checkedCycle40.property

private def cycle41 : Orbit := (14874452121375, 6126866899183, [
  (19475759,8220475494554,1), (31933440,570590075008,0), (37546740,1278897318883,0), (39558899,6347396338529,0),
  (42661080,5560221104083,1), (47417519,2380875772829,1), (54386640,3403819050508,1), (58768859,3262324787429,1),
  (65613240,4820433538258,1), (71226540,5528740782133,0), (72972900,460408948183,1), (80831520,7401819938158,0),
  (86710619,12297177187079,1), (93679740,8361969757633,1), (94569239,8330656621379,0), (97671420,9526741669783,1),
  (98061959,13178626201679,1), (106652700,4710252411433,0), (117879300,6126866899183,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle41 : {o : Orbit // OrbitValid o} :=
  ⟨cycle41, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle41_ok : OrbitValid cycle41 := checkedCycle41.property

private def cycle42 : Orbit := (14874452121375, 12418762946158, [
  (5613300,13127070190033,0), (10086239,14530849121804,0), (23575860,3494091673333,0), (37047780,11143809907183,0),
  (45886619,4724728834379,1), (63367920,4879225839133,0), (69462479,7699619258654,0), (77321099,3733098692954,1),
  (81954180,1935815736808,0), (85179719,14641030248629,0), (106652700,11002148458408,0), (113887620,11253991034008,1),
  (116614199,13649400107204,1), (117879300,12418762946158,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle42 : {o : Orbit // OrbitValid o} :=
  ⟨cycle42, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle42_ok : OrbitValid cycle42 := checkedCycle42.property

private def cycle43 : Orbit := (14874452121375, 6806057955958, [
  (498960,3233041414633,1), (10165619,4544432445029,0), (18024239,577911879329,0), (25882859,11485843435004,1),
  (29375579,1459360893929,1), (32557140,7939349546158,0), (43783740,9355964033908,0), (45405360,8899499365633,0),
  (47151720,3831167531683,0), (56133000,13889130394708,1), (65175959,6527692727879,0), (68668679,11375662308179,1),
  (73471860,12441035585008,1), (88751819,9502583152154,0), (96610439,5536062586454,1), (104469059,1569542020754,1),
  (105530040,2272891595158,1), (107961779,6417511601054,1), (108898020,11622547214308,1), (117879300,6806057955958,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle43 : {o : Orbit // OrbitValid o} :=
  ⟨cycle43, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle43_ok : OrbitValid cycle43 := checkedCycle43.property

private def cycle44 : Orbit := (14874452121375, 12779915651533, [
  (6735960,1730322647083,0), (7614119,8781397594754,1), (11106839,13629367175054,0), (20207880,9380040880933,1),
  (23575860,3855244378708,1), (24074820,282227837383,0), (31189979,11756288019029,1), (33679800,2155306993408,0),
  (35301420,1698842325133,0), (37047780,11504962612558,0), (46029060,6688473354208,0), (46907219,3823246887629,0),
  (50399939,8671216467929,1), (52141320,3823764056758,0), (59500980,14338191588058,1), (68482260,9521702329708,0),
  (70483079,6798137311904,0), (78341699,2831616746204,0), (86200319,13739548301879,1), (95426100,9946686676033,0),
  (106652700,11363301163783,1), (109776179,1839986604779,1), (110020680,5838504661558,1), (117634799,12747918160454,0),
  (117879300,12779915651533,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle44 : {o : Orbit // OrbitValid o} :=
  ⟨cycle44, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle44_ok : OrbitValid cycle44 := checkedCycle44.property

private def cycle45 : Orbit := (14874452121375, 7154332347808, [
  (15093540,14347585913383,1), (19861319,6888285506579,1), (27719939,2921764940879,0), (31212659,7769734521179,1),
  (52765020,4887749167408,1), (56133000,14237404786558,1), (58378320,5596056411283,1), (59154419,1930134799454,1),
  (70505759,2811583814054,1), (76839840,7264513474633,0), (93679740,9389435206258,0), (101039400,5029410616183,1),
  (106306139,7879915648004,1), (117879300,7154332347808,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle45 : {o : Orbit // OrbitValid o} :=
  ⟨cycle45, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle45_ok : OrbitValid cycle45 := checkedCycle45.property

private def cycle46 : Orbit := (24350029028325, 15497244452752, [
  (249480,8540093301802,0), (498960,1582942150852,0), (674039,5229676547126,1), (748440,18975820028227,0),
  (997920,12018668877277,1), (1247400,5061517726327,1), (1496880,22454395603702,1), (1746360,15497244452752,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle46 : {o : Orbit // OrbitValid o} :=
  ⟨cycle46, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle46_ok : OrbitValid cycle46 := checkedCycle46.property

private def cycle47 : Orbit := (24350029028325, 7880126394202, [
  (249480,922975243252,1), (498960,18315853120627,0), (748440,11358701969677,0), (787439,3401018240651,0),
  (997920,4401550818727,0), (1247400,21794428696102,0), (1496880,14837277545152,1), (1746360,7880126394202,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle47 : {o : Orbit // OrbitValid o} :=
  ⟨cycle47, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle47_ok : OrbitValid cycle47 := checkedCycle47.property

private def cycle48 : Orbit := (24350029028325, 9365051936302, [
  (249480,2407900785352,0), (498960,19800778662727,0), (748440,12843627511777,1), (997920,5886476360827,0),
  (1247400,23279354238202,1), (1496880,16322203087252,0), (1717319,23131278915776,1), (1746360,9365051936302,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle48 : {o : Orbit // OrbitValid o} :=
  ⟨cycle48, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle48_ok : OrbitValid cycle48 := checkedCycle48.property

private def cycle49 : Orbit := (24350029028325, 9323804004577, [
  (249480,2366652853627,1), (997920,5845228429102,1), (1496880,16280955155527,0), (1739999,11966838728876,0),
  (1746360,9323804004577,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle49 : {o : Orbit // OrbitValid o} :=
  ⟨cycle49, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle49_ok : OrbitValid cycle49 := checkedCycle49.property

private def cycle50 : Orbit := (24350029028325, 6587691200152, [
  (249480,23980569077527,0), (333839,12833045295101,1), (498960,17023417926577,1), (748440,10066266775627,1),
  (997920,3109115624677,0), (1247400,20501993502052,1), (1496880,13544842351102,1), (1746360,6587691200152,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle50 : {o : Orbit // OrbitValid o} :=
  ⟨cycle50, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle50_ok : OrbitValid cycle50 := checkedCycle50.property

private def cycle51 : Orbit := (24350029028325, 16968420684277, [
  (249480,10011269533327,1), (447239,17356568474276,0), (498960,3054118382377,0), (748440,20446996259752,0),
  (997920,13489845108802,0), (1247400,6532693957852,1), (1496880,23925571835227,0), (1746360,16968420684277,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle51 : {o : Orbit // OrbitValid o} :=
  ⟨cycle51, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle51_ok : OrbitValid cycle51 := checkedCycle51.property

private def cycle52 : Orbit := (24350029028325, 21533191795177, [
  (249480,14576040644227,0), (265799,12448064599001,1), (498960,7618889493277,1), (748440,661738342327,0),
  (997920,18054616219702,0), (1746360,21533191795177,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle52 : {o : Orbit // OrbitValid o} :=
  ⟨cycle52, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle52_ok : OrbitValid cycle52 := checkedCycle52.property

private def cycle53 : Orbit := (24350029028325, 17435897243827, [
  (498960,3521594941927,0), (748440,20914472819302,0), (997920,13957321668352,0), (1247400,7000170517402,1),
  (1354439,5903392765301,1), (1746360,17435897243827,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle53 : {o : Orbit // OrbitValid o} :=
  ⟨cycle53, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle53_ok : OrbitValid cycle53 := checkedCycle53.property

private def cycle54 : Orbit := (24350029028325, 20996968682752, [
  (249480,14039817531802,1), (498960,7082666380852,0), (560639,17645303996351,1), (748440,125515229902,1),
  (997920,17518393107277,0), (1496880,3604090805377,1), (1746360,20996968682752,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle54 : {o : Orbit // OrbitValid o} :=
  ⟨cycle54, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle54_ok : OrbitValid cycle54 := checkedCycle54.property

private def cycle55 : Orbit := (24350029028325, 24049315630402, [
  (249480,17092164479452,1), (498960,10135013328502,0), (628679,9560709378251,0), (997920,20570740054927,0),
  (1247400,13613588903977,1), (1496880,6656437753027,1), (1746360,24049315630402,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle55 : {o : Orbit // OrbitValid o} :=
  ⟨cycle55, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle55_ok : OrbitValid cycle55 := checkedCycle55.property

private def cycle56 : Orbit := (24350029028325, 14479795470202, [
  (249480,7522644319252,1), (651359,8983238334101,0), (748440,17958371045677,1), (1247400,4044068743777,1),
  (1496880,21436946621152,0), (1746360,14479795470202,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle56 : {o : Orbit // OrbitValid o} :=
  ⟨cycle56, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle56_ok : OrbitValid cycle56 := checkedCycle56.property

private def cycle57 : Orbit := (193367877577875, 106648481309057, [
  (5164679,116672580571891,0), (6735960,172946039335757,1), (16839900,79024498797932,1), (19459440,190748161398482,0),
  (32108519,55899819047416,1), (38844479,89048598060766,1), (53139240,135500196376232,1), (53439059,96414993397066,0),
  (57255660,90074091802382,1), (65788319,28275836536291,1), (84199500,161896446331307,1), (89364179,144296563083016,0),
  (90935460,34826126780132,1), (96100139,177445342096366,0), (97671420,101123684806832,0), (99468119,651854025166,0),
  (101039400,134272463820182,1), (103958759,151662958419316,0), (106204079,33800633038516,1), (107775360,7202144269007,1),
  (116308019,83523801558541,0), (117879300,106648481309057,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle57 : {o : Orbit // OrbitValid o} :=
  ⟨cycle57, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle57_ok : OrbitValid cycle57 := checkedCycle57.property

private def cycle58 : Orbit := (193367877577875, 149558462047682, [
  (6735960,22488142496507,1), (13635659,82111666484191,0), (16839900,121934479536557,1), (32720879,47121288636766,1),
  (36299340,12666282048107,1), (47315459,54487683973066,0), (49560779,129993236170141,1), (53139240,178410177114857,0),
  (57255660,132984072541007,1), (59664719,179716404690166,0), (64155359,137359631506441,0), (66400679,19497306125641,1),
  (69979140,150786194603732,1), (80995259,26863701461941,1), (93344519,152092422179041,0), (103658940,95538229581482,1),
  (107775360,50112125007632,1), (117879300,149558462047682,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle58 : {o : Orbit // OrbitValid o} :=
  ⟨cycle58, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle58_ok : OrbitValid cycle58 := checkedCycle58.property

private def cycle59 : Orbit := (193367877577875, 133180606803932, [
  (6083219,170763177156916,1), (6735960,6110287252757,1), (10573859,128406403973191,1), (12819179,10544078592391,0),
  (19459440,23912409315482,0), (27413759,17910473928691,1), (39763019,143139194645791,1), (40415760,144230199808382,1),
  (53139240,162032321871107,1), (57255660,116606217297257,1), (63338879,65792043614641,1), (67359600,22684676759432,1),
  (73442819,115515212134666,0), (77933459,73158438950941,1), (80178779,148663991148016,0), (84199500,188428571826182,1),
  (86819040,106784356848857,1), (90935460,61358252275007,1), (101039400,160804589315057,0), (107122619,87891229623541,0),
  (113858579,121040008636891,0), (117879300,133180606803932,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle59 : {o : Orbit // OrbitValid o} :=
  ⟨cycle59, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle59_ok : OrbitValid cycle59 := checkedCycle59.property

private def cycle60 : Orbit := (193367877577875, 52645233285332, [
  (4858499,157333335857041,1), (10103940,152091570325382,0), (18330419,30263016305866,1), (28434359,79986184825891,0),
  (37047780,30546047276432,0), (38538299,129709353345916,1), (45274259,162858132359266,0), (53887680,2922064765307,0),
  (60623640,69219622792007,1), (62114159,52362202314766,0), (70727580,168665959832057,1), (77463540,41595640280882,1),
  (89057999,184957318368166,1), (94303440,13971657769757,0), (112633859,107610167337016,1), (117879300,52645233285332,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle60 : {o : Orbit // OrbitValid o} :=
  ⟨cycle60, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle60_ok : OrbitValid cycle60 := checkedCycle60.property

private def cycle61 : Orbit := (193367877577875, 123271397794232, [
  (4076039,83916870084391,1), (10852380,144142851247082,1), (16839900,95647415283107,1), (18670619,91283265420691,0),
  (20956320,50221310709257,1), (27651899,6569719053241,0), (31019879,23144108559916,1), (33679800,68023432771982,1),
  (35510519,174155212954066,0), (37755839,56292887573266,1), (37796220,22597328198132,1), (50519700,40399450260857,0),
  (54636120,188341223264882,0), (69190319,146531230442941,1), (71435639,28668905062141,0), (71476020,160717240753757,1),
  (78171599,61817684075491,1), (81579960,66795700215932,1), (84199500,178519362816482,0), (86030219,36035300398441,1),
  (95051880,6022938691457,1), (98419860,39171717704807,1), (102870119,118907247931816,1), (105115439,1044922551016,0),
  (111851399,34193701564366,0), (111891780,171766833758207,1), (115219379,50768091071041,1), (117879300,123271397794232,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle61 : {o : Orbit // OrbitValid o} :=
  ⟨cycle61, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle61_ok : OrbitValid cycle61 := checkedCycle61.property

private def cycle62 : Orbit := (193367877577875, 140959481457482, [
  (4116420,95533376883632,0), (8056379,83305430155291,0), (12547019,40948656971566,0), (14792339,116454209168641,0),
  (16839900,113335498946357,1), (20956320,67909394372507,0), (29386919,123820604504941,1), (31060260,167355731412557,1),
  (33679800,85711516435232,0), (37796220,40285411861382,0), (38368199,39107058137491,0), (41736179,55681447644166,0),
  (46226819,13324674460441,1), (47900160,139731748901432,1), (48472139,88830226657516,1), (54636120,12661429350257,0),
  (55208099,121979005670866,1), (61372080,78958987376957,0), (64740060,112107766390307,1), (65312039,171702174190891,1),
  (71476020,178405324417007,1), (75415979,28057465133041,1), (79906619,179068569527191,0), (82151939,61206244146391,0),
  (84199500,2839568901857,0), (98991839,144078191679766,1), (101039400,168583463968607,0), (111891780,189454917421457,1),
  (113586419,151444587016066,0), (117879300,140959481457482,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle62 : {o : Orbit // OrbitValid o} :=
  ⟨cycle62, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle62_ok : OrbitValid cycle62 := checkedCycle62.property

private def cycle63 : Orbit := (193367877577875, 137133129202757, [
  (26943840,15587606153807,0), (28332299,10267474814941,1), (29563380,127311268754357,0), (37313579,118921806025366,0),
  (40415760,148182722207207,1), (40681559,135496195532041,1), (47417519,168644974545391,1), (50519700,54261181669382,0),
  (63243180,72063303732107,1), (64257419,58149044500891,0), (78851999,65515439837191,0), (80083080,44439321220982,1),
  (81097319,141020992034266,0), (95691899,148387387370566,1), (96922980,16815338709857,0), (101039400,164757111713882,0),
  (108041159,80248230509791,0), (111143340,70835571176057,0), (112531799,37891457326066,0), (117879300,137133129202757,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle63 : {o : Orbit // OrbitValid o} :=
  ⟨cycle63, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle63_ok : OrbitValid cycle63 := checkedCycle63.property

private def cycle64 : Orbit := (193367877577875, 187555086213182, [
  (29046719,163447735148041,1), (35782679,3228636583516,1), (40415760,5236801639757,0), (45886619,52951805103541,1),
  (47151720,71534359666457,0), (52622579,86100584116891,0), (53139240,23038923702482,0), (67359600,77059156168682,1),
  (69979140,188782818769232,1), (79566419,25327822592416,1), (84057059,176338926986566,1), (90935460,115732731684257,0),
  (93038339,91625380619116,1), (101039400,21811191146432,1), (117736859,148714944475441,0), (117879300,187555086213182,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle64 : {o : Orbit // OrbitValid o} :=
  ⟨cycle64, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle64_ok : OrbitValid cycle64 := checkedCycle64.property

private def cycle65 : Orbit := (193367877577875, 115863754526207, [
  (5987520,67368318562232,1), (7920299,79811487703291,1), (10103940,21942213988382,0), (12410939,37454714519566,1),
  (37047780,93764568517307,1), (38232119,35613115685491,1), (53887680,66140586006182,0), (56507220,177864248606732,0),
  (65175959,168208231738891,0), (73347120,150240266095607,1), (75279899,24563522681041,0), (84199500,171111719548457,0),
  (87567480,10892620983932,1), (88751819,90861080707741,1), (94303440,77190179010632,1), (96610439,65078697030691,0),
  (108959699,190307417747791,0), (113450339,147950644564066,1), (115695659,30088319183266,1), (117879300,115863754526207,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle65 : {o : Orbit // OrbitValid o} :=
  ⟨cycle65, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle65_ok : OrbitValid cycle65 := checkedCycle65.property

private def cycle66 : Orbit := (193367877577875, 136565363554307, [
  (6735960,9495044003132,1), (7614119,145213722976666,0), (14350079,178362501990016,1), (23575860,175238939069882,1),
  (24454019,34717792932166,0), (31189979,67866571945516,0), (36299340,193041061132607,0), (37925939,101015350958866,1),
  (41293919,117589740465541,1), (45784559,75232967281816,1), (47151720,20544637007582,0), (50519700,53693416020932,0),
  (53139240,165417078621482,0), (54765839,183887298492241,0), (64869779,40242589434391,1), (69979140,137793096110357,0),
  (74973719,89965757954416,0), (79464359,47608984770691,1), (80831520,158664549563207,1), (84199500,191813328576557,1),
  (90935460,64743009025382,0), (101039400,164189346065432,0), (105285539,45767385936616,0), (113144159,19985002259566,0),
  (114511320,103416584540957,0), (117879300,136565363554307,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle66 : {o : Orbit // OrbitValid o} :=
  ⟨cycle66, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle66_ok : OrbitValid cycle66 := checkedCycle66.property

private def cycle67 : Orbit := (193367877577875, 76207507696007, [
  (776099,16163502702691,0), (19861319,174541002433141,1), (33679800,20959542673757,0), (43783740,120405879713807,0),
  (51295799,71411467724941,1), (63243180,11137682225357,1), (70381019,36421089877516,0), (80484959,86144258397541,0),
  (84199500,131455472718257,0), (87220919,119293037410891,1), (96922980,149257594780982,0), (97324859,169016205930916,1),
  (111143340,9909949669307,0), (117879300,76207507696007,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle67 : {o : Orbit // OrbitValid o} :=
  ⟨cycle67, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle67_ok : OrbitValid cycle67 := checkedCycle67.property


private def arc68_0 : List Point := [
  (32108519,126282925497907,0), (183667619,88034334328657,1), (200507519,83784490865407,0), (368906519,41286056232907,1),
  (604665119,204905029568032,1), (797388419,106686425084032,0)
]

set_option maxRecDepth 4096 in
private def checkedArc68_0 : {xs : List Point // Path 223116781820625 (0,87333888906389,0) xs} :=
  ⟨arc68_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_0_ok : Path 223116781820625 (0,87333888906389,0) arc68_0 := checkedArc68_0.property

private def arc68_1 : List Point := [
  (982327500,186496903048889,0), (1025662619,98658942986782,0), (1042502519,94409099523532,1), (1134186419,21689555819032,0),
  (1194061619,56160508354282,0), (1362460619,13662073721782,0), (1386784919,181058685690907,1)
]

set_option maxRecDepth 4096 in
private def checkedArc68_1 : {xs : List Point // Path 223116781820625 (797388419,106686425084032,0) xs} :=
  ⟨arc68_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_1_ok : Path 223116781820625 (797388419,106686425084032,0) arc68_1 := checkedArc68_1.property

private def arc68_2 : List Point := [
  (1699258619,151781986277407,1), (1766618219,134782612424407,0), (1768189500,87333888906389,1)
]

set_option maxRecDepth 4096 in
private def checkedArc68_2 : {xs : List Point // Path 223116781820625 (1386784919,181058685690907,1) xs} :=
  ⟨arc68_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_2_ok : Path 223116781820625 (1386784919,181058685690907,1) arc68_2 := checkedArc68_2.property

private def cycle68 : Orbit := (223116781820625, 87333888906389, (arc68_0 ++ (arc68_1 ++ arc68_2)))

set_option maxRecDepth 4096 in
private lemma cycle68_ok : OrbitValid cycle68 :=
  ⟨by decide, by decide, (joinPath arc68_0_ok (joinPath arc68_1_ok arc68_2_ok rfl) rfl), by decide +kernel⟩


private def arc69_0 : List Point := [
  (93344519,168151442621032,1), (437626919,31684246967782,1), (665901119,23656764870532,1), (690225419,191053376839657,0)
]

set_option maxRecDepth 4096 in
private def checkedArc69_0 : {xs : List Point // Path 223116781820625 (0,195805684020764,0) xs} :=
  ⟨arc69_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_0_ok : Path 223116781820625 (0,195805684020764,0) arc69_0 := checkedArc69_0.property

private def arc69_1 : List Point := [
  (858624419,148554942207157,1), (942823919,127305724890907,0), (982327500,71851916342639,0), (1086898619,140527460109907,0),
  (1103738519,136277616646657,1), (1171098119,119278242793657,0), (1255297619,98029025477407,1)
]

set_option maxRecDepth 4096 in
private def checkedArc69_1 : {xs : List Point // Path 223116781820625 (690225419,191053376839657,0) xs} :=
  ⟨arc69_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_1_ok : Path 223116781820625 (690225419,191053376839657,0) arc69_1 := checkedArc69_1.property

private def arc69_2 : List Point := [
  (1616419919,180428768181532,0), (1676295119,214899720716782,1), (1768189500,195805684020764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc69_2 : {xs : List Point // Path 223116781820625 (1255297619,98029025477407,1) xs} :=
  ⟨arc69_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_2_ok : Path 223116781820625 (1255297619,98029025477407,1) arc69_2 := checkedArc69_2.property

private def cycle69 : Orbit := (223116781820625, 195805684020764, (arc69_0 ++ (arc69_1 ++ arc69_2)))

set_option maxRecDepth 4096 in
private lemma cycle69_ok : OrbitValid cycle69 :=
  ⟨by decide, by decide, (joinPath arc69_0_ok (joinPath arc69_1_ok arc69_2_ok rfl) rfl), by decide +kernel⟩


private def arc70_0 : List Point := [
  (39763019,40572149722282,0), (123962519,19322932406032,0), (191322119,2323558553032,1), (299845919,148470953205907,0),
  (460760519,157442844961657,1)
]

set_option maxRecDepth 4096 in
private def checkedArc70_0 : {xs : List Point // Path 223116781820625 (0,157884649956389,0) xs} :=
  ⟨arc70_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_0_ok : Path 223116781820625 (0,157884649956389,0) arc70_0 := checkedArc70_0.property

private def arc70_1 : List Point := [
  (864918119,55446601843657,1), (982327500,33930882278264,1), (1117516619,214815731715532,1), (1141840919,159095561864032,1),
  (1201716119,193566514399282,0), (1226040419,137846344547782,0)
]

set_option maxRecDepth 4096 in
private def checkedArc70_1 : {xs : List Point // Path 223116781820625 (460760519,157442844961657,1) xs} :=
  ⟨arc70_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_1_ok : Path 223116781820625 (460760519,157442844961657,1) arc70_1 := checkedArc70_1.property

private def arc70_2 : List Point := [
  (1454314619,129818862450532,0), (1471154519,125569018987282,0), (1639553519,83070584354782,1), (1768189500,157884649956389,1)
]

set_option maxRecDepth 4096 in
private def checkedArc70_2 : {xs : List Point // Path 223116781820625 (1226040419,137846344547782,0) xs} :=
  ⟨arc70_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_2_ok : Path 223116781820625 (1226040419,137846344547782,0) arc70_2 := checkedArc70_2.property

private def cycle70 : Orbit := (223116781820625, 157884649956389, (arc70_0 ++ (arc70_1 ++ arc70_2)))

set_option maxRecDepth 4096 in
private lemma cycle70_ok : OrbitValid cycle70 :=
  ⟨by decide, by decide, (joinPath arc70_0_ok (joinPath arc70_1_ok arc70_2_ok rfl) rfl), by decide +kernel⟩


private def arc71_0 : List Point := [
  (136209719,37397365475032,1), (590887019,145768373787907,0), (658246619,128768999934907,0), (826645619,86270565302407,0),
  (843485519,82020721839157,0)
]

set_option maxRecDepth 4096 in
private def checkedArc71_0 : {xs : List Point // Path 223116781820625 (0,18546896882639,0) xs} :=
  ⟨arc71_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_0_ok : Path 223116781820625 (0,18546896882639,0) arc71_0 := checkedArc71_0.property

private def arc71_1 : List Point := [
  (1011884519,39522287206657,0), (1331842619,181892043225532,0), (1416042119,160642825909282,0), (1668640619,96895173960532,1)
]

set_option maxRecDepth 4096 in
private def checkedArc71_1 : {xs : List Point // Path 223116781820625 (843485519,82020721839157,0) xs} :=
  ⟨arc71_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_1_ok : Path 223116781820625 (843485519,82020721839157,0) arc71_1 := checkedArc71_1.property

private def arc71_2 : List Point := [
  (1768189500,18546896882639,0)
]

set_option maxRecDepth 4096 in
private def checkedArc71_2 : {xs : List Point // Path 223116781820625 (1668640619,96895173960532,1) xs} :=
  ⟨arc71_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_2_ok : Path 223116781820625 (1668640619,96895173960532,1) arc71_2 := checkedArc71_2.property

private def cycle71 : Orbit := (223116781820625, 18546896882639, (arc71_0 ++ (arc71_1 ++ arc71_2)))

set_option maxRecDepth 4096 in
private lemma cycle71_ok : OrbitValid cycle71 :=
  ⟨by decide, by decide, (joinPath arc71_0_ok (joinPath arc71_1_ok arc71_2_ok rfl) rfl), by decide +kernel⟩


private def arc72_0 : List Point := [
  (112225619,16013765756782,0), (136549919,183410377725907,0), (364824119,175382895628657,1), (389148419,119662725777157,1),
  (533223119,132884460996157,0), (557547419,77164291144657,0), (600582719,115885087143157,1), (725946419,34665856512157,0),
  (785862000,72341852183264,1), (810145919,13416639195907,0)
]

set_option maxRecDepth 4096 in
private def checkedArc72_0 : {xs : List Point // Path 223116781820625 (0,171504866325764,0) xs} :=
  ⟨arc72_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_0_ok : Path 223116781820625 (0,171504866325764,0) arc72_0 := checkedArc72_0.property

private def arc72_1 : List Point := [
  (870021119,47887591731157,1), (971060519,22388530951657,0), (1021580219,9639000561907,0), (1122619619,207256721603032,0),
  (1392058019,139259226191032,1), (1442577719,126509695801282,1), (1459417619,122259852338032,0), (1567941419,45290465170282,0),
  (1652140919,24041247854032,1)
]

set_option maxRecDepth 4096 in
private def checkedArc72_1 : {xs : List Point // Path 223116781820625 (810145919,13416639195907,0) xs} :=
  ⟨arc72_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_1_ok : Path 223116781820625 (810145919,13416639195907,0) arc72_1 := checkedArc72_1.property

private def arc72_2 : List Point := [
  (1768189500,171504866325764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc72_2 : {xs : List Point // Path 223116781820625 (1652140919,24041247854032,1) xs} :=
  ⟨arc72_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_2_ok : Path 223116781820625 (1652140919,24041247854032,1) arc72_2 := checkedArc72_2.property

private def cycle72 : Orbit := (223116781820625, 171504866325764, (arc72_0 ++ (arc72_1 ++ arc72_2)))

set_option maxRecDepth 4096 in
private lemma cycle72_ok : OrbitValid cycle72 :=
  ⟨by decide, by decide, (joinPath arc72_0_ok (joinPath arc72_1_ok arc72_2_ok rfl) rfl), by decide +kernel⟩


private def arc73_0 : List Point := [
  (29386919,54361277305282,0), (190301519,63333169061032,0), (197785919,11862842672782,1), (358700519,20834734428532,1),
  (426060119,3835360575532,1), (510259619,205702925079907,1), (762858119,141955273131157,1), (785862000,54704161920764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc73_0 : {xs : List Point // Path 223116781820625 (0,153867176063264,0) xs} :=
  ⟨arc73_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_0_ok : Path 223116781820625 (0,153867176063264,0) arc73_0 := checkedArc73_0.property

private def arc73_1 : List Point := [
  (931257119,99456838498657,0), (955581419,43736668647157,0), (1039780919,22487451330907,1), (1082816219,61208247329407,1),
  (1123980419,1238234014657,1), (1183855619,35709186549907,0), (1200695519,31459343086657,1), (1520653619,173829099105532,1),
  (1544977919,118108929254032,0), (1588013219,156829725252532,1)
]

set_option maxRecDepth 4096 in
private def checkedArc73_1 : {xs : List Point // Path 223116781820625 (785862000,54704161920764,1) xs} :=
  ⟨arc73_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_1_ok : Path 223116781820625 (785862000,54704161920764,1) arc73_1 := checkedArc73_1.property

private def arc73_2 : List Point := [
  (1768189500,153867176063264,0)
]

set_option maxRecDepth 4096 in
private def checkedArc73_2 : {xs : List Point // Path 223116781820625 (1588013219,156829725252532,1) xs} :=
  ⟨arc73_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_2_ok : Path 223116781820625 (1588013219,156829725252532,1) arc73_2 := checkedArc73_2.property

private def cycle73 : Orbit := (223116781820625, 153867176063264, (arc73_0 ++ (arc73_1 ++ arc73_2)))

set_option maxRecDepth 4096 in
private lemma cycle73_ok : OrbitValid cycle73 :=
  ⟨by decide, by decide, (joinPath arc73_0_ok (joinPath arc73_1_ok arc73_2_ok rfl) rfl), by decide +kernel⟩


private def arc74_0 : List Point := [
  (131617019,127626749517907,1), (223300919,54907205813407,1), (283176119,89378158348657,1), (367375619,68128941032407,0),
  (475899419,214276335685282,0), (728497919,150528683736532,1)
]

set_option maxRecDepth 4096 in
private def checkedArc74_0 : {xs : List Point // Path 223116781820625 (0,73223736696389,0) xs} :=
  ⟨arc74_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc74_0_ok : Path 223116781820625 (0,73223736696389,0) arc74_0 := checkedArc74_0.property

private def arc74_1 : List Point := [
  (896896919,108030249104032,1), (982327500,172386750838889,0), (1065295919,65531814471532,1), (1402093919,203651727027157,0),
  (1529328719,221123305709407,1)
]

set_option maxRecDepth 4096 in
private def checkedArc74_1 : {xs : List Point // Path 223116781820625 (728497919,150528683736532,1) xs} :=
  ⟨arc74_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc74_1_ok : Path 223116781820625 (728497919,150528683736532,1) arc74_1 := checkedArc74_1.property

private def arc74_2 : List Point := [
  (1630368119,195624244929907,0), (1647208019,191374401466657,0), (1768189500,73223736696389,0)
]

set_option maxRecDepth 4096 in
private def checkedArc74_2 : {xs : List Point // Path 223116781820625 (1529328719,221123305709407,1) xs} :=
  ⟨arc74_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc74_2_ok : Path 223116781820625 (1529328719,221123305709407,1) arc74_2 := checkedArc74_2.property

private def cycle74 : Orbit := (223116781820625, 73223736696389, (arc74_0 ++ (arc74_1 ++ arc74_2)))

set_option maxRecDepth 4096 in
private lemma cycle74_ok : OrbitValid cycle74 :=
  ⟨by decide, by decide, (joinPath arc74_0_ok (joinPath arc74_1_ok arc74_2_ok rfl) rfl), by decide +kernel⟩


private def arc75_0 : List Point := [
  (399524519,76771409261032,1), (466884119,59772035408032,0), (551083619,38522818091782,0), (575407919,205919430060907,1)
]

set_option maxRecDepth 4096 in
private def checkedArc75_0 : {xs : List Point // Path 223116781820625 (0,204624529152014,0) xs} :=
  ⟨arc75_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc75_0_ok : Path 223116781820625 (0,204624529152014,0) arc75_0 := checkedArc75_0.property

private def arc75_1 : List Point := [
  (982327500,80670761473889,0)
]

set_option maxRecDepth 4096 in
private def checkedArc75_1 : {xs : List Point // Path 223116781820625 (575407919,205919430060907,1) xs} :=
  ⟨arc75_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc75_1_ok : Path 223116781820625 (575407919,205919430060907,1) arc75_1 := checkedArc75_1.property

private def arc75_2 : List Point := [
  (1460438219,32148052896907,0), (1494118019,23648365970407,0), (1585801919,174045604086532,1), (1746716519,183017495842282,1),
  (1768189500,204624529152014,0)
]

set_option maxRecDepth 4096 in
private def checkedArc75_2 : {xs : List Point // Path 223116781820625 (982327500,80670761473889,0) xs} :=
  ⟨arc75_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc75_2_ok : Path 223116781820625 (982327500,80670761473889,0) arc75_2 := checkedArc75_2.property

private def cycle75 : Orbit := (223116781820625, 204624529152014, (arc75_0 ++ (arc75_1 ++ arc75_2)))

set_option maxRecDepth 4096 in
private lemma cycle75_ok : OrbitValid cycle75 :=
  ⟨by decide, by decide, (joinPath arc75_0_ok (joinPath arc75_1_ok arc75_2_ok rfl) rfl), by decide +kernel⟩


private def arc76_0 : List Point := [
  (139271519,109821081252907,0), (442389719,33323898914407,1), (459229619,29074055451157,1), (651952919,153972232787782,0),
  (736152419,132723015471532,1), (779187719,171443811470032,0), (796027619,167193968006782,0), (820351919,111473798155282,1)
]

set_option maxRecDepth 4096 in
private def checkedArc76_0 : {xs : List Point // Path 223116781820625 (0,85570119880139,0) xs} :=
  ⟨arc76_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc76_0_ok : Path 223116781820625 (0,85570119880139,0) arc76_0 := checkedArc76_0.property

private def arc76_1 : List Point := [
  (982327500,184733134022639,1), (1486463519,216067167834157,1), (1570663019,194817950517907,0)
]

set_option maxRecDepth 4096 in
private def checkedArc76_1 : {xs : List Point // Path 223116781820625 (820351919,111473798155282,1) xs} :=
  ⟨arc76_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc76_1_ok : Path 223116781820625 (820351919,111473798155282,1) arc76_1 := checkedArc76_1.property

private def arc76_2 : List Point := [
  (1768189500,85570119880139,0)
]

set_option maxRecDepth 4096 in
private def checkedArc76_2 : {xs : List Point // Path 223116781820625 (1570663019,194817950517907,0) xs} :=
  ⟨arc76_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc76_2_ok : Path 223116781820625 (1570663019,194817950517907,0) arc76_2 := checkedArc76_2.property

private def cycle76 : Orbit := (223116781820625, 85570119880139, (arc76_0 ++ (arc76_1 ++ arc76_2)))

set_option maxRecDepth 4096 in
private lemma cycle76_ok : OrbitValid cycle76 :=
  ⟨by decide, by decide, (joinPath arc76_0_ok (joinPath arc76_1_ok arc76_2_ok rfl) rfl), by decide +kernel⟩


private def arc77_0 : List Point := [
  (108653519,132540106091032,1), (159173219,119790575701282,1), (176013119,115540732238032,0), (243372719,98541358385032,0),
  (445451519,47543236826032,0), (495971219,34793706436282,0), (529651019,26294019509782,0), (537135419,197940474942157,0),
  (705534419,155442040309657,1)
]

set_option maxRecDepth 4096 in
private def checkedArc77_0 : {xs : List Point // Path 223116781820625 (0,220498450388264,0) xs} :=
  ⟨arc77_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc77_0_ok : Path 223116781820625 (0,220498450388264,0) arc77_0 := checkedArc77_0.property

private def arc77_1 : List Point := [
  (950648519,143164714749157,0), (958132919,91694388360907,0), (982327500,96544682710139,1), (1085367719,109165967043157,1),
  (1102207619,104916123579907,1), (1186407119,83666906263657,0), (1354806119,41168471631157,1)
]

set_option maxRecDepth 4096 in
private def checkedArc77_1 : {xs : List Point // Path 223116781820625 (705534419,155442040309657,1) xs} :=
  ⟨arc77_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc77_1_ok : Path 223116781820625 (705534419,155442040309657,1) arc77_1 := checkedArc77_1.property

private def arc77_2 : List Point := [
  (1768189500,220498450388264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc77_2 : {xs : List Point // Path 223116781820625 (1354806119,41168471631157,1) xs} :=
  ⟨arc77_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc77_2_ok : Path 223116781820625 (1354806119,41168471631157,1) arc77_2 := checkedArc77_2.property

private def cycle77 : Orbit := (223116781820625, 220498450388264, (arc77_0 ++ (arc77_1 ++ arc77_2)))

set_option maxRecDepth 4096 in
private lemma cycle77_ok : OrbitValid cycle77 :=
  ⟨by decide, by decide, (joinPath arc77_0_ok (joinPath arc77_1_ok arc77_2_ok rfl) rfl), by decide +kernel⟩


private def arc78_0 : List Point := [
  (137740619,88160317830532,1), (390339119,24412665881782,1), (474538619,3163448565532,0)
]

set_option maxRecDepth 4096 in
private def checkedArc78_0 : {xs : List Point // Path 223116781820625 (0,61759238025764,0) xs} :=
  ⟨arc78_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc78_0_ok : Path 223116781820625 (0,61759238025764,0) arc78_0 := checkedArc78_0.property

private def arc78_1 : List Point := [
  (912376019,115784300341657,0), (919860419,64313973953407,1), (982327500,160922252168264,0), (1172458919,566322004657,0)
]

set_option maxRecDepth 4096 in
private def checkedArc78_1 : {xs : List Point // Path 223116781820625 (474538619,3163448565532,0) xs} :=
  ⟨arc78_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc78_1_ok : Path 223116781820625 (474538619,3163448565532,0) arc78_1 := checkedArc78_1.property

private def arc78_2 : List Point := [
  (1509256919,138686234560282,1), (1585972019,168907343632282,0), (1768189500,61759238025764,0)
]

set_option maxRecDepth 4096 in
private def checkedArc78_2 : {xs : List Point // Path 223116781820625 (1172458919,566322004657,0) xs} :=
  ⟨arc78_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc78_2_ok : Path 223116781820625 (1172458919,566322004657,0) arc78_2 := checkedArc78_2.property

private def cycle78 : Orbit := (223116781820625, 61759238025764, (arc78_0 ++ (arc78_1 ++ arc78_2)))

set_option maxRecDepth 4096 in
private lemma cycle78_ok : OrbitValid cycle78 :=
  ⟨by decide, by decide, (joinPath arc78_0_ok (joinPath arc78_1_ok arc78_2_ok rfl) rfl), by decide +kernel⟩


private def arc79_0 : List Point := [
  (340200,107945904108758,1), (850500,221753800435883,0), (2019719,36126091072429,1), (3191519,182363488753804,0),
  (4552319,123924874895179,0), (4951800,297259083038633,0), (5421719,275364095077429,0), (5802300,276756434622383,1),
  (7654500,113781273273383,0), (7994700,273726194409383,1), (8845200,295260041118758,1), (9655319,34392599562679,0),
  (9995519,128377225172554,1), (10524719,311941305121804,1), (10546200,282279074370008,0), (12206819,45675122063929,0),
  (12757500,186935693362133,0), (13437900,86460584377883,1), (13926719,32729202577429,0), (14307300,281912426088008,0),
  (14758319,211091460025804,0), (16478219,72036055162429,0), (17350200,258379537458758,1), (18160319,170086163193304,1),
  (19351019,281843794678804,1), (19410300,32787050213633,0), (19901700,266932417419383,0), (20201519,271592470470679,0),
  (20711819,321490336113304,1), (21052019,247328981220679,1), (22453200,23266326626258,0), (24454019,318421004723179,0),
  (25833719,225502624668679,0), (26665319,81585086153929,0), (26684219,145190475251179,0), (27216000,62585310955883,1),
  (27556200,264566727217508,0), (27915300,248125517307383,0), (28406700,61905933256883,1), (29257200,251585760468758,1),
  (31298400,258428064437258,1), (32108519,15976611221929,0), (32167800,103575780100508,1), (33169500,255358733047133,0),
  (34020000,52697939086508,0), (35210700,150103716680633,1), (36420300,57111198186758,1), (37251900,198982515774758,1)
]

set_option maxRecDepth 4096 in
private def checkedArc79_0 : {xs : List Point // Path 322279795963125 (0,60098303307758,0) xs} :=
  ⟨arc79_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_0_ok : Path 322279795963125 (0,60098303307758,0) arc79_0 := checkedArc79_0.property

private def arc79_1 : List Point := [
  (37270800,232778860356758,1), (37762200,46559276306258,1), (38062019,266497137728179,0), (38572319,260346343203304,0),
  (38912519,256245813520054,1), (39463200,61602639641258,0), (41142719,237149099508679,0), (41523300,88229123149883,1),
  (41674500,218478229387133,0), (42014700,154228509853133,1), (42314519,257277011813179,0), (43165019,303074347772554,0),
  (43715700,43162387811258,0), (44566200,134757059730008,0), (45376319,66238429203304,1), (45416700,212339566606883,0),
  (45716519,90162229603804,1), (46567019,23862245228179,1), (46626300,217432203406133,1), (47946719,281247991220554,1),
  (49118519,63169097813179,0), (49969019,305136744358804,1), (50519700,299506151737508,1), (51880500,224665419145883,1),
  (52731000,22004625185258,1), (53881319,243968487959554,1), (54280800,313151668497383,1), (54432000,37047988520258,1),
  (55131300,26417884285508,1), (55601219,301083393682429,1), (55622700,218526756365633,1), (55922519,177328814734429,0),
  (58644119,88475917100929,0), (59024700,10406677323758,1), (59535000,110202408609008,0), (60234300,57535809248633,1),
  (62405219,219072800017429,0), (62766900,4268014543508,1), (62896619,79255791185929,0), (63577019,15006071651929,1),
  (63636300,297805011546758,1), (64106219,114497161349929,0), (64978200,203180099415008,1), (68339819,321914947175179,0),
  (69190319,171541972548304,1), (70081200,108188539001258,1), (72141300,120802857468008,0), (73842300,318004366347383,1)
]

set_option maxRecDepth 4096 in
private def checkedArc79_1 : {xs : List Point // Path 322279795963125 (37251900,198982515774758,1) xs} :=
  ⟨arc79_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_1_ok : Path 322279795963125 (37251900,198982515774758,1) arc79_1 := checkedArc79_1.property

private def arc79_2 : List Point := [
  (75143819,141819198217054,1), (75994319,229653029302054,1), (76034700,174852475715633,1), (76393800,18289615386758,0),
  (76885200,216011838758,1), (77244300,39823462096133,1), (77395500,310194218752133,0), (78035519,120976860951304,1),
  (78205619,62877935942179,0), (78564719,206455785607429,0), (79415219,140155801231804,0), (79436700,92841882050633,1),
  (80627400,316357145021633,1), (80757119,298355099113429,1), (80797500,298244450296508,1), (81137700,304055555971883,1),
  (82288019,321939210664429,1), (82328400,247327518105383,0), (83667719,116923510274929,0), (84199500,244258186715258,0),
  (84879900,297916893191633,1), (85368719,250554677319304,0), (86200319,106637138804554,1), (87050819,306568290224554,0),
  (87601500,64162437757133,0), (87941700,238119523935008,0), (88300800,11495838396758,0), (88751819,216004816598929,0),
  (89602319,149704832223304,0), (90833400,280507839654758,0), (93004319,108699535390804,0), (93895200,276759130565633,0),
  (94724219,81741450862429,0), (95955300,9130148194883,1), (96746519,105630204000679,1), (97256819,309661885103929,1),
  (97275719,191109128656804,1), (98107319,47191590142054,1), (98447519,211237040961304,1), (98506800,143792513532383,1),
  (100188900,265161182704133,1), (100207800,74762886616133,0), (100318619,48562477284679,0), (100359000,134951167644008,0),
  (101509319,20198458351429,0), (101528219,83803847448679,0), (101908800,271964395495508,1), (103229219,189410684409304,1)
]

set_option maxRecDepth 4096 in
private def checkedArc79_2 : {xs : List Point // Path 322279795963125 (73842300,318004366347383,1) xs} :=
  ⟨arc79_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_2_ok : Path 322279795963125 (73842300,318004366347383,1) arc79_2 := checkedArc79_2.property

private def arc79_3 : List Point := [
  (103609800,216946933621133,1), (104060819,45493145894554,1), (104911319,91290481853929,0), (104951700,276455836950008,0),
  (106652700,207426210033758,1), (107481719,278275713787429,0), (107503200,46801911198758,1), (107862300,128445856581758,1),
  (109182719,19566259659304,1), (109504019,288152301883804,0), (110354519,137779327256929,1), (112606200,246065816664383,1),
  (113116500,37593917028383,0), (113435219,66394793911804,0), (113756519,194859185717554,1), (113815800,279182783547383,0),
  (113967000,73139928779633,0), (114285719,266325945331804,1), (114817500,248807590949633,1), (115986719,175762471706179,0),
  (116518500,95704973782133,0), (117158519,195890384010679,1), (117687719,183284153373679,1), (118519319,39366614858929,0),
  (119388719,148769339915554,0), (121070819,246819447946429,0), (121921319,264592453822054,0), (122301900,236530265389133,0),
  (122790719,219861363418054,1), (123622319,75943824903304,0), (124021800,285369973306133,1), (124173000,233460933999008,0),
  (124513200,225259874632508,1), (125342219,6949245249304,1), (125363700,176732896132508,1), (126573300,97752542680508,1),
  (127064700,51654609048758,0), (127404900,239623860268508,1), (129975300,225924424643633,0), (130126500,216051880462133,0),
  (131295719,5250801001804,0), (131787119,19567607630929,1), (132977819,229410394409554,0), (132996719,250979288381179,1),
  (133828319,107061749866429,1), (134678819,278968571202679,1), (135019019,92709895975054,0), (135869519,180543727060054,1)
]

set_option maxRecDepth 4096 in
private def checkedArc79_3 : {xs : List Point // Path 322279795963125 (103229219,189410684409304,1) xs} :=
  ⟨arc79_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_3_ok : Path 322279795963125 (103229219,189410684409304,1) arc79_3 := checkedArc79_3.property

private def arc79_4 : List Point := [
  (136080000,86545506590258,1), (136420200,36307952098133,1), (137629800,13376258813633,0), (137740619,17869163383429,1),
  (139822200,80406843810008,1), (141501719,204514706467429,0), (141882300,233142812695508,0), (142033500,27099957927758,0),
  (142373700,215069209147508,1), (143224200,194566560731258,0), (144374519,246176465481304,1), (145284300,67059228779258,1),
  (147436319,167235203206429,0), (147946619,217133068849054,1), (149156219,224350108929304,0), (149647619,266691245642179,1),
  (150006719,312183940014304,1), (150538500,298487085189008,1), (150838319,168266401499554,0), (152539319,91715092915804,0),
  (152579700,179219903780633,0), (153789300,226349035705508,1), (154240319,1151619290179,0), (155490300,31209923412383,0),
  (156810719,118076026014304,1), (157191300,144338442040508,0), (157982519,320362083863179,0), (159043500,121484931110258,0),
  (159894000,283140428238383,1), (160234200,36732563160008,1), (161063219,66819404973679,1), (161084700,184375895246258,0),
  (162764219,298535727311179,0), (165807119,155989075939054,0), (166166219,271542595520554,1), (166657619,201786411898429,1),
  (168698819,65085913463929,0), (169929900,251391652554758,1), (170799300,208636688553008,0), (171630900,28228210177883,0),
  (171760619,308424447152179,0), (172141200,99999611379383,0), (172951319,308084758302679,0), (173350800,21019257927383,1),
  (174182400,162890575515383,1), (176904000,139318595709008,0), (177203819,200779477094554,0), (177244200,19020216007508,0)
]

set_option maxRecDepth 4096 in
private def checkedArc79_4 : {xs : List Point // Path 322279795963125 (135869519,180543727060054,1) xs} :=
  ⟨arc79_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_4_ok : Path 322279795963125 (135869519,180543727060054,1) arc79_4 := checkedArc79_4.property

private def arc79_5 : List Point := [
  (177754500,90791617209008,0), (178054319,218552482970179,1), (178605000,252447114337133,1), (180154800,193290031602383,0),
  (180946019,197710145704429,0), (181456319,79462030844554,1), (181796519,215483151580054,0), (182306819,139271531845804,1),
  (182347200,246308451556883,1), (183157319,72971547470179,1), (183197700,281854463308133,1), (183556800,307449748523633,0),
  (184026719,280459427819929,1), (184558500,319111051051508,0), (184877219,256195938569929,0), (185368619,186439754947804,0),
  (186259500,123971938758383,0), (186559319,31966250637679,1), (187409819,49739256513304,1), (187920119,295807432742179,1),
  (189110819,183370423557679,1), (189129719,204939317529304,1), (189151200,138335924394383,1), (189510300,177943374651758,1),
  (190811819,232928600350804,1), (191322119,268814300951554,0), (193363319,300259783019554,0), (193703519,57952447624429,0),
  (193743900,111694613197883,1), (195404519,289668769961929,0), (195463800,118497825989258,1), (196465500,60098303307758,0)
]

set_option maxRecDepth 4096 in
private def checkedArc79_5 : {xs : List Point // Path 322279795963125 (177244200,19020216007508,0) xs} :=
  ⟨arc79_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc79_5_ok : Path 322279795963125 (177244200,19020216007508,0) arc79_5 := checkedArc79_5.property

private def cycle79 : Orbit := (322279795963125, 60098303307758, (arc79_0 ++ (arc79_1 ++ (arc79_2 ++ (arc79_3 ++ (arc79_4 ++ arc79_5))))))

set_option maxRecDepth 4096 in
private lemma cycle79_ok : OrbitValid cycle79 :=
  ⟨by decide, by decide, (joinPath arc79_0_ok (joinPath arc79_1_ok (joinPath arc79_2_ok (joinPath arc79_3_ok (joinPath arc79_4_ok arc79_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc80_0 : List Point := [
  (306180,7081248272353,1), (3367980,360296993029228,0), (4626720,276549133533928,0), (6157620,36995704168678,0),
  (7654500,37609570446703,1), (7988339,528550462076264,0), (9451199,85652008353539,0), (9519239,131332879564514,0),
  (10716300,189050138600578,0), (11050139,112443753183389,0), (11328660,78095628609253,1), (15268619,447689957801714,0),
  (15309000,529709527670578,0), (15574799,262314473582789,1), (21698399,338089350510539,0), (21738780,335730210163603,1),
  (22963500,139043087256328,0), (26291099,306643868442539,0), (27515819,19136078923589,1), (30924180,487389149720728,0),
  (31230360,192303872509003,1), (32108519,88578185157089,1), (32414699,483306333671789,1), (38232119,391350135763214,1),
  (40137239,333653984675639,1), (43199039,573316599742514,0), (44396100,492913946222953,1), (44430120,151859062278178,1),
  (46192799,187194710864789,1), (47723699,168305584483664,1), (47764080,349269237165103,1), (49022820,88968098142178,1),
  (52316399,237747690717164,0), (55146420,442293028600678,0), (55378199,199969437954914,0), (58439999,540519641323289,1),
  (59705100,89909521525078,1), (59739120,354180167389303,1), (60277079,210145545346364,1), (61542180,59708756455603,0),
  (62726519,417008775645089,1), (62800920,177736073563303,0), (65862720,530951818320178,0), (66400679,336364216424864,1),
  (67693439,397200063021389,0), (68924520,430173415720303,1), (70455420,392395162958053,1), (72258480,501474105230353,1)
]

set_option maxRecDepth 4096 in
private def checkedArc80_0 : {xs : List Point // Path 580103632733625 (0,503941702087078,0) xs} :=
  ⟨arc80_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_0_ok : Path 580103632733625 (0,503941702087078,0) arc80_0 := checkedArc80_0.property

private def arc80_1 : List Point := [
  (73748999,502959759964289,1), (74055179,519359452348364,0), (75320280,249364320178228,0), (79872599,49074798309164,0),
  (82974780,312692027120728,1), (84505680,476688950961478,1), (84533339,38088290376764,1), (85690019,133671879928214,1),
  (88826220,166053203489428,0), (90282719,102226397860214,0), (94875419,322999886545964,1), (95528160,547703331298378,1),
  (96446700,318216823622953,1), (96712499,270066658398164,0), (99814680,174572114565103,0), (104101200,154547456887078,0),
  (104366999,453061894321664,0), (105965939,429409845000764,0), (106204079,248797283721614,1), (107496839,57414159564389,1),
  (107775360,548140074104878,1), (108727920,255039550313803,0), (112089539,278187648250139,0), (113320620,343479968630053,1),
  (114851520,280479818792428,1), (115151339,114299910111014,0), (116960760,548467631209753,1), (119369819,575655600106214,0),
  (119716380,137448976012603,1), (119744039,309851501721389,1), (120900719,77550429292964,0), (121206899,93950121677039,0),
  (123084360,573907899688378,0), (124036920,230363581746553,0), (124574879,22127767148114,0), (125567820,116919637758178,1),
  (127398539,518068634720264,1), (128901780,87332738966728,1), (133454099,68946596004914,1), (133494480,478435922187478,0),
  (136250100,92639164065703,1), (136822079,577227874209614,0), (140876820,92243669190928,0), (144170399,113275990864664,1),
  (144210780,188766255776353,1), (144238439,158956862075639,0), (146007479,413449321772114,0), (147000420,67240143518803,0)
]

set_option maxRecDepth 4096 in
private def checkedArc80_1 : {xs : List Point // Path 580103632733625 (72258480,501474105230353,1) xs} :=
  ⟨arc80_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_1_ok : Path 580103632733625 (72258480,501474105230353,1) arc80_1 := checkedArc80_1.property

private def arc80_2 : List Point := [
  (147300239,95956712238014,0), (148831139,556283630289014,1), (151824899,170161741411289,0), (151892939,341952097999139,0),
  (153124020,319677485675803,1), (154886699,535933841855039,0), (156151800,282513099191578,0), (156185820,193677186000553,1),
  (157682700,194291052278578,1), (157716720,534227389368928,0), (158016539,140286107097764,0), (161050680,50646343220728,1),
  (161078339,379948722164639,0), (164072099,573930466020539,1), (164112480,277752602600728,0), (164140139,316948572327014,0),
  (165371220,446223713859178,0), (168399000,282949841998078,1), (168705180,366193020916978,1), (168732839,562943958088139,0),
  (168970979,483218985110489,0), (170501879,439107961653989,1), (171460800,182171439398203,0), (171766980,139305132940228,0),
  (172991700,144393186635953,0), (176013119,103754997682964,0), (176359680,748477578103,1), (176387339,418054532031764,0),
  (177544019,286641047904839,1), (179149320,207107027300428,1), (181258560,348985354340878,1), (182136719,103864183384589,0),
  (184320360,576091613720878,0), (185504699,32041828855664,1), (187035599,265371673228289,0), (188300700,44051526842578,0),
  (190137780,114738350074603,1), (190165439,374161879978514,1), (191668680,480510450518353,1), (192927420,144543620269303,0),
  (194690099,196147938398039,1), (194730480,354510150843103,1), (197445719,444632758156214,1), (197751899,435810553464914,1),
  (197792280,1512777489478,0), (200881739,292381789461389,1), (201119879,363988198935989,1), (203915880,26953045968103,0)
]

set_option maxRecDepth 4096 in
private def checkedArc80_2 : {xs : List Point // Path 580103632733625 (147000420,67240143518803,0) xs} :=
  ⟨arc80_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_2_ok : Path 580103632733625 (147000420,67240143518803,0) arc80_2 := checkedArc80_2.property

private def arc80_3 : List Point := [
  (203943539,254603536699139,1), (208202400,360034947345328,1), (208508580,342390537962728,0), (211570380,216390238287478,0),
  (211598039,462820669698014,0), (213101280,556940441655853,0), (214632180,443496497667478,1), (217653599,13698630982664,1),
  (218878319,331516371272714,0), (222246299,259694016743789,0), (222286680,305049028006978,1), (223545420,221301168511678,1),
  (223777199,89473507910414,1), (223845239,236041967422889,0), (225308099,171471969830789,0), (226607220,448407427891678,1),
  (226838999,430023711278789,0), (230247360,22847663587003,1), (232962599,278801514528164,0), (234561539,154261876905764,0),
  (236064780,393817003428103,0), (237289500,424126954199203,0), (240310919,142734293163089,0), (240351300,172017169147078,0),
  (240685139,457033827511889,0), (243447120,310287515336053,1), (245209799,279019885931414,0), (245250180,520254045909853,0),
  (245556360,502609636527253,1), (246434519,571615729146089,1), (247965419,527504705689589,1), (248039820,398727933652303,0),
  (249496319,407727991006964,0), (251679960,23611963498378,0), (254395199,569235480850664,0), (254701379,383859996631739,1),
  (255619919,105174411804089,1), (255694320,33283390313428,1), (255926099,121574104188164,1), (257456999,531457228088414,1),
  (257525039,97922054867264,1), (258756120,285611546768803,1), (258987899,33352057275164,0), (260253000,286225413046828,1),
  (260559180,470356180267228,0), (262396260,364489723971628,1), (264845700,97224963533953,0), (265151880,29136760000603,0)
]

set_option maxRecDepth 4096 in
private def checkedArc80_3 : {xs : List Point // Path 580103632733625 (203915880,26953045968103,0) xs} :=
  ⟨arc80_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_3_ok : Path 580103632733625 (203915880,26953045968103,0) arc80_3 := checkedArc80_3.property

private def arc80_4 : List Point := [
  (267907500,198221737537078,0), (272459819,326166271893089,1), (274065120,387045063578428,0), (277358699,512895658812164,1),
  (277705260,440701343705878,0), (280420499,197676538220789,0), (281645219,389384793133964,1), (281685600,539208683711953,1),
  (284707019,502937922823964,1), (285319379,308740233913739,0), (286584480,559560898494853,1), (286612139,369576080510264,1),
  (288074999,431115568295039,1), (288143039,199355571676889,1), (289646280,332673010518103,0), (292735739,167910089608889,1),
  (293966820,476031410402803,1), (295497720,160812289811428,1), (295797539,407572704675764,0), (298791299,21450815798039,1),
  (298859339,344572554838139,1), (300056400,565085694997078,1), (300362580,17781447031603,0), (301621320,337583940742303,0),
  (303077819,276268406250464,0), (303118200,338197807020328,1), (304608719,106047897417089,0), (304649100,451750936710328,0),
  (304914899,72003795650414,1), (307710900,199641151658203,0), (308044739,180794002400639,1), (309507599,116224004808539,0),
  (309575639,388901949697889,1), (310732319,131378980194089,0), (311078880,55996442600353,1), (312263219,314265030415964,0),
  (312337620,22692377255803,0), (312609780,547878028420978,0), (313868520,262354992322678,0), (314100299,59556625665164,1),
  (315671580,194880655067353,1), (317468279,567837903869864,0), (319917719,497260266339464,1), (321448619,327039757506089,0),
  (321754799,292995655739414,0), (323053920,60907372824553,0), (323285699,425437911810539,1), (323326080,56433185406853,1)
]

set_option maxRecDepth 4096 in
private def checkedArc80_4 : {xs : List Point // Path 580103632733625 (265151880,29136760000603,0) xs} :=
  ⟨arc80_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_4_ok : Path 580103632733625 (265151880,29136760000603,0) arc80_4 := checkedArc80_4.property

private def arc80_5 : List Point := [
  (324816599,255217402977164,0), (324856980,169986315096853,1), (326115720,313235529279928,0), (326347499,337215864897539,0),
  (327646620,199791585291553,0), (332205300,124848946045078,0), (332511480,56760742511728,1), (332817660,266113406807503,1),
  (335267100,225845720048203,0), (335573280,561307869720853,0), (336798000,61957981909078,0), (337063799,280657671455789,0),
  (337131839,452448028043639,1), (338288519,548031617595089,1), (338362920,540669345764803,1), (338900879,328612031609489,0),
  (340165980,498416905584853,1), (341696880,31866402541228,0), (342881219,516586135527089,1), (344412119,573362700372089,0),
  (344786339,307558601987264,0), (345983400,62285539013953,0), (348126660,216215541164878,1), (349045200,566832666223078,0),
  (349079220,150112091052178,1), (350576100,150725957330203,0), (350909939,307667787688889,0), (351148079,429717991314239,0),
  (352066619,226698097712714,1), (352413180,423187957165228,1), (352440839,540997632061514,0), (353637900,503941702087078,1)
]

set_option maxRecDepth 4096 in
private def checkedArc80_5 : {xs : List Point // Path 580103632733625 (323326080,56433185406853,1) xs} :=
  ⟨arc80_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc80_5_ok : Path 580103632733625 (323326080,56433185406853,1) arc80_5 := checkedArc80_5.property

private def cycle80 : Orbit := (580103632733625, 503941702087078, (arc80_0 ++ (arc80_1 ++ (arc80_2 ++ (arc80_3 ++ (arc80_4 ++ arc80_5))))))

set_option maxRecDepth 4096 in
private lemma cycle80_ok : OrbitValid cycle80 :=
  ⟨by decide, by decide, (joinPath arc80_0_ok (joinPath arc80_1_ok (joinPath arc80_2_ok (joinPath arc80_3_ok (joinPath arc80_4_ok arc80_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc81_0 : List Point := [
  (1530900,554504308741153,0), (5130659,414303184323914,1), (5817420,392319867547378,1), (6083219,522392176234814,1),
  (6361740,521855357606353,1), (6735960,63911114199703,0), (7614119,126812379247439,0), (8266860,432958785692203,1),
  (8838839,546827936258489,1), (9757379,395234508122339,0), (10410120,389699410708378,0), (11288279,75320402361089,0),
  (13737719,562244957327939,0), (18908759,359928704914664,0), (18942779,165616977604964,1), (19861319,14023549468814,0),
  (19901700,569244378460528,1), (25066379,121833511253339,0), (28168560,34867717567453,0), (29659079,19635694532339,0),
  (30856140,297697112170228,0), (31189979,204159530278589,0), (32108519,153453690443939,1), (32387040,364082018758228,0),
  (32720879,363461468949464,1), (32761260,486241408085203,1), (34864139,152667553392239,0), (35448840,118523375803603,1),
  (35748659,498048617470289,0), (35782679,303736890160589,0), (37279559,354687791236664,1), (37353960,483620951246203,0),
  (38232119,412332988996814,1), (39763019,218528368612439,1), (40375379,378092352967214,0), (42865200,303923123511778,0),
  (44355719,65886757740689,1), (46165140,482330133618103,1), (48070260,115992693874828,0), (51132060,173096815824703,0),
  (52662960,516922590241828,1), (57181259,281751742551164,0), (58412340,559415238965353,1), (62726519,60645844062689,1),
  (63005040,178466325995728,0), (67013039,168717851531114,1), (67597740,327177251608978,1), (68890500,499256343718903,0)
]

set_option maxRecDepth 4096 in
private def checkedArc81_0 : {xs : List Point // Path 580103632733625 (0,185456637248653,0) xs} :=
  ⟨arc81_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_0_ok : Path 580103632733625 (0,185456637248653,0) arc81_0 := checkedArc81_0.property

private def arc81_1 : List Point := [
  (69428459,194184809847914,0), (69462479,579976715271839,0), (71911919,108469181374439,0), (72524279,368920754030714,0),
  (72564660,396272389946203,1), (74055179,74228545344839,0), (75014100,209914234412653,0), (75552059,125179446420914,0),
  (76504619,258490335407189,1), (76545000,276299141000653,1), (77729339,274955539212239,0), (77769720,334451445686128,1),
  (78035519,342126582851939,0), (78688260,283483560167578,1), (80219160,576865540433953,0), (81375840,546312954770353,1),
  (81750060,88368711363703,1), (83240579,197717573882714,1), (84771479,281353821327464,1), (85690019,154982290266689,0),
  (86268359,332304722403539,1), (88792200,101165275594153,1), (90935460,284902974288703,0), (92391959,263299358976539,1),
  (93997260,392450890389328,0), (95487779,185816332405589,0), (101651760,421712658424828,0), (102223739,125043570881114,0),
  (102264120,438177862229878,0), (102529919,293102202822314,0), (104713560,428372986223953,1), (105591719,384709006485689,1),
  (105870240,246489018108103,0), (106204079,65056946408339,0), (107700959,116007847484414,0), (109878239,215340146124989,1),
  (110184419,534730160518439,1), (110762759,283280342373914,1), (110837160,88587082766953,0), (113898960,549241557922828,0),
  (114817500,246054701650528,1), (116308019,263949620488439,0), (116586540,4970246113603,0), (117838919,549361044536189,1),
  (121513079,169984405669964,1), (122472000,73541293083028,1), (123043979,203176858963964,1), (123084360,64784599812703,0)
]

set_option maxRecDepth 4096 in
private def checkedArc81_1 : {xs : List Point // Path 580103632733625 (68890500,499256343718903,0) xs} :=
  ⟨arc81_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_1_ok : Path 580103632733625 (68890500,499256343718903,0) arc81_1 := checkedArc81_1.property

private def arc81_2 : List Point := [
  (124241040,135119602450603,0), (125771940,504167273943103,1), (129133559,252817531620539,1), (130664459,513007058592914,1),
  (131895540,214825164636853,1), (133726259,503726273954789,0), (134957340,271929286586728,1), (135291179,115609926260714,1),
  (138019140,278589614385853,1), (139849859,359055219301664,0), (139883879,341296771519589,1), (140842800,63059465727028,0),
  (142027139,54837164736239,1), (142911659,97555463909789,0), (145129320,279203480663878,1), (145973459,390937444176164,0),
  (146007479,20072437338839,0), (146047860,228235595145328,1), (148456919,506996992305689,1), (148735440,491064989748103,1),
  (153090000,140144571074278,0), (153627959,304680739892414,1), (155233260,96885196090453,1), (158254679,184724475389339,0),
  (159451740,476543291431978,1), (159785579,66585546231089,0), (159825960,18599048025328,1), (160704119,368986265451689,1),
  (160982640,215043536040103,1), (161282459,117536447307164,0), (161356860,337202925367078,0), (164344259,209143250970539,0),
  (164378279,544491362243714,1), (165909179,148911565256339,0), (166561920,477157157710003,1), (169583339,97419588369989,0),
  (170501879,248488925138339,0), (171460800,154884640793653,1), (171998759,299439826214414,1), (172991700,322157135683153,1),
  (174216420,254199954991753,1), (175134960,505894834377703,0), (175706939,331076989847489,0), (176665860,294838873136578,1),
  (179115300,184146408829153,0), (181218179,102507642065714,0), (182136719,203133184683314,0), (182789460,5496763830328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc81_2 : {xs : List Point // Path 580103632733625 (123084360,64784599812703,0) xs} :=
  ⟨arc81_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_2_ok : Path 580103632733625 (123084360,64784599812703,0) arc81_2 := checkedArc81_2.property

private def arc81_3 : List Point := [
  (183667619,236325637977314,0), (185238900,323576549804278,1), (185776859,497284317558914,0), (187007940,284267270870353,0),
  (187341779,386608837693964,1), (187382160,406426660197328,0), (188538840,527205456985978,0), (191362500,311675308327153,1),
  (191934479,460964300500589,0), (191974860,202031026755328,0), (193131540,448919308920853,0), (193431359,511915201576664,1),
  (195649020,527819323264003,0), (196493159,225193549109414,1), (200507519,374445550532939,0), (201160260,348121495529578,1),
  (202078800,19712742181903,0), (202316940,216681321564478,0), (205140600,127260658282528,0), (206631119,53221216352189,1),
  (208814760,478270851866578,0), (209386739,27213182225114,0), (209971440,145055501298478,1), (210305279,480945283897964,0),
  (211264200,165803210956153,0), (212795100,156522426318028,1), (213367079,572552087561339,0), (214863959,43399355903789,0),
  (214938360,466369610389453,1), (215856900,163182754117153,0), (217959779,142469608860464,0), (219156840,492921146675728,1),
  (219531060,34976903269078,1), (220987559,277056757381289,1), (222218640,499581474474853,1), (223749540,439856895685978,1),
  (224049359,469551149346164,0), (224083379,451792701564089,1), (226573200,375658129479403,0), (227111159,208051393954289,0),
  (227797920,257257154637253,0), (228342240,159795571017853,0), (228676079,450482473144589,0), (230172959,501433374220664,0),
  (230247360,449227455234328,1), (231404040,40346413440103,1), (236330579,364225768860839,0), (238473839,456094618208114,0)
]

set_option maxRecDepth 4096 in
private def checkedArc81_3 : {xs : List Point // Path 580103632733625 (182789460,5496763830328,1) xs} :=
  ⟨arc81_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_3_ok : Path 580103632733625 (182789460,5496763830328,1) arc81_3 := checkedArc81_3.property

private def arc81_4 : List Point := [
  (239358359,271815843703289,0), (239432760,317877056179453,0), (242494560,450646869355453,0), (244903619,479482195496189,1),
  (247012859,59449654042664,1), (247087260,145363647611953,1), (249536700,135558771606028,0), (251067600,75834192817153,0),
  (251305740,474577948802728,1), (252836640,465297164164603,0), (253136459,469660335047789,0), (253170479,502345681416464,0),
  (253210860,7352920757953,0), (256198259,409935756258914,1), (257803560,534392302501828,0), (259946820,465911030442628,1),
  (262968239,53963679123239,0), (264805319,557877529262939,1), (265417679,213003572110214,0), (267601320,394285210176628,1),
  (267907500,352074017928403,0), (268479479,556829346527339,0), (269438400,544568409893278,0), (269676540,161433356542228,1),
  (273684539,336754646331989,0), (274269240,108369105552478,1), (277331040,89807536276228,1), (277705260,211966925603203,0),
  (278583419,175618387873814,1), (279161759,504272202462914,1), (281685600,445100235712903,0), (283216500,107934789094903,0),
  (283828860,502728449030578,1), (285285359,6494588754539,1), (285319379,114845626349339,1), (286850279,198481873794089,1),
  (286890660,559832570980453,0), (289340100,348252518371528,0), (289878059,106071948636539,0), (292939859,475119620129039,0),
  (292973879,129476510367089,1), (293626620,438287047931503,1), (295701840,104547605995603,1), (296076060,226706995322578,0),
  (298178939,363395957528489,0), (298525500,141236428090528,0), (298763640,565202081151478,0), (299750220,577717188906628,1)
]

set_option maxRecDepth 4096 in
private def checkedArc81_4 : {xs : List Point // Path 580103632733625 (238473839,456094618208114,0) xs} :=
  ⟨arc81_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_4_ok : Path 580103632733625 (238473839,456094618208114,0) arc81_4 := checkedArc81_4.property

private def arc81_5 : List Point := [
  (303356340,133809374031103,1), (303730560,255968763358078,1), (305873820,565815947429503,1), (306751979,529096178314589,0),
  (308282879,562288631608589,1), (309201419,108032438567939,0), (309479940,273239515006228,0), (310732319,292556274314189,0),
  (311385060,184342943092078,0), (314372459,31825671531539,1), (315603540,261338273529103,0), (317508660,475104466519453,0),
  (319917719,466489097002814,1), (320496059,442036352536664,1), (320530079,474721698905339,1), (322979519,179767444535564,0),
  (323557859,382311773747789,1), (327306420,410663065420378,1), (328224960,460582768203328,1), (329715479,118994683011089,0),
  (332205300,113612445579403,1), (332777279,185379589599089,1), (337982339,318411448458989,0), (338866859,83688879803414,0),
  (338900879,469480785227339,0), (339859800,16764728238028,1), (344412119,568796099425439,1), (346595760,475322837922703,1),
  (349004819,88269826573814,1), (349283340,233714291017978,1), (350814240,325321094681353,0), (353637900,185456637248653,1)
]

set_option maxRecDepth 4096 in
private def checkedArc81_5 : {xs : List Point // Path 580103632733625 (299750220,577717188906628,1) xs} :=
  ⟨arc81_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc81_5_ok : Path 580103632733625 (299750220,577717188906628,1) arc81_5 := checkedArc81_5.property

private def cycle81 : Orbit := (580103632733625, 185456637248653, (arc81_0 ++ (arc81_1 ++ (arc81_2 ++ (arc81_3 ++ (arc81_4 ++ arc81_5))))))

set_option maxRecDepth 4096 in
private lemma cycle81_ok : OrbitValid cycle81 :=
  ⟨by decide, by decide, (joinPath arc81_0_ok (joinPath arc81_1_ok (joinPath arc81_2_ok (joinPath arc81_3_ok (joinPath arc81_4_ok arc81_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle82 : Orbit := (580103632733625, 376754836900951, [
  (32108519,115074421595888,0), (39667320,209783209278151,0), (52316399,247669537649288,0), (53887680,117089401296376,1),
  (56807039,19311282223988,1), (104407380,199961348829751,1), (133147919,197946369129263,1), (157546620,403151086856026,0),
  (171766980,310457278874251,0), (203875499,81925642582538,0), (208366139,433671019890863,0), (218918700,155762976811951,1),
  (222286680,393329226407626,0), (224083379,214520758635938,1), (225654660,50791843269676,0), (234187319,280818316662638,1),
  (239126580,420953208918751,1), (254395199,413413432716038,0), (258586020,568894981922776,1), (284707019,32202474062513,0),
  (286278300,266258906856451,1), (303118200,293882889367576,0), (304914899,164797590115913,0), (323326080,559073121474376,1),
  (353637900,376754836900951,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle82 : {o : Orbit // OrbitValid o} :=
  ⟨cycle82, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle82_ok : OrbitValid cycle82 := checkedCycle82.property

private def cycle83 : Orbit := (580103632733625, 510834878496451, [
  (3367980,168297495358501,0), (5987520,288615285851401,0), (12512999,470080811859413,1), (17003639,241722556434113,1),
  (39667320,343863250873651,0), (53887680,251169442891876,0), (90187020,426735198407026,1), (93344519,420357643339388,0),
  (107026920,454359180918151,1), (168562739,75978661367363,0), (171766980,444537320469751,1), (205446780,499785285492001,0),
  (208066320,39999443251276,1), (239126580,555033250514251,0), (265111499,387208864326038,1), (269602139,158850608900738,1),
  (303118200,427962930963076,1), (315631199,138593021725913,0), (320121839,490338399034238,1), (345943019,337485695806013,0),
  (353637900,510834878496451,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle83 : {o : Orbit // OrbitValid o} :=
  ⟨cycle83, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle83_ok : OrbitValid cycle83 := checkedCycle83.property

private def cycle84 : Orbit := (580103632733625, 552653002218826, [
  (33679800,27797334507451,1), (73442819,140623875776138,0), (93650699,273218991829538,0), (98141339,44860736404238,1),
  (101039400,138293264551951,0), (104407380,375859514147626,0), (123962519,472111665909638,0), (144170399,24603149229413,1),
  (148661039,376348526537738,0), (168399000,248789194596451,1), (205446780,541603409214376,0), (218918700,331661142129826,0),
  (225001919,554983613443013,0), (239126580,16747741503001,0), (255966480,44371724014126,1), (258586020,164689514507026,0),
  (275425920,192313497018151,1), (292265820,219937479529276,1), (295729499,438962886896288,1), (300220139,210604631470988,0),
  (326041319,57751928242763,1), (340165980,182491636569751,1), (346249199,190347044296163,1), (353637900,552653002218826,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle84 : {o : Orbit // OrbitValid o} :=
  ⟨cycle84, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle84_ok : OrbitValid cycle84 := checkedCycle84.property

private def cycle85 : Orbit := (580103632733625, 100252966105801, [
  (65482139,437325101371913,0), (95793959,56114142718388,1), (136209719,321304374825188,0), (144823140,453839942248201,1),
  (148191120,111302559110251,0), (165031020,138926541621376,1), (166521539,520197048905288,1), (196833359,138986090251763,0),
  (212182740,564335872292701,1), (215550720,221798489154751,1), (217041239,271581206305163,0), (266070420,304670436688126,0),
  (267560939,22965363705038,0), (299750220,359918401710376,1), (313222140,149976134625826,1), (348392459,553345827918638,1),
  (353637900,100252966105801,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle85 : {o : Orbit // OrbitValid o} :=
  ⟨cycle85, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle85_ok : OrbitValid cycle85 := checkedCycle85.property

private def cycle86 : Orbit := (580103632733625, 5715132941026, [
  (708059,318356360881313,1), (27692280,283182690608326,0), (34428240,178211557066051,0), (35510519,288890779536113,0),
  (51268140,205835539577176,1), (81539579,268633192361288,0), (84199500,143835045496651,0), (101039400,171459028007776,0),
  (101747459,401228308414688,0), (111851399,467525866441388,0), (115259760,78765220026001,1), (117879300,199083010518901,0),
  (132059279,20017349761163,1), (132099660,106389202537126,0), (134719200,226706993030026,1), (136549919,371762727069488,1),
  (185238900,309578940563401,1), (187069619,123146884469363,1), (199459260,216885132581626,0), (202786859,484100255948063,1),
  (212890799,550397813974763,1), (212931180,6942865497076,0), (219667140,482075364688426,1), (233098679,102889297294538,0),
  (249978960,299757080115001,1), (252598500,420074870607901,1), (288109019,206018832002738,0), (300498660,382629027648376,0),
  (334138079,185761244827913,1), (338628719,537506622136238,1), (351018360,465500975181751,1), (353637900,5715132941026,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle86 : {o : Orbit // OrbitValid o} :=
  ⟨cycle86, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle86_ok : OrbitValid cycle86 := checkedCycle86.property

private def cycle87 : Orbit := (580103632733625, 240682762838026, [
  (10852380,490526337994201,1), (16839900,268306745349151,1), (17588340,385555204451926,1), (21528299,484558835894888,0),
  (41736179,37050319214663,1), (46226819,388795696522988,0), (50519700,323554710371401,0), (64740060,230860902389626,1),
  (67359600,351178692882526,0), (96746519,140179853922863,1), (112463759,501133225401563,0), (115259760,313732849923001,0),
  (122567699,567430783428263,0), (142775579,119922266748038,0), (162983459,252517382801438,1), (165779460,396604797456376,1),
  (168399000,516922587949276,1), (193295279,451410056881538,1), (197785919,223051801456238,0), (199459260,451852762478626,1),
  (219667140,136939361851801,0), (223607099,70199098228013,0), (243814979,202794214281413,1), (249978960,534724710012001,1),
  (294334679,534282004414913,1), (297130680,380030407949701,0), (298825319,305923748989613,1), (313970580,407654390460826,1),
  (336798000,213058780326901,0), (349345019,57307906389488,1), (351018360,120364972345126,0), (353637900,240682762838026,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle87 : {o : Orbit // OrbitValid o} :=
  ⟨cycle87, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle87_ok : OrbitValid cycle87 := checkedCycle87.property

private def cycle88 : Orbit := (580103632733625, 497710757161126, [
  (30577619,107802653867663,1), (35068259,459548031175988,0), (85587959,210932188575863,1), (86819040,176044827476026,1),
  (103658940,203668809987151,1), (111409139,58079485347638,1), (131351220,481136367654451,0), (138087180,376165234112176,1),
  (168399000,193846949538751,1), (171018540,314164740031651,0), (186627359,293804136109238,0), (232390620,66776629987576,1),
  (238378140,424660670076151,0), (252864299,406141664987813,1), (262968239,472439223014513,1), (283176119,24930706334288,0),
  (319958100,442462792138876,0), (322577640,562780582631776,0), (333695819,356418496467788,1), (338186459,128060241042488,0),
  (339417540,10300932409276,1), (353637900,497710757161126,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle88 : {o : Orbit // OrbitValid o} :=
  ⟨cycle88, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle88_ok : OrbitValid cycle88 := checkedCycle88.property

private def cycle89 : Orbit := (580103632733625, 374134380061951, [
  (15574799,310232944680413,1), (45886619,509125618760513,1), (66094499,61617102080288,0), (121104839,164746636788488,1),
  (141455160,490155106608676,0), (146926019,11893933560263,1), (168399000,70270572439576,0), (187341779,277084165667063,1),
  (222144239,247618584321863,1), (222286680,390708769568626,0), (224906220,511026560061526,0), (255966480,445956734590876,0),
  (269438400,236014467506326,1), (275425920,13794874861276,1), (349004819,177637828627013,0), (353637900,374134380061951,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle89 : {o : Orbit // OrbitValid o} :=
  ⟨cycle89, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle89_ok : OrbitValid cycle89 := checkedCycle89.property

private def cycle90 : Orbit := (580103632733625, 291437129651176, [
  (16091460,201812653059526,0), (18024239,399983591416163,0), (43783740,479280210726826,0), (48336059,18772632762638,1),
  (49771260,257060618081776,1), (63991620,164366810100001,0), (73034579,503113126124363,1), (77463540,534528175749076,1),
  (88751819,283962864869438,0), (123554279,254497283524238,0), (149375459,101644580296013,1), (169583339,234239696349413,1),
  (174073979,5881440924113,0), (199895159,433132370429513,1), (218918700,70445269562176,1), (262702440,258288350637826,0),
  (282910320,523478582744626,0), (290830619,449706759936188,0), (336049560,146564688037276,1), (353637900,291437129651176,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle90 : {o : Orbit // OrbitValid o} :=
  ⟨cycle90, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle90_ok : OrbitValid cycle90 := checkedCycle90.property

private def cycle91 : Orbit := (580103632733625, 92762826974326, [
  (31189979,376333968444188,1), (40415760,43039658454301,1), (61501799,575226642524288,0), (65992439,346868387098988,0),
  (90187020,8663146884901,1), (91813619,194015683870763,0), (121247280,523696954147876,0), (141455160,208783553521051,0),
  (157546620,119159076929401,0), (158295060,236407536032176,1), (167031839,429740334632363,1), (168399000,369002652085576,0),
  (175134960,264031518543301,1), (182749079,210590073377438,0), (188606880,54089251458751,1), (202078800,424250617107826,0),
  (222286680,109337216481001,1), (239126580,136961198992126,0), (243372719,28271788804013,0), (263580599,160866904857413,1),
  (293892419,359759578937513,1), (314100299,492354694990913,0), (318590939,263996439565613,1), (334308179,44846178310688,1),
  (336798000,65138844463201,0), (342785520,423022884551776,1), (344412119,111143736337388,1), (353637900,92762826974326,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle91 : {o : Orbit // OrbitValid o} :=
  ⟨cycle91, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle91_ok : OrbitValid cycle91 := checkedCycle91.property

private def cycle92 : Orbit := (580103632733625, 40550224457251, [
  (2619540,160868014950151,0), (16493339,257234205111638,0), (41191859,161471065739738,0), (103658940,326611910016901,1),
  (114511320,576455485173076,0), (137740619,472701268698413,0), (192750959,575830803406613,1), (198710820,134471764995076,0),
  (218918700,399661997101876,1), (221538240,519979787594776,0), (252598500,454909962124126,1), (289299719,306957373631663,1),
  (319611539,505850047711763,1), (339819419,58341531031538,1), (353637900,40550224457251,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle92 : {o : Orbit // OrbitValid o} :=
  ⟨cycle92, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle92_ok : OrbitValid cycle92 := checkedCycle92.property

private def cycle93 : Orbit := (1826252177124375, 171464694522137, [
  (13397519,486758973148456,0), (18711000,1215037367164637,1), (32108519,1008545309469706,1), (37422000,432357862682762,1),
  (44906400,1580287802589512,1), (48648600,328000595418512,0), (50819519,1530331645790956,0), (63617400,797608298107637,1),
  (69530519,225865804987831,1), (82328400,14928793625762,1), (86070600,588893763579137,1), (88241519,747652141309081,0),
  (106952519,1269438477630331,0), (112266000,954144199004012,1), (119750400,275821961786387,1), (125663519,1791224813951581,0),
  (127234800,1423751901693137,1), (130977000,171464694522137,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle93 : {o : Orbit // OrbitValid o} :=
  ⟨cycle93, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle93_ok : OrbitValid cycle93 := checkedCycle93.property

private def cycle94 : Orbit := (1826252177124375, 522072114184637, [
  (18500519,1446804584047831,0), (29937600,1461287519562887,1), (37211519,142338743244706,1), (44906400,104643045127637,1),
  (48648600,678608015081012,1), (55922519,664125079565956,1), (63617400,1148215717770137,0), (67359600,1722180687723512,1),
  (74633519,1185911415887206,0), (93344519,1707697752208456,1), (112055519,403231911405331,1), (112266000,1304751618666512,1),
  (119750400,626429381448887,0), (123492600,1200394351402262,1), (130766519,925018247726581,0), (130977000,522072114184637,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle94 : {o : Orbit // OrbitValid o} :=
  ⟨cycle94, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle94_ok : OrbitValid cycle94 := checkedCycle94.property

private def cycle95 : Orbit := (1826252177124375, 1650203046863387, [
  (7484400,971880809645762,1), (11226600,1545845779599137,0), (11696519,1308624012769081,0), (18711000,867523542381512,0),
  (30407519,4158171965956,1), (37422000,84844037899637,1), (44906400,1232773977806387,0), (48648600,1806738947759762,0),
  (49118519,525944508287206,1), (56133000,1128416710542137,1), (67829519,1047730844608456,1), (82328400,1493667145967012,1),
  (86070600,241379938796012,0), (86540519,1569517180929706,0), (105251519,265051340126581,0), (119750400,1754560314127637,1),
  (123962519,786837676447831,1), (130977000,1650203046863387,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle95 : {o : Orbit // OrbitValid o} :=
  ⟨cycle95, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle95_ok : OrbitValid cycle95 := checkedCycle95.property

private def cycle96 : Orbit := (1826252177124375, 1180389104515637, [
  (5232719,863146350139081,1), (11226600,1076031837251387,1), (23943719,1384932686460331,0), (61365719,602253181978456,1),
  (67359600,554245500930137,0), (78586200,449888233665887,1), (97297200,1493460906308387,1), (104781600,815138669090762,0),
  (116008200,710781401826512,1), (117498719,341360013817831,1), (123492600,32459164608887,1), (130977000,1180389104515637,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle96 : {o : Orbit // OrbitValid o} :=
  ⟨cycle96, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle96_ok : OrbitValid cycle96 := checkedCycle96.property

private def cycle97 : Orbit := (1826252177124375, 898253251516637, [
  (3742200,1472218221470012,1), (5572919,1054949232660331,0), (14968800,1367860954205762,0), (22453200,689538716988137,0),
  (24283919,1576735568981581,0), (33679800,585181449723887,0), (37422000,1159146419677262,0), (42994919,272269728178456,0),
  (44906400,480824182459637,1), (52390800,1628754122366387,1), (61705919,794056064499706,0), (63617400,1524396855102137,0),
  (74844000,1420039587837887,0), (80416919,1315842400820956,0), (93555000,637360083356012,1), (99127919,11376560017831,1),
  (112266000,1680932755998512,1), (116008200,428645548827512,0), (117838919,533162896339081,1), (127234800,324288281563262,0),
  (130977000,898253251516637,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle97 : {o : Orbit // OrbitValid o} :=
  ⟨cycle97, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle97_ok : OrbitValid cycle97 := checkedCycle97.property

private def cycle98 : Orbit := (1826252177124375, 1645872014032262, [
  (3742200,393584806861262,1), (10675919,982765352141581,1), (14968800,289227539597012,0), (18711000,863192509550387,0),
  (29386919,1504551688462831,1), (33679800,1332800212239512,0), (37422000,80513005068512,0), (48097919,200085847659706,1),
  (52390800,550120707757637,0), (59875200,1698050647664387,1), (66808919,721872183980956,1), (71101800,1593693380400137,0),
  (82328400,1489336113135887,0), (85519919,1243658520302206,1), (93555000,1384978845871637,0), (101039400,706656608654012,1),
  (104230919,1765444856623456,0), (112266000,602299341389762,0), (119750400,1750229281296512,0), (122941919,460979015820331,1),
  (127234800,1071907044078887,0), (130977000,1645872014032262,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle98 : {o : Orbit // OrbitValid o} :=
  ⟨cycle98, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle98_ok : OrbitValid cycle98 := checkedCycle98.property

private def cycle99 : Orbit := (1826252177124375, 1021378327715762, [
  (2511119,1495270903824706,1), (7484400,343056090498137,1), (18711000,238698823233887,1), (21222119,190805063021581,0),
  (22453200,812663793187262,1), (48648600,1177914228612137,0), (74844000,1543164664037012,1), (77355119,1756164071985331,0),
  (78586200,290877456866012,0), (86070600,1438807396772762,1), (96066119,451698231182206,0), (97297200,1334450129508512,1),
  (114777119,973484567503456,1), (116008200,551770625026637,0), (130977000,1021378327715762,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle99 : {o : Orbit // OrbitValid o} :=
  ⟨cycle99, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle99_ok : OrbitValid cycle99 := checkedCycle99.property

private def cycle100 : Orbit := (1826252177124375, 766466109655262, [
  (6593519,1074542000229706,0), (7484400,88143872437637,0), (18711000,1810038782297762,0), (29937600,1705681515033512,1),
  (44015519,291862495747831,0), (48648600,923002010551637,1), (52390800,1496966980505012,1), (56133000,244679773334012,0),
  (62726519,813648832069081,1), (81437519,1335435168390331,0), (82328400,609930208758887,1), (100148519,30969327587206,1),
  (130977000,766466109655262,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle100 : {o : Orbit // OrbitValid o} :=
  ⟨cycle100, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle100_ok : OrbitValid cycle100 := checkedCycle100.property

private def cycle101 : Orbit := (1826252177124375, 948369488562512, [
  (12036719,139245148365331,0), (30747719,661031484686581,1), (37422000,1209262656723137,0), (49458719,1182817821007831,0),
  (52390800,1678870359412262,0), (59875200,1000548122194637,1), (67359600,322225884977012,1), (68169719,1704604157329081,0),
  (71101800,896190854930387,0), (97297200,1261441290355262,0), (104781600,583119053137637,0), (105591719,921924652847206,0),
  (116008200,478761785873387,1), (124302719,1443710989168456,0), (127234800,374404518609137,0), (130977000,948369488562512,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle101 : {o : Orbit // OrbitValid o} :=
  ⟨cycle101, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle101_ok : OrbitValid cycle101 := checkedCycle101.property

private def cycle102 : Orbit := (1826252177124375, 1063451218075262, [
  (14968800,1533058920764387,1), (15098519,492946162907206,0), (18711000,280771713593387,0), (26195400,1428701653500137,0),
  (29937600,176414446329137,0), (33809519,1014732499228456,1), (37422000,1324344386235887,1), (44906400,646022149018262,1),
  (48648600,1219987118971637,0), (52390800,1793952088925012,0), (52520519,1536518835549706,1), (67359600,437307614489762,1),
  (71231519,232052994746581,0), (74844000,1585237554396512,0), (82328400,906915317178887,0), (89942519,753839331067831,0),
  (108523800,1272165752603762,0), (127364519,1797412003710331,1), (130977000,1063451218075262,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle102 : {o : Orbit // OrbitValid o} :=
  ⟨cycle102, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle102_ok : OrbitValid cycle102 := checkedCycle102.property

private def cycle103 : Orbit := (1826252177124375, 1340018600291387, [
  (16119119,716716192515331,0), (29937600,452981828545262,1), (37422000,1600911768452012,0), (53541119,1760288865157831,0),
  (72252119,455823024354706,1), (78586200,609517729441637,0), (86070600,1757447669348387,0), (90963119,977609360675956,1),
  (93555000,1079125432130762,1), (109674119,1499395696997206,0), (116008200,870410897602262,1), (130977000,1340018600291387,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle103 : {o : Orbit // OrbitValid o} :=
  ⟨cycle103, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle103_ok : OrbitValid cycle103 := checkedCycle103.property


private def arc104_0 : List Point := [
  (13737719,1649423031110914,1), (13778100,255996501245603,1), (16459319,1552199229686164,1), (17690400,911790088694603,1),
  (29087100,486378331674353,0), (32108519,1056217114182289,0), (36741600,2745430498295603,0), (45927000,2530553037497603,1),
  (47077319,2287019001622414,0), (65828700,383525400743603,0), (70381019,2416125027921664,1), (73483200,624825801334853,0),
  (77695319,2643510317428039,0), (78926400,1328879468902103,0), (82628219,1221961009249039,1), (90282719,207625841152789,1),
  (93344519,760323862778539,0), (94235400,676494901692728,0), (108653519,623295807239164,0), (113246219,1578452325054664,0),
  (123622319,1854097694679289,0), (124853400,2398353416318978,1), (130126500,1149353911941353,1), (136250100,1090175261660603,1),
  (169549319,55809188915539,1), (174482219,2417544442042789,0), (186089400,1049910001250228,0), (212795100,2115974928427478,1),
  (217347419,697105341537664,1), (218918700,921810909754853,1), (220449600,2609494299772478,0), (228104100,2094137788102478,0),
  (238439819,1141660991576164,1), (246434519,1912233014922289,1), (261403319,242516738694289,1), (262634400,814614814248353,1),
  (267907500,1709476561277603,0), (277943400,1044996644677103,1), (281645219,197253199498414,0), (296954219,2077976909989039,1),
  (306180000,646007827450103,0), (314984819,2852600936039914,1), (315325019,2241427905321664,0), (316855919,2643886401511414,0),
  (327612600,186663580713728,1), (330293819,571711629093664,1), (339179400,327100656492728,0), (346833900,2333933852360228,0)
]

set_option maxRecDepth 4096 in
private def checkedArc104_0 : {xs : List Point // Path 2900518163668125 (0,452203207065728,0) xs} :=
  ⟨arc104_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_0_ok : Path 2900518163668125 (0,452203207065728,0) arc104_0 := checkedArc104_0.property

private def arc104_1 : List Point := [
  (352107000,328277435721353,1), (353597519,1205255596900414,0), (365844719,2407171800388414,0), (368566319,2436057484340539,0),
  (378091919,2474102635484539,0), (400415400,2005284890468978,1), (404157600,203587364465603,0), (405688500,1891270754483228,0),
  (407179019,2554244940477289,1), (415724400,1605119294013353,0), (419426219,1360080921804664,1), (419466600,2703939931678103,0),
  (423378900,1846419694604603,1), (424018919,675814129720789,1), (430142519,898443775334164,0), (431033400,952734726803978,0),
  (434735219,1096943380888414,1), (434775600,2051555364468728,1), (446342400,1183116557232728,0), (453996900,541650560185853,1),
  (460420319,1992217607234914,0), (473048100,1366415086771853,0), (482233500,16552257581978,1), (488316719,680399929189039,0),
  (491038319,1970380466909914,1), (491378519,1863645377699164,0), (495971219,927159614861539,1), (498692819,2091030667205539,0),
  (499033019,2740952490256039,1), (505197000,866562944732603,1), (508218419,2885732730610789,0), (511320600,1564041206713103,0),
  (512851500,2368958199092603,1), (518975100,670356238912478,0), (528160500,707697748868228,0), (534284100,900738069341228,0),
  (552274319,1043939788621789,1), (553505400,1786913487218978,0), (564861719,373588107622789,0), (564902100,2370377613213728,0),
  (572516219,2890318530079039,0), (580170719,236560052083414,0), (584763419,1191716569898914,1), (587825219,2879399959916539,0),
  (590546819,2403847702361164,1), (601643700,375882401629853,0), (605855819,2519038617575539,0), (607086900,2845468864473353,0)
]

set_option maxRecDepth 4096 in
private def checkedArc104_1 : {xs : List Point // Path 2900518163668125 (346833900,2333933852360228,0) xs} :=
  ⟨arc104_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_1_ok : Path 2900518163668125 (346833900,2333933852360228,0) arc104_1 := checkedArc104_1.property

private def arc104_2 : List Point := [
  (614741400,1321236469788353,0), (618443219,335373112054039,1), (633752219,2216096822544664,0), (636473819,353340225843664,0),
  (652123019,2379547817877289,0), (656756100,1861026315133103,1), (665941500,132835029812603,1), (672024719,2188800397138414,1),
  (673596000,1004682857288228,1), (679719600,1702161119268728,1), (685843200,1895201439741728,0), (687333719,1925662856222164,0),
  (688905000,604517260832603,0), (690055319,1828439054797414,1), (694988219,2424641512648414,0), (704214000,2852650857291353,1),
  (713018819,2820937082568664,0), (721904400,1925033399774603,0), (725606219,763381062424039,1), (725646600,123335873771228,1),
  (728668019,1568298054803539,1), (748569719,1755879090195289,0), (750141000,1652154067924478,1), (752522400,1881359119124603,0),
  (756224219,1498200834360289,1), (766600319,1899955689361789,0), (770042700,514002314185478,1), (774254819,1137839492019289,0),
  (775485900,83070613360853,0), (779228100,1181891251025603,1), (780759000,2365136699535728,0), (783140400,1459356382343978,1),
  (786882600,2558177020008728,0), (802191600,1149135540538103,0), (809846100,1642654911883103,1), (820181819,1609521723039289,0),
  (821412900,900325590023978,0), (832769219,1065279527417164,0), (832809600,601023318380603,0), (840464100,1598980631233103,1),
  (863427600,2701210289137478,0), (864958500,983937573979478,1), (867339900,78157256787728,1), (871041719,1164092587387789,1),
  (874103519,2851775977405414,1), (874994400,2337209423408978,0), (880267500,1844866831292603,0), (886350719,144298134210289,0)
]

set_option maxRecDepth 4096 in
private def checkedArc104_2 : {xs : List Point // Path 2900518163668125 (607086900,2845468864473353,0) xs} :=
  ⟨arc104_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_2_ok : Path 2900518163668125 (607086900,2845468864473353,0) arc104_2 := checkedArc104_2.property

private def arc104_3 : List Point := [
  (897957900,1547796800660228,0), (910885500,2305630492150103,1), (921561419,1329836482454539,0), (939972600,2465915102135603,0),
  (949158000,2503256612091353,1), (950648519,2418854670462289,0), (955241219,473493024609664,1), (973612019,1898038873711039,1),
  (980926319,2377643133971164,1), (990451919,19608062954539,0), (993513719,2337838879856539,1), (1001168219,2584598565529039,1),
  (1011884519,735757079912914,1), (1016517600,1978400944379978,0), (1028084400,1740509564028353,1), (1042162319,2712297309451789,0),
  (1047135600,673631809961228,0), (1050157019,456241683752914,1), (1054790100,2806574491205603,1), (1057811519,1207439310932914,0),
  (1062404219,901500974979664,1), (1065125819,1687043571193039,0), (1065466019,1706417967359164,1), (1071630000,1950231033360728,0),
  (1077713219,1647239317078414,0), (1077753600,756067014688103,1), (1083877200,1453545276668603,0), (1091531700,559860308867978,0),
  (1096974900,2398899344827103,0), (1103398319,2038075601917414,1), (1115985719,1872161862425914,1), (1116026100,1458131076136853,0),
  (1134016319,2268457432346164,0), (1155829500,569031907804478,0), (1172288819,2367270492316789,0), (1186447500,20919685646978,1),
  (1192571100,1222835889134978,0), (1195592519,100296296455414,0), (1207880100,1453217719563728,1), (1209411000,366492431290103,1),
  (1215494219,2305629097877164,1), (1218556019,1975560721864789,1), (1223148719,282418046765914,1), (1223189100,44176240093103,0),
  (1227101400,2339393137441478,1), (1232374500,2855926428340103,1), (1233865019,325218841802914,1), (1238457719,649827932734039,1)
]

set_option maxRecDepth 4096 in
private def checkedArc104_3 : {xs : List Point // Path 2900518163668125 (886350719,144298134210289,0) xs} :=
  ⟨arc104_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_3_ok : Path 2900518163668125 (886350719,144298134210289,0) arc104_3 := checkedArc104_3.property

private def arc104_4 : List Point := [
  (1246112219,266040191522164,0), (1256488319,1676670929538664,0), (1258359419,1467956395010164,0), (1270647000,1540238723758853,1),
  (1276730219,2892502244111539,0), (1276770600,2742154927246853,1), (1279451819,2795278442686789,1), (1279792019,2310214897345414,0),
  (1281322919,2586563908158289,1), (1292079600,72018594007478,0), (1299693719,1615029535099039,1), (1311300900,958194011885228,0),
  (1322657219,2859746533624039,0), (1337966219,2722718478084664,0), (1338006600,1015383056047478,1), (1344130200,2217299259535478,0),
  (1347192000,1557162507510728,0), (1355996819,2866795077251164,1), (1356337019,2003403075779164,1), (1357227900,262135164025853,1),
  (1376279100,1591337632119353,0), (1377810000,504612343845728,1), (1383933600,949871635072478,1), (1386614819,196658744011789,1),
  (1388485919,2888462373151414,0), (1394609519,1345559223488539,0), (1403154900,1962156538327103,1), (1410809400,2834004365802728,0),
  (1413020700,1488484701188603,1), (1419103919,2866625232826414,1), (1437474719,760105491375289,0), (1483401719,349021324757164,1),
  (1491056219,1478547408067789,0), (1492627500,845271732915728,0), (1498751100,2551625877911228,1), (1504874700,348585976223603,1),
  (1506405600,1153502968603103,0), (1507936500,823434592590728,1), (1516741319,608288839138039,0), (1517081519,2393196030580414,0),
  (1520183700,1209515233536728,0), (1524395819,1485595951694914,0), (1525626900,400255076581478,1), (1532390519,238416209011039,1),
  (1540935900,630636907010228,1), (1547699519,227497638848539,0), (1555013819,1715977782123664,0), (1556244900,2122113591207728,1)
]

set_option maxRecDepth 4096 in
private def checkedArc104_4 : {xs : List Point // Path 2900518163668125 (1238457719,649827932734039,1) xs} :=
  ⟨arc104_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_4_ok : Path 2900518163668125 (1238457719,649827932734039,1) arc104_4 := checkedArc104_4.property

private def arc104_5 : List Point := [
  (1559987100,320416065204353,1), (1563899400,2615632962552728,0), (1570322819,443964358192414,0), (1573765200,628647300891728,0),
  (1576827000,2364590771027603,1), (1579848419,986447450843914,0), (1582950600,1170426752354978,0), (1593286319,1814790842094289,0),
  (1598219219,393241533915289,1), (1616249819,32880191574289,0), (1616590019,2448334809901039,0), (1624244519,2695094495573539,0),
  (1625135400,2149955945122103,1), (1632789900,1508489948075228,0), (1638063000,1016147355958853,0), (1644146219,2630456560211539,0),
  (1664047919,295847888065789,1), (1667150100,2689745790466853,1), (1673273700,486705888779228,1), (1690113600,2530880594602478,0),
  (1701680400,2292989214250853,1), (1709974919,263092177578289,0), (1715758319,88018970894914,1), (1716098519,1746816676960414,0),
  (1724643900,2260233503763353,1), (1726855200,1293042295279853,1), (1731407519,1483679136044164,0), (1743654719,2307266883401539,0),
  (1746376319,2714481023484289,1), (1759004100,2810941919270603,1), (1761685319,433591716538039,0), (1768189500,452203207065728,0)
]

set_option maxRecDepth 4096 in
private def checkedArc104_5 : {xs : List Point // Path 2900518163668125 (1556244900,2122113591207728,1) xs} :=
  ⟨arc104_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_5_ok : Path 2900518163668125 (1556244900,2122113591207728,1) arc104_5 := checkedArc104_5.property

private def cycle104 : Orbit := (2900518163668125, 452203207065728, (arc104_0 ++ (arc104_1 ++ (arc104_2 ++ (arc104_3 ++ (arc104_4 ++ arc104_5))))))

set_option maxRecDepth 4096 in
private lemma cycle104_ok : OrbitValid cycle104 :=
  ⟨by decide, by decide, (joinPath arc104_0_ok (joinPath arc104_1_ok (joinPath arc104_2_ok (joinPath arc104_3_ok (joinPath arc104_4_ok arc104_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc105_0 : List Point := [
  (32108519,530086102913089,1), (33679800,2120428619442578,1), (101039400,352493738730578,0), (413513100,852794755320953,1),
  (437837400,214373826174953,1), (606236400,1595572951731203,1), (666111600,24075279987203,0), (757795500,518237633797328,0),
  (774635400,76253913619328,0), (817970519,1819205286765589,0)
]

set_option maxRecDepth 4096 in
private def checkedArc105_0 : {xs : List Point // Path 2900518163668125 (0,103877896130453,0) xs} :=
  ⟨arc105_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_0_ok : Path 2900518163668125 (0,103877896130453,0) arc105_0 := checkedArc105_0.property

private def arc105_1 : List Point := [
  (1002909600,2786473531099703,1), (1195632900,628733563841828,1), (1431391500,241997808686078,1), (1599790500,1623196934242328,1),
  (1616630400,1181213214064328,0)
]

set_option maxRecDepth 4096 in
private def checkedArc105_1 : {xs : List Point // Path 2900518163668125 (817970519,1819205286765589,0) xs} :=
  ⟨arc105_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_1_ok : Path 2900518163668125 (817970519,1819205286765589,0) arc105_1 := checkedArc105_1.property

private def arc105_2 : List Point := [
  (1768189500,103877896130453,1)
]

set_option maxRecDepth 4096 in
private def checkedArc105_2 : {xs : List Point // Path 2900518163668125 (1616630400,1181213214064328,0) xs} :=
  ⟨arc105_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_2_ok : Path 2900518163668125 (1616630400,1181213214064328,0) arc105_2 := checkedArc105_2.property

private def cycle105 : Orbit := (2900518163668125, 103877896130453, (arc105_0 ++ (arc105_1 ++ arc105_2)))

set_option maxRecDepth 4096 in
private lemma cycle105_ok : OrbitValid cycle105 :=
  ⟨by decide, by decide, (joinPath arc105_0_ok (joinPath arc105_1_ok arc105_2_ok rfl) rfl), by decide +kernel⟩


private def arc106_0 : List Point := [
  (93344519,553015100254339,0), (185238900,1882185418496828,1), (245114100,310687746752828,0), (606236400,2434665068719328,0),
  (690435900,224746467829328,1), (757795500,1357329750785453,1), (774635400,915346030607453,0)
]

set_option maxRecDepth 4096 in
private def checkedArc106_0 : {xs : List Point // Path 2900518163668125 (0,942970013118578,0) xs} :=
  ⟨arc106_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_0_ok : Path 2900518163668125 (0,942970013118578,0) arc106_0 := checkedArc106_0.property

private def arc106_1 : List Point := [
  (879206519,1842134284106839,1), (918710100,34447921641578,0), (1002909600,725047484419703,1), (1171308600,2106246609975953,1),
  (1195632900,1467825680829953,0), (1423907100,1277527134642203,0)
]

set_option maxRecDepth 4096 in
private def checkedArc106_1 : {xs : List Point // Path 2900518163668125 (774635400,915346030607453,0) xs} :=
  ⟨arc106_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_1_ok : Path 2900518163668125 (774635400,915346030607453,0) arc106_1 := checkedArc106_1.property

private def arc106_2 : List Point := [
  (1768189500,942970013118578,1)
]

set_option maxRecDepth 4096 in
private def checkedArc106_2 : {xs : List Point // Path 2900518163668125 (1423907100,1277527134642203,0) xs} :=
  ⟨arc106_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_2_ok : Path 2900518163668125 (1423907100,1277527134642203,0) arc106_2 := checkedArc106_2.property

private def cycle106 : Orbit := (2900518163668125, 942970013118578, (arc106_0 ++ (arc106_1 ++ arc106_2)))

set_option maxRecDepth 4096 in
private lemma cycle106_ok : OrbitValid cycle106 :=
  ⟨by decide, by decide, (joinPath arc106_0_ok (joinPath arc106_1_ok arc106_2_ok rfl) rfl), by decide +kernel⟩


private def arc107_0 : List Point := [
  (84199500,1107294494064203,1), (123962519,2077793423447464,1), (252598500,2488493619620453,1), (420997500,969174581508578,1),
  (437837400,527190861330578,0), (666111600,336892315142828,1), (690435900,2598989549664953,1), (750311100,1027491877920953,1),
  (774635400,389070948774953,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_0 : {xs : List Point // Path 2900518163668125 (0,416694931286078,0) xs} :=
  ⟨arc107_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_0_ok : Path 2900518163668125 (0,416694931286078,0) arc107_0 := checkedArc107_0.property

private def arc107_1 : List Point := [
  (909824519,466394443631839,0), (1027233900,2460869637109328,0), (1431391500,554814843841703,0), (1592306100,2132451178365953,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_1 : {xs : List Point // Path 2900518163668125 (774635400,389070948774953,0) xs} :=
  ⟨arc107_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_1_ok : Path 2900518163668125 (774635400,389070948774953,0) arc107_1 := checkedArc107_1.property

private def arc107_2 : List Point := [
  (1700829900,2184629811998078,0), (1768189500,416694931286078,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_2 : {xs : List Point // Path 2900518163668125 (1592306100,2132451178365953,0) xs} :=
  ⟨arc107_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_2_ok : Path 2900518163668125 (1592306100,2132451178365953,0) arc107_2 := checkedArc107_2.property

private def cycle107 : Orbit := (2900518163668125, 416694931286078, (arc107_0 ++ (arc107_1 ++ arc107_2)))

set_option maxRecDepth 4096 in
private lemma cycle107_ok : OrbitValid cycle107 :=
  ⟨by decide, by decide, (joinPath arc107_0_ok (joinPath arc107_1_ok arc107_2_ok rfl) rfl), by decide +kernel⟩


private def arc108_0 : List Point := [
  (136209719,2284154399518714,1), (235758600,2896520586593078,1), (488357100,2067801111259328,1), (572556600,2758400674037453,1)
]

set_option maxRecDepth 4096 in
private def checkedArc108_0 : {xs : List Point // Path 2900518163668125 (0,382738178080703,0) xs} :=
  ⟨arc108_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc108_0_ok : Path 2900518163668125 (0,382738178080703,0) arc108_0 := checkedArc108_0.property

private def arc108_1 : List Point := [
  (892514700,161746317991703,1), (1060913700,1542945443547953,1), (1077753600,1100961723369953,0), (1246152600,2482160848926203,1),
  (1313512200,714225968214203,0)
]

set_option maxRecDepth 4096 in
private def checkedArc108_1 : {xs : List Point // Path 2900518163668125 (572556600,2758400674037453,1) xs} :=
  ⟨arc108_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc108_1_ok : Path 2900518163668125 (572556600,2758400674037453,1) arc108_1 := checkedArc108_1.property

private def arc108_2 : List Point := [
  (1768189500,382738178080703,1)
]

set_option maxRecDepth 4096 in
private def checkedArc108_2 : {xs : List Point // Path 2900518163668125 (1313512200,714225968214203,0) xs} :=
  ⟨arc108_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc108_2_ok : Path 2900518163668125 (1313512200,714225968214203,0) arc108_2 := checkedArc108_2.property

private def cycle108 : Orbit := (2900518163668125, 382738178080703, (arc108_0 ++ (arc108_1 ++ arc108_2)))

set_option maxRecDepth 4096 in
private lemma cycle108_ok : OrbitValid cycle108 :=
  ⟨by decide, by decide, (joinPath arc108_0_ok (joinPath arc108_1_ok arc108_2_ok rfl) rfl), by decide +kernel⟩


private def arc109_0 : List Point := [
  (24324300,1666543657787453,0), (136549919,2759294177756839,0), (252598500,1476245111599703,1), (336798000,2166844674377828,1),
  (445321800,2219023308009953,1), (462161700,1777039587831953,0), (512681400,451088427297953,1), (782119800,2080903395454328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc109_0 : {xs : List Point // Path 2900518163668125 (0,2304964586933453,0) xs} :=
  ⟨arc109_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc109_0_ok : Path 2900518163668125 (0,2304964586933453,0) arc109_0 := checkedArc109_0.property

private def arc109_1 : List Point := [
  (883159200,2329519238054453,1), (933678900,1003568077520453,1), (1034718300,1252183920120578,0), (1094593500,2581204412044703,1),
  (1118877419,1470174993904339,1), (1178793000,371285811154703,0), (1304156700,2881998888276953,0), (1347192000,1752484936710953,1),
  (1371516300,1114064007564953,0), (1515591000,233165898599078,1), (1539915300,2495263133121203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc109_1 : {xs : List Point // Path 2900518163668125 (782119800,2080903395454328,1) xs} :=
  ⟨arc109_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc109_1_ok : Path 2900518163668125 (782119800,2080903395454328,1) arc109_1 := checkedArc109_1.property

private def arc109_2 : List Point := [
  (1768189500,2304964586933453,0)
]

set_option maxRecDepth 4096 in
private def checkedArc109_2 : {xs : List Point // Path 2900518163668125 (1539915300,2495263133121203,1) xs} :=
  ⟨arc109_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc109_2_ok : Path 2900518163668125 (1539915300,2495263133121203,1) arc109_2 := checkedArc109_2.property

private def cycle109 : Orbit := (2900518163668125, 2304964586933453, (arc109_0 ++ (arc109_1 ++ arc109_2)))

set_option maxRecDepth 4096 in
private lemma cycle109_ok : OrbitValid cycle109 :=
  ⟨by decide, by decide, (joinPath arc109_0_ok (joinPath arc109_1_ok arc109_2_ok rfl) rfl), by decide +kernel⟩


private def arc110_0 : List Point := [
  (7484400,1938743611938578,0), (168399000,615861782794703,0), (197785919,1647237806706214,0), (377962200,916656259026953,1),
  (420997500,2687660471129078,1), (445321800,2049239541983078,0), (765279900,2353103349605453,0), (782119800,1911119629427453,0),
  (841995000,339621957683453,0)
]

set_option maxRecDepth 4096 in
private def checkedArc110_0 : {xs : List Point // Path 2900518163668125 (0,2135180820906578,0) xs} :=
  ⟨arc110_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc110_0_ok : Path 2900518163668125 (0,2135180820906578,0) arc110_0 := checkedArc110_0.property

private def arc110_1 : List Point := [
  (883159200,2159735472027578,1), (926194500,1030221520461578,1), (1010394000,1720821083239703,1), (1034718300,1082400154093703,1),
  (1180113419,358118622853714,0), (1203117300,2463599279649953,1), (1455715800,1634879804316203,1), (1539915300,2325479367094328,0),
  (1607274900,557544486382328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc110_1 : {xs : List Point // Path 2900518163668125 (841995000,339621957683453,0) xs} :=
  ⟨arc110_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc110_1_ok : Path 2900518163668125 (841995000,339621957683453,0) arc110_1 := checkedArc110_1.property

private def arc110_2 : List Point := [
  (1768189500,2135180820906578,0)
]

set_option maxRecDepth 4096 in
private def checkedArc110_2 : {xs : List Point // Path 2900518163668125 (1607274900,557544486382328,1) xs} :=
  ⟨arc110_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc110_2_ok : Path 2900518163668125 (1607274900,557544486382328,1) arc110_2 := checkedArc110_2.property

private def cycle110 : Orbit := (2900518163668125, 2135180820906578, (arc110_0 ++ (arc110_1 ++ arc110_2)))

set_option maxRecDepth 4096 in
private lemma cycle110_ok : OrbitValid cycle110 :=
  ⟨by decide, by decide, (joinPath arc110_0_ok (joinPath arc110_1_ok arc110_2_ok rfl) rfl), by decide +kernel⟩


private def arc111_0 : List Point := [
  (59875200,799839690032828,1), (151559100,1294002043842953,0), (283176119,220544638806214,1), (404157600,465282568509203,0),
  (420997500,23298848331203,1), (522036900,271914690931328,1), (649271700,2733518465811578,1)
]

set_option maxRecDepth 4096 in
private def checkedArc111_0 : {xs : List Point // Path 2900518163668125 (0,2371337361776828,0) xs} :=
  ⟨arc111_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc111_0_ok : Path 2900518163668125 (0,2371337361776828,0) arc111_0 := checkedArc111_0.property

private def arc111_1 : List Point := [
  (986069700,2595398553255953,0), (1069038119,1509663822658714,0), (1154468700,1076079515144078,0), (1322867700,2457278640700328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc111_1 : {xs : List Point // Path 2900518163668125 (649271700,2733518465811578,1) xs} :=
  ⟨arc111_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc111_1_ok : Path 2900518163668125 (649271700,2733518465811578,1) arc111_1 := checkedArc111_1.property

private def arc111_2 : List Point := [
  (1575466200,1628559165366578,0), (1683990000,1680737798998703,1), (1768189500,2371337361776828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc111_2 : {xs : List Point // Path 2900518163668125 (1322867700,2457278640700328,1) xs} :=
  ⟨arc111_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc111_2_ok : Path 2900518163668125 (1322867700,2457278640700328,1) arc111_2 := checkedArc111_2.property

private def cycle111 : Orbit := (2900518163668125, 2371337361776828, (arc111_0 ++ (arc111_1 ++ arc111_2)))

set_option maxRecDepth 4096 in
private lemma cycle111_ok : OrbitValid cycle111 :=
  ⟨by decide, by decide, (joinPath arc111_0_ok (joinPath arc111_1_ok arc111_2_ok rfl) rfl), by decide +kernel⟩


private def arc112_0 : List Point := [
  (399524519,2559302367613714,1), (420997500,142092891699203,0), (581912100,1719729226223453,1), (673596000,2213891580033578,0),
  (707275800,1329924139677578,0)
]

set_option maxRecDepth 4096 in
private def checkedArc112_0 : {xs : List Point // Path 2900518163668125 (0,2490131405144828,0) xs} :=
  ⟨arc112_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc112_0_ok : Path 2900518163668125 (0,2490131405144828,0) arc112_0 := checkedArc112_0.property

private def arc112_1 : List Point := [
  (1185386519,947903387798089,0)
]

set_option maxRecDepth 4096 in
private def checkedArc112_1 : {xs : List Point // Path 2900518163668125 (707275800,1329924139677578,0) xs} :=
  ⟨arc112_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc112_1_ok : Path 2900518163668125 (707275800,1329924139677578,0) arc112_1 := checkedArc112_1.property

private def arc112_2 : List Point := [
  (1592306100,1305369488556578,0), (1616630400,666948559410578,1), (1700829900,1357548122188703,1), (1768189500,2490131405144828,0)
]

set_option maxRecDepth 4096 in
private def checkedArc112_2 : {xs : List Point // Path 2900518163668125 (1185386519,947903387798089,0) xs} :=
  ⟨arc112_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc112_2_ok : Path 2900518163668125 (1185386519,947903387798089,0) arc112_2 := checkedArc112_2.property

private def cycle112 : Orbit := (2900518163668125, 2490131405144828, (arc112_0 ++ (arc112_1 ++ arc112_2)))

set_option maxRecDepth 4096 in
private lemma cycle112_ok : OrbitValid cycle112 :=
  ⟨by decide, by decide, (joinPath arc112_0_ok (joinPath arc112_1_ok arc112_2_ok rfl) rfl), by decide +kernel⟩


private def arc113_0 : List Point := [
  (303118200,531885846500453,1), (442389719,128828649441214,1), (639916200,393765933944828,1), (724115700,1084365496722953,1)
]

set_option maxRecDepth 4096 in
private def checkedArc113_0 : {xs : List Point // Path 2900518163668125 (0,2686556482368203,0) xs} :=
  ⟨arc113_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc113_0_ok : Path 2900518163668125 (0,2686556482368203,0) arc113_0 := checkedArc113_0.property

private def arc113_1 : List Point := [
  (1228251719,1417947833293714,1), (1390227300,1004562880579703,1), (1414551600,366141951433703,1), (1431391500,2824676394923828,0),
  (1474426800,1695162443357828,0), (1558626300,2385762006135953,0)
]

set_option maxRecDepth 4096 in
private def checkedArc113_1 : {xs : List Point // Path 2900518163668125 (724115700,1084365496722953,1) xs} :=
  ⟨arc113_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc113_1_ok : Path 2900518163668125 (724115700,1084365496722953,1) arc113_1 := checkedArc113_1.property

private def arc113_2 : List Point := [
  (1751349600,228022038878078,0), (1768189500,2686556482368203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc113_2 : {xs : List Point // Path 2900518163668125 (1558626300,2385762006135953,0) xs} :=
  ⟨arc113_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc113_2_ok : Path 2900518163668125 (1558626300,2385762006135953,0) arc113_2 := checkedArc113_2.property

private def cycle113 : Orbit := (2900518163668125, 2686556482368203, (arc113_0 ++ (arc113_1 ++ arc113_2)))

set_option maxRecDepth 4096 in
private lemma cycle113_ok : OrbitValid cycle113 :=
  ⟨by decide, by decide, (joinPath arc113_0_ok (joinPath arc113_1_ok arc113_2_ok rfl) rfl), by decide +kernel⟩


private def arc114_0 : List Point := [
  (245114100,455904729914078,0), (413513100,1837103855470328,1), (420997500,1640666646502328,0), (454677300,756699206146328,0),
  (505197000,2331266209280453,0), (707275800,2828497894480703,0), (774635400,1060563013768703,1), (791475300,618579293590703,1),
  (841995000,2193146296724828,0)
]

set_option maxRecDepth 4096 in
private def checkedArc114_0 : {xs : List Point // Path 2900518163668125 (0,1088186996279828,0) xs} :=
  ⟨arc114_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc114_0_ok : Path 2900518163668125 (0,1088186996279828,0) arc114_0 := checkedArc114_0.property

private def arc114_1 : List Point := [
  (950648519,369583121524339,0), (1364031900,93723625879328,1), (1532430900,1474922751435578,1), (1616630400,2165522314213703,1),
  (1633470300,1723538594035703,0)
]

set_option maxRecDepth 4096 in
private def checkedArc114_1 : {xs : List Point // Path 2900518163668125 (841995000,2193146296724828,0) xs} :=
  ⟨arc114_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc114_1_ok : Path 2900518163668125 (841995000,2193146296724828,0) arc114_1 := checkedArc114_1.property

private def arc114_2 : List Point := [
  (1736510519,1658702305376839,1), (1760705100,1284624205247828,0), (1768189500,1088186996279828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc114_2 : {xs : List Point // Path 2900518163668125 (1633470300,1723538594035703,0) xs} :=
  ⟨arc114_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc114_2_ok : Path 2900518163668125 (1633470300,1723538594035703,0) arc114_2 := checkedArc114_2.property

private def cycle114 : Orbit := (2900518163668125, 1088186996279828, (arc114_0 ++ (arc114_1 ++ arc114_2)))

set_option maxRecDepth 4096 in
private lemma cycle114_ok : OrbitValid cycle114 :=
  ⟨by decide, by decide, (joinPath arc114_0_ok (joinPath arc114_1_ok arc114_2_ok rfl) rfl), by decide +kernel⟩


private def arc115_0 : List Point := [
  (137740619,1963148436741214,0), (319958100,1139504276043578,1), (396673200,2026541047789703,1), (733471200,1888421135234078,0)
]

set_option maxRecDepth 4096 in
private def checkedArc115_0 : {xs : List Point // Path 2900518163668125 (0,835640468421203,0) xs} :=
  ⟨arc115_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc115_0_ok : Path 2900518163668125 (0,835640468421203,0) arc115_0 := checkedArc115_0.property

private def arc115_1 : List Point := [
  (923602619,351749456925589,0), (986069700,1059701659900328,1), (993554100,863264450932328,0), (1431391500,973760380976828,0),
  (1515591000,1664359943754953,0)
]

set_option maxRecDepth 4096 in
private def checkedArc115_1 : {xs : List Point // Path 2900518163668125 (733471200,1888421135234078,0) xs} :=
  ⟨arc115_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc115_1_ok : Path 2900518163668125 (733471200,1888421135234078,0) arc115_1 := checkedArc115_1.property

private def arc115_2 : List Point := [
  (1768189500,835640468421203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc115_2 : {xs : List Point // Path 2900518163668125 (1515591000,1664359943754953,0) xs} :=
  ⟨arc115_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc115_2_ok : Path 2900518163668125 (1515591000,1664359943754953,0) arc115_2 := checkedArc115_2.property

private def cycle115 : Orbit := (2900518163668125, 835640468421203, (arc115_0 ++ (arc115_1 ++ arc115_2)))

set_option maxRecDepth 4096 in
private lemma cycle115_ok : OrbitValid cycle115 :=
  ⟨by decide, by decide, (joinPath arc115_0_ok (joinPath arc115_1_ok arc115_2_ok rfl) rfl), by decide +kernel⟩


private def arc116_0 : List Point := [
  (612360,388884110351351,0), (1315440,2009776584727526,1), (1490519,1068588786996538,0), (1632960,2681856634944101,1),
  (1694639,554680805634763,0), (4082400,1067371339295876,0), (4756439,421037506845763,1), (5103000,1359406695908876,0),
  (5164679,1680006878956213,1), (6123600,365125301677751,1), (6735960,1998172166602226,0), (7144200,1514705158853501,1),
  (7348320,201041029275701,1), (10206000,246949977285626,1), (10818360,879528258220226,0), (11226600,2968694752159751,1),
  (11288279,1841492531659588,0), (12542040,2792456089209401,0), (13329479,3133996472262463,1), (13352159,678947074611613,0),
  (13737719,1391560092403288,0), (15393359,685134264370363,1), (15921360,1339236457295351,0), (16941960,59106896209976,1),
  (17820119,1975630805629288,0), (17962560,2780851671084101,1), (20473679,1297638551865463,0), (20496359,1415222655902863,0),
  (21024360,2799413240360351,0), (21727440,704279545631276,0), (22453200,464120337817751,1), (22537559,992637595380238,0),
  (22923119,3277415530870288,1), (24086160,959961725083976,0), (24494400,762342884189501,0), (24556079,1881709265091463,1),
  (24578759,2713913786264488,1), (25515000,482681907094001,0), (25576679,2456499193679338,0), (25809840,2729965472646026,1),
  (26189039,2915712417573763,1), (27556200,2924765704872626,0), (27760320,2611570159284701,1), (28026119,2864111254985788,0),
  (28168560,841786400691851,1), (28576800,1930484310641501,0), (28661159,153654664093738,0), (29681759,2014761343525738,0)
]

set_option maxRecDepth 4096 in
private def checkedArc116_0 : {xs : List Point // Path 3287253918823875 (0,2186015247677876,0) xs} :=
  ⟨arc116_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_0_ok : Path 3287253918823875 (0,2186015247677876,0) arc116_0 := checkedArc116_0.property

private def arc116_1 : List Point := [
  (30702359,302765937279613,1), (31722959,162935448731863,1), (32108519,1304320716804913,0), (33741479,2624172036141463,0),
  (34784759,886836650505613,1), (36015840,3220609620514901,1), (37036440,225391058304026,0), (38374560,2904595466259101,1),
  (39077640,380689521248651,0), (39252719,1611824047814788,1), (39865079,2213961355136338,0), (40273319,2758310310111163,1),
  (40415760,1058956761223976,1), (41906279,505059543769588,1), (42139440,2400188258504651,1), (43160040,1834679114554901,0),
  (43477560,1077518330500226,1), (47242440,716035206172901,1), (48029879,3239178698161213,1), (50621760,2407145409655601,1),
  (51091679,961674147965338,0), (51324840,2027100716052026,1), (52134959,2797440848007613,1), (53155559,1085445441761488,0),
  (54091800,1370543637474626,1), (54704160,1860197834982101,1), (56194679,119597621799463,1), (56745360,1015027713936851,1),
  (57448440,2635920188313026,1), (57765960,20746319705726,1), (58235879,1412101562402338,0), (61236000,1985550299494376,0),
  (63338879,2713886287643338,1), (63889560,3059275210227851,1), (64592640,678293348644526,0), (65318400,2153223141956501,1),
  (65613240,112784204694776,1), (67359600,307584436921376,1), (67421279,2154564333452338,0), (68675040,131345773971026,0),
  (68850119,129373381618288,0), (69870719,1704631894196038,1), (71033760,2816737371684851,0), (71095439,1193817507713638,0),
  (71442000,2476194447363251,0), (71503679,1166470128979963,1), (71646120,2734695235483826,1), (71736840,1579148177518526,1)
]

set_option maxRecDepth 4096 in
private def checkedArc116_1 : {xs : List Point // Path 3287253918823875 (29681759,2014761343525738,0) xs} :=
  ⟨arc116_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_1_ok : Path 3287253918823875 (29681759,2014761343525738,0) arc116_1 := checkedArc116_1.property

private def arc116_2 : List Point := [
  (73136639,2629245531743638,1), (75586079,35451841080463,0), (75608759,1868124946243363,0), (76136760,417963902217476,1),
  (77649959,1159691718866488,1), (79668479,1048294804587838,1), (79691159,2452195659469363,1), (79810920,497407418719826,0),
  (83750879,2775758185230838,0), (85322160,902420860327601,0), (85383839,808355585743513,1), (86835359,615837739072363,0),
  (89404560,3071030870769476,0), (90486839,2681836644693013,1), (91303319,912052886100163,1), (92058120,714577779251951,1),
  (92528039,115390332763513,1), (92958959,2206564226046988,0), (93979559,1780885570644988,0), (95936400,52053499885001,1),
  (96406319,3071382111903913,0), (96957000,1201633357060751,1), (97426919,358918121667913,0), (101243520,55642069945076,1),
  (102672360,3151464337633226,1), (104571119,1095193702959163,1), (107163000,834733004366876,0), (107837039,1591035090225388,1),
  (108387720,670648731964826,0), (109499040,521757447748151,0), (111307079,1001272162421338,1), (113756519,1694732390582038,1),
  (114307200,449271082396751,1), (115389479,2299963292782963,1), (116001839,2759176516677388,1), (117981360,528714598899101,0),
  (118389600,1617412508848751,0), (118473959,3284372682021238,0), (121513079,3176069362621963,0), (121655520,1608626699391326,0),
  (122556359,2725050727830238,0), (122766840,1173887248320401,0), (123084360,2131815465391226,0), (124104960,2423850822004226,1),
  (124513200,1368687480547001,0), (124808040,757489377556526,1), (125125560,1429569427773101,1), (127869840,2205291781104026,1)
]

set_option maxRecDepth 4096 in
private def checkedArc116_2 : {xs : List Point // Path 3287253918823875 (71736840,1579148177518526,1) xs} :=
  ⟨arc116_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_2_ok : Path 3287253918823875 (71736840,1579148177518526,1) arc116_2 := checkedArc116_2.property

private def arc116_3 : List Point := [
  (130086119,2601774409214788,0), (130290239,2373714594707263,0), (131719079,348523642873213,0), (131741759,2181196748036113,1),
  (132739679,1923782155450963,1), (133760279,1783951666903213,0), (134168519,899059787606788,1), (134780879,1215348928074088,0),
  (135331560,3206530326486101,0), (135943920,1123551022305326,0), (137055240,402963404380151,0), (138250919,625586000270038,0),
  (139413960,86949250124351,0), (139883879,3088829987023588,0), (140904479,805138247068963,1), (143988959,789079052317363,0),
  (144108720,3173985708355076,0), (144516960,1547126033189351,1), (146030159,366493991794738,0), (146240640,2602509363615776,0),
  (146415719,2651271927284788,1), (148048679,1255565661505963,1), (149681639,2289568813988263,0), (151048800,1672478497701626,1),
  (151343640,1632976728419651,0), (152539319,97199994872788,1), (153702360,2746203408435101,0), (155131200,1840151340163751,0),
  (155601119,678177113219413,0), (156151800,560021779078376,0), (156446640,234671842942151,0), (156621719,1681739292088663,1),
  (156764160,1192600060012976,1), (158487840,3105527891002151,1), (159297959,835482975507988,0), (161316479,1009934228083588,0),
  (162570240,2415656232901526,0), (164520720,1296792335550326,1), (165632040,1147901051333651,1), (166827719,2713143824872288,0),
  (167462759,1003155817970113,1), (167673240,1017351347424026,0), (168460679,745741225384963,1), (168868919,146697512942788,0),
  (170735040,2751001917825776,0), (171755640,3043037274438776,1), (172073160,3286345074373976,1), (172951319,2874629477575663,1)
]

set_option maxRecDepth 4096 in
private def checkedArc116_3 : {xs : List Point // Path 3287253918823875 (127869840,2205291781104026,1) xs} :=
  ⟨arc116_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_3_ok : Path 3287253918823875 (127869840,2205291781104026,1) arc116_3 := checkedArc116_3.property

private def arc116_4 : List Point := [
  (173155439,1360252912224013,1), (174584279,335530544379838,1), (174606959,310190564990113,1), (175134960,589349058534851,0),
  (176563800,969613741107626,0), (177033719,1886535273103288,0), (178689359,3038122529622988,1), (178899840,1800030851905901,0),
  (181728479,785957958816838,0), (181751159,1618162479989863,1), (182749079,1360747887404713,1), (184002840,2831435384689526,0),
  (185340960,1937537706966476,1), (186044040,1557493013362901,1), (186831479,2087742684057838,0), (187382160,1806988003056851,0),
  (188260319,634248065932288,0), (188895359,2354438061281113,0), (189423360,1390590132292976,1), (190301519,1212131589399538,0),
  (191934479,1674438408173338,1), (193505760,700718474192351,1), (193914000,2361112717850501,1), (194118120,1619144921981201,0),
  (194526360,1564450164513851,1), (195404519,370055063233663,0), (196016879,114647869992463,1), (199311840,208685645955401,1),
  (199629360,2452930613870351,0), (200099279,984566750072713,1), (200121959,1102150854110113,0), (200332440,2930430420829526,1),
  (201119879,844736261524963,0), (201142559,533548115280988,1), (201353040,78135942045776,0), (204589919,3113455002263413,1),
  (205140600,3143792222332376,0), (205202279,2143427391886588,0), (206773560,1495772358191726,0), (207243479,2149614581645338,1),
  (207794160,215642797106351,0), (208497240,3122852022326651,1), (210538440,991365150437276,1), (210713519,1416927570414163,0),
  (211734119,991248915012163,1), (211876560,2955949141256726,1), (212369159,2568514826933863,0), (213600240,724078552859276,0)
]

set_option maxRecDepth 4096 in
private def checkedArc116_4 : {xs : List Point // Path 3287253918823875 (172951319,2874629477575663,1) xs} :=
  ⟨arc116_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_4_ok : Path 3287253918823875 (172951319,2874629477575663,1) arc116_4 := checkedArc116_4.property

private def arc116_5 : List Point := [
  (215346600,918878785085876,1), (215430959,1148554777300738,0), (215641440,2594466016929401,0), (215958960,2266077483156101,0),
  (216020639,2776500648001888,1), (217472159,1154741967059488,0), (218000160,2278451862673601,0), (218470079,897327374474338,1),
  (219490679,1900889553343588,0), (220449600,3236600068713626,0), (220653720,1922935939135826,0), (221470200,813077840211251,1),
  (221554559,2024660847139738,1), (221765040,1774044654919151,0), (222552479,1767246254554588,0), (222575159,1884830358591988,1),
  (224616359,1462245298069363,1), (225552600,1838295183236126,1), (225614279,1204830705484213,0), (225636959,2608731560365738,0),
  (225756720,810479220512576,1), (227678159,328133415290488,1), (229839120,263531645839076,1), (231267960,1215492662120351,1),
  (231760559,2484369046214863,0), (232146119,1767741229735288,0), (232758479,2226954453629713,1), (233779079,514959047383588,0),
  (234822359,63940412591863,1), (235350360,96848753738351,0), (235412039,3264051200991388,0), (235758600,2186015247677876,1)
]

set_option maxRecDepth 4096 in
private def checkedArc116_5 : {xs : List Point // Path 3287253918823875 (213600240,724078552859276,0) xs} :=
  ⟨arc116_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc116_5_ok : Path 3287253918823875 (213600240,724078552859276,0) arc116_5 := checkedArc116_5.property

private def cycle116 : Orbit := (3287253918823875, 2186015247677876, (arc116_0 ++ (arc116_1 ++ (arc116_2 ++ (arc116_3 ++ (arc116_4 ++ arc116_5))))))

set_option maxRecDepth 4096 in
private lemma cycle116_ok : OrbitValid cycle116 :=
  ⟨by decide, by decide, (joinPath arc116_0_ok (joinPath arc116_1_ok (joinPath arc116_2_ok (joinPath arc116_3_ok (joinPath arc116_4_ok arc116_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc117_0 : List Point := [
  (3061800,852230969055568,0), (32108519,313434717513584,0), (53541119,3010002389446334,0), (54772200,1762810791063193,0),
  (79606800,795118448205568,1), (94915800,2267907579624943,1), (96406319,322429939547459,0), (131317200,2365347886030693,1),
  (156151800,78356311538068,1), (177244200,2825817585383818,1), (202078800,2352862454389318,0), (223171200,317864013558193,0),
  (225001919,1329894807341459,0), (244944000,2090002077177193,1), (248005800,3143156961651193,0), (263314800,822960802119943,0),
  (281685600,2854167606150193,1), (299716200,920401108525693,1), (306180000,2044312060497193,1), (339859800,1755322704996193,0),
  (345643200,1380870807878818,0), (353597519,2172447271181084,0), (355168800,754425777099943,1), (376261200,3172062243036943,1),
  (401095800,2534194708088068,1), (452806200,1465825682643193,1), (468115200,3268439621971318,1), (474579000,599365282992193,0),
  (489888000,3391453646046568,1), (498733200,2256120189905068,1), (535815000,1378237286084068,1), (546490919,1704695725419584,1),
  (584803800,253263406641193,1), (630730800,3517243973218693,0), (667132200,811173412400068,0), (675086519,1887598573441709,0),
  (691966800,1657517513040568,1), (696519119,3099954609785084,0), (725646600,1368528157539568,1), (739384319,1072031775703709,1),
  (740955600,1522018057323943,1), (774295200,2215427518799443,1), (817500600,970168324610818,0), (845056800,1213467663431818,0)
]

set_option maxRecDepth 4096 in
private def checkedArc117_0 : {xs : List Point // Path 3792985290950625 (0,293813296444693,0) xs} :=
  ⟨arc117_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc117_0_ok : Path 3792985290950625 (0,293813296444693,0) arc117_0 := checkedArc117_0.property

private def arc117_1 : List Point := [
  (867979919,760197411862709,0), (903231000,2918133629502193,0), (942694200,770480741294443,0), (967528800,627350418208693,1),
  (973312200,2726584580406943,1), (996575519,2757136703382959,1), (1013455800,3561506176877443,0), (1018008119,3474755527863209,1),
  (1025703000,1012717152644068,1), (1060873319,2931044329371209,0), (1080475200,997503011673193,0), (1111093200,3118519254740068,0),
  (1117557000,2758218571122193,1), (1120618800,2162249416052443,0), (1187638200,1742107502255068,0), (1189468919,3443771985302084,1),
  (1202947200,2720159421811318,1), (1218256200,3533298937413193,1), (1224720000,2348436234023443,0), (1227781800,3071766310588693,0),
  (1258399800,2059446878522443,0), (1289017800,717302638547443,1), (1318064519,3296850025415459,1), (1339497119,2530257214306334,0),
  (1340728200,2617356884281318,1), (1382362319,2646195631631834,1), (1439046000,374484732145318,1), (1442107800,2087289232436818,0),
  (1509127200,1172410106776318,0), (1510957919,1839624055927709,1), (1549270800,2172244107201193,0), (1567641600,1729764851915818,0),
  (1592136000,1909383729989068,1), (1595197800,2962538614463068,0), (1607445000,2722523245590943,0), (1616290200,2576664213175693,0),
  (1639553519,2847088923721709,1), (1641124800,2433533890089943,0), (1660986119,1420846496795084,1)
]

set_option maxRecDepth 4096 in
private def checkedArc117_1 : {xs : List Point // Path 3792985290950625 (845056800,1213467663431818,0) xs} :=
  ⟨arc117_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc117_1_ok : Path 3792985290950625 (845056800,1213467663431818,0) arc117_1 := checkedArc117_1.property

private def arc117_2 : List Point := [
  (1702360800,573807429911818,0), (1775844000,1277576468085943,0), (1832446919,2544249781914584,1), (1837080000,3210835298858443,1),
  (1840141800,800829700290568,0), (1861234200,3548290974136318,0), (1883007000,1197618938895943,1), (1889130600,3633753515752693,0),
  (1907161200,1040337402310693,0), (1947304800,1545434190872443,1), (1961042519,3221889841799834,1), (1982475119,3609683858371334,0),
  (2023849800,2477796093748693,0), (2025340319,262461792654959,1), (2060251200,101550340838818,0), (2066715000,2709672928399693,0),
  (2085085800,3256668096840568,1), (2103456600,3144013649463943,1), (2143260000,1992910791732193,0), (2146321800,1891678848525568,1),
  (2153935919,2589225892083959,1), (2161630800,1385519132492443,1), (2176939800,1703921436231193,1), (2222866800,185442288131818,0),
  (2235114000,1264726150894693,0), (2259268200,2261831441990068,0), (2268793800,975736795393693,0), (2282531519,2277391528242959,0),
  (2299411800,3426577846369318,0), (2303964119,521324293407584,1), (2333091600,3137588490868318,0), (2346829319,3605685981911834,0),
  (2366431200,3006435932571943,0), (2452501800,1003579149308068,1), (2458285200,2937900907551943,1), (2464749000,2577600223934068,0),
  (2473594200,3091390807336318,0), (2475424919,655253154800834,1), (2483119800,2794770584466193,0), (2488903200,1101019455713818,1),
  (2495367000,2224930407685318,1), (2498428800,2288610868433068,1), (2504212200,924684547589443,0)
]

set_option maxRecDepth 4096 in
private def checkedArc117_2 : {xs : List Point // Path 3792985290950625 (1660986119,1420846496795084,1) xs} :=
  ⟨arc117_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc117_2_ok : Path 3792985290950625 (1660986119,1420846496795084,1) arc117_2 := checkedArc117_2.property

private def arc117_3 : List Point := [
  (2525985000,1377523379573443,1), (2532108600,1999621512932068,0), (2556603000,3003802410777193,0), (2559664800,1088534024072443,0),
  (2596066200,3164923177930693,1), (2604020519,1167980810731709,0), (2625453119,566300403576959,1), (2669889600,247694935858318,1),
  (2687920200,2436738537093193,1), (2712754800,3283082637733693,0), (2728063800,3436572537518068,1), (2786238000,193866384957193,0),
  (2796913919,370404457061459,0), (2801547000,3480691959874693,1), (2810392200,201497252326318,0), (2816856000,6108972662818,1),
  (2868906600,2902713248872693,1), (2896462800,1991625760013068,0), (2911771800,1254408390568,0), (2914833600,1549146504727693,0),
  (2925509519,3356818172307959,0), (2939328000,1728765382800943,1), (2946942119,2425312957244459,0), (2989807319,3035988586433084,1),
  (3046491000,2638282277337193,1), (3049552800,393189082723693,0), (3118402919,1239942587002709,1), (3123036000,1096958120897818,0),
  (3131881200,951099088482568,0), (3141406800,3787814540745568,0), (3193117200,1894883495528818,0), (3199581000,3183706851454693,0),
  (3217951800,2741227596169318,0), (3223735200,552739255553818,1), (3246998519,268458607344209,0), (3268431119,2140464259505084,0),
  (3297558600,439021880705818,1), (3311296319,1926577868921834,1), (3312867600,3396022647714568,1), (3330898200,1462256150090068,0)
]

set_option maxRecDepth 4096 in
private def checkedArc117_3 : {xs : List Point // Path 3792985290950625 (2504212200,924684547589443,0) xs} :=
  ⟨arc117_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc117_3_ok : Path 3792985290950625 (2504212200,924684547589443,0) arc117_3 := checkedArc117_3.property

private def arc117_4 : List Point := [
  (3367980000,1738760073949693,1), (3392134200,2900777768999443,0), (3416968800,3252384657776818,1), (3429216000,208858421680318,0),
  (3439891919,1779655909035209,1), (3444525000,1186910341236568,1), (3468679200,1854190824423193,1), (3511884600,608931630234568,0),
  (3514606200,3633959755411318,0), (3536379000,293813296444693,1)
]

set_option maxRecDepth 4096 in
private def checkedArc117_4 : {xs : List Point // Path 3792985290950625 (3330898200,1462256150090068,0) xs} :=
  ⟨arc117_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc117_4_ok : Path 3792985290950625 (3330898200,1462256150090068,0) arc117_4 := checkedArc117_4.property

private def cycle117 : Orbit := (3792985290950625, 293813296444693, (arc117_0 ++ (arc117_1 ++ (arc117_2 ++ (arc117_3 ++ arc117_4)))))

set_option maxRecDepth 4096 in
private lemma cycle117_ok : OrbitValid cycle117 :=
  ⟨by decide, by decide, (joinPath arc117_0_ok (joinPath arc117_1_ok (joinPath arc117_2_ok (joinPath arc117_3_ok arc117_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle118 : Orbit := (5478756531373125, 4750653270468124, [
  (9655319,5313751497256712,0), (22453200,4594117369571749,1), (32108519,2496105281121962,0), (54561719,5157215596360337,0),
  (71101800,1515577985276374,1), (112266000,3967973765986249,1), (121921319,2183033479329212,0), (144374519,4844143794567587,1),
  (178054319,617674470365462,1), (190852200,680719847162374,0), (200507519,3278784785603837,1), (211734119,1869961677536462,1),
  (213305400,524183946265999,0), (222960719,461138569469087,1), (224532000,3185294261504374,0), (234187319,4531071992774837,0),
  (239500800,3080936994240124,0), (246985200,3028758360607999,0), (280665000,54576243576874,0), (303118200,5376796874053624,0),
  (312773519,148066767676337,0), (392931000,4750653270468124,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle118 : {o : Orbit // OrbitValid o} :=
  ⟨cycle118, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle118_ok : OrbitValid cycle118 := checkedCycle118.property

private def cycle119 : Orbit := (5478756531373125, 568112993553124, [
  (3531719,2431758507630962,0), (59664719,866399498667212,1), (93344519,2118686705838212,0), (115797719,4779797021076587,1),
  (127234800,5159832753180124,1), (183157319,1805614904045462,0), (190852200,1976936101620499,0), (205610519,4466725219283837,0),
  (228063719,1649079003149087,0), (239290319,240255895081712,1), (239500800,4377153248698249,0), (246985200,4324974615066124,1),
  (280665000,1350792498034999,1), (295423319,4153653417491087,1), (295633800,1246435230770749,1), (303118200,1194256597138624,1),
  (351766800,3594473744216374,1), (392931000,568112993553124,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle119 : {o : Orbit // OrbitValid o} :=
  ⟨cycle119, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle119_ok : OrbitValid cycle119 := checkedCycle119.property

private def cycle120 : Orbit := (5478756531373125, 620704106502499, [
  (11696519,296559321886337,0), (14968800,516346839238249,0), (22453200,464168205606124,1), (71101800,2864385352683874,0),
  (101509319,5462244051466712,1), (112266000,5316781133393749,0), (123962519,2644597835331962,1), (146415719,5305708150570337,0),
  (157642319,3896885042502962,1), (180095519,1079238826368212,1), (190852200,2029527214569874,0), (224532000,4534101628911874,1),
  (239500800,4429744361647624,0), (246985200,4377565728015499,1), (269908319,766167024575462,0), (292361519,3427277339813837,1),
  (314814719,609631123679087,0), (326041319,4679564546984837,0), (336798000,3751422124429999,0), (359251200,3594886223533624,0),
  (370947719,4523028646088462,1), (392931000,620704106502499,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle120 : {o : Orbit // OrbitValid o} :=
  ⟨cycle120, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle120_ok : OrbitValid cycle120 := checkedCycle120.property

private def cycle121 : Orbit := (5478756531373125, 4691256248784124, [
  (33679800,1717074131752999,0), (46396919,1929358699220462,0), (67359600,4221648546094999,0), (68850119,4590469014458837,1),
  (89812800,4065112645198624,0), (102529919,363999690256712,1), (136209719,1616286897427712,1), (145945800,934394627271124,0),
  (181116119,1459750996531337,0), (214795919,2712038203702337,1), (235758600,308251023685624,1), (293382119,3807789509976962,0),
  (314344800,2499753636234874,0), (348024600,5004328050576874,1), (383194919,3494717708184212,0), (392931000,4691256248784124,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle121 : {o : Orbit // OrbitValid o} :=
  ⟨cycle121, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle121_ok : OrbitValid cycle121 := checkedCycle121.property

private def cycle122 : Orbit := (5478756531373125, 4705074305911999, [
  (29937600,4496359771383499,0), (41164200,1678713555248749,1), (56133000,1574356287984499,1), (63617400,1522177654352374,0),
  (69190319,2457744704617712,0), (80416919,1048921596550337,1), (91643519,5118855019856087,1), (136549919,4962319118959712,0),
  (168399000,791676783502624,1), (175883400,739498149870499,1), (198336600,582962248974124,1), (203909519,1988137001928587,0),
  (224532000,3139715296948249,0), (226362719,4649247317166962,0), (237589319,3240424209099587,0), (248815919,1831601101032212,0),
  (280665000,8997279020749,1), (288149400,5435575176761749,1), (304948919,266242092068462,1), (310602600,5279039275865374,0),
  (316175519,4336175515374212,1), (321829200,2461393059730624,0), (338628719,1518529299239462,1), (344282400,2304857158834249,1),
  (349855319,109706191172087,1), (361081919,4179639614477837,0), (372308519,2770816506410462,1), (392931000,4705074305911999,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle122 : {o : Orbit // OrbitValid o} :=
  ⟨cycle122, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle122_ok : OrbitValid cycle122 := checkedCycle122.property

private def cycle123 : Orbit := (5478756531373125, 5048463337522624, [
  (7484400,4996284703890499,1), (18160319,1399735255871462,1), (29386919,5469668679177212,1), (40613519,4060845571109837,1),
  (63066719,1243199354975087,0), (63617400,1865566685962999,0), (74293319,5313132778280837,1), (85519919,3904309670213462,1),
  (112266000,4265783833040749,1), (152879519,930127553182337,0), (153430200,1239423082377499,0), (168399000,1135065815113249,0),
  (175332719,3591237868420712,0), (175883400,1082887181481124,1), (197785919,773591652285962,1), (224532000,3483104328558874,0),
  (254469600,3274389794030374,1), (265145519,3278166066627962,1), (265696200,456743577895624,0), (280665000,352386310631374,1),
  (288149400,300207676999249,1), (310051919,3121630165731587,0), (310602600,143671776102874,1), (321278519,1712807057664212,0),
  (343731719,4373917372902587,0), (344282400,2648246190444874,0), (366184919,1556271156767837,0), (377411519,147448048700462,0),
  (377962200,5152820604786874,0), (392931000,5048463337522624,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle123 : {o : Orbit // OrbitValid o} :=
  ⟨cycle123, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle123_ok : OrbitValid cycle123 := checkedCycle123.property

private def cycle124 : Orbit := (5478756531373125, 2799832339534249, [
  (47417519,2425571317872212,1), (56133000,5147870852979874,1), (81097319,3677858525043212,1), (104781600,2069331468684499,1),
  (112266000,2017152835052374,1), (160914600,4417369982130124,1), (170910119,3364786723250462,1), (202078800,1391009231466874,0),
  (215816519,3208250822354087,0), (217047600,1286651964202624,1), (227043119,1799427714286712,1), (283176119,234068705322962,1),
  (305629319,2895179020561337,1), (316855919,1486355912493962,0), (328082519,77532804426587,1), (329313600,503972459720749,1),
  (359251200,295257925192249,1), (370477800,2956368240430624,1), (384215519,3990930326835962,0), (392931000,2799832339534249,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle124 : {o : Orbit // OrbitValid o} :=
  ⟨cycle124, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle124_ok : OrbitValid cycle124 := checkedCycle124.property

private def cycle125 : Orbit := (5478756531373125, 1570437734470624, [
  (6593519,469800635131337,1), (22453200,1413901833574249,1), (29046719,3130910950369712,0), (40273319,1722087842302337,0),
  (62726519,4383198157540712,0), (112266000,787758229988749,1), (127234800,683400962724499,0), (141312719,192932442212,1),
  (157172400,474686428195999,1), (239500800,5379477989615749,0), (242352119,3757054553955212,0), (287258519,3600518653058837,0),
  (336798000,4701155752398124,0), (359251200,4544619851501749,0), (377071319,3287446851266087,1), (392931000,1570437734470624,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle125 : {o : Orbit // OrbitValid o} :=
  ⟨cycle125, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle125_ok : OrbitValid cycle125 := checkedCycle125.property

private def cycle126 : Orbit := (5478756531373125, 1882272098311624, [
  (26195400,4439025146285749,1), (49458719,2349468883839587,1), (67359600,1412664395622499,0), (82328400,1308307128358249,0),
  (89812800,1256128494726124,1), (94365119,2192932982943212,0), (123492600,3760702909068124,0), (128044919,3445220190114212,0),
  (138461400,3656345641803874,1), (172951319,3288684289217837,0), (217857719,3132148388321462,0), (224532000,316913089347874,0),
  (229084319,1723325280254087,0), (285217319,157966271290337,1), (314344800,5169526017135499,1), (318897119,1410253478461337,0),
  (348024600,2195343900104374,1), (352576919,2662540685632337,0), (375030119,5323651000870712,1), (392931000,1882272098311624,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle126 : {o : Orbit // OrbitValid o} :=
  ⟨cycle126, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle126_ok : OrbitValid cycle126 := checkedCycle126.property

private def cycle127 : Orbit := (5478756531373125, 2278870961847499, [
  (7614119,3695182656367712,1), (22453200,2122335060951124,0), (52520519,3538646755471337,1), (56133000,4626909475293124,1),
  (63747119,2129823647403962,1), (74973719,721000539336587,1), (78586200,4470373574396749,1), (86200319,4790933962642337,0),
  (101039400,4313837673500374,0), (108653519,1973287746507587,1), (112266000,1496191457365624,1), (127234800,1391834190101374,0),
  (142333319,3225574953678587,1), (157172400,1183119655572874,0), (164786519,407928737543837,0), (187239719,3069039052782212,0),
  (190852200,3687694069914874,0), (224532000,713511952883749,0), (232146119,2912503151885837,0), (239500800,609154685619499,1),
  (299505719,5417077566227837,0), (325571400,2748478664536624,1), (333185519,1190608242025712,1), (351766800,5305231712510749,0),
  (366865319,2442895449196712,1), (392931000,2278870961847499,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle127 : {o : Orbit // OrbitValid o} :=
  ⟨cycle127, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle127_ok : OrbitValid cycle127 := checkedCycle127.property

private def cycle128 : Orbit := (5478756531373125, 3681506880156124, [
  (75994319,3578863488903212,1), (98447519,761217272768462,1), (104781600,2951006009306374,1), (109674119,4831150696074212,1),
  (132127319,2013504479939462,1), (165807119,3265791687110462,0), (168399000,5246865889119874,1), (202078800,2272683772088749,0),
  (224532000,2116147871192374,1), (258211800,4620722285534374,0), (266846519,1543896777250337,1), (329313600,1385647000342624,1),
  (334206119,4048471191592337,1), (392931000,3681506880156124,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle128 : {o : Orbit // OrbitValid o} :=
  ⟨cycle128, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle128_ok : OrbitValid cycle128 := checkedCycle128.property


private def arc129_0 : List Point := [
  (265799,2146155613311784,0), (3055439,5033139602676259,0), (4286520,149954460425918,1), (7614119,7167802565308459,1),
  (12859560,8294028596073368,0), (15302639,6685119268262509,1), (15574799,8284466572967659,0), (18636599,765174859158784,0),
  (26597279,6598333619913109,0), (32108519,4897722642823084,1), (33673439,7447999765516384,1), (38578680,6999915986133218,0),
  (40069199,869119647105784,1), (43130999,7499312192582284,1), (55378199,3148480354229284,0), (59664719,2826251511593584,0),
  (61501799,3974470187022409,0), (64297800,131764122535193,1), (64563599,9747118231936159,0), (67353239,7917607468205509,0),
  (68584320,5490117941203043,1), (71911919,5335775677742584,1), (75586079,9347302029725734,1), (76538639,4654483589440759,1),
  (77157360,9775241824318118,0), (79872599,9025073187090034,1), (102876480,3335862211001468,0), (107428799,1808335052484034,1),
  (108653519,8576625673375834,0), (119403839,6577462166460259,0), (120900719,5940882836148334,0), (128595600,5043155353030943,1),
  (132882120,5685014418603668,1), (133760279,5831740808803984,1), (134712839,8856822873583759,0), (139271519,6274991083120834,0),
  (139883879,8372819642722609,1), (141455160,9541366051437368,1), (143898239,5593698994819009,0), (149069279,1250745511425484,1),
  (159479399,2612051002145659,1), (162269039,5070262741228759,0), (167174280,9104797942059968,1), (168664799,4494194126757409,1),
  (176013119,9515841078754084,0), (177578039,6063306697508134,0), (188260319,6880098241526584,0), (189825239,4285108360843384,0)
]

set_option maxRecDepth 4096 in
private def checkedArc129_0 : {xs : List Point // Path 9861761756471625 (0,1651956646260068,0) xs} :=
  ⟨arc129_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc129_0_ok : Path 9861761756471625 (0,1651956646260068,0) arc129_0 := checkedArc129_0.property

private def arc129_1 : List Point := [
  (192893400,7381913081838443,0), (196220999,5852900997778909,0), (197179920,2020960643471918,1), (200507519,7245761156268709,1),
  (202072439,9796038278962009,1), (205752960,8021173527712493,0), (214591799,1041742241374909,0), (231472080,7155833168053718,0),
  (236024399,5433409532135659,0), (252558119,9335793856774459,1), (254123039,8455892977216759,0), (254395199,4052428777982659,1),
  (257191200,2860314806143943,1), (257456999,5966126570364034,1), (260518799,4020874110213034,0), (261477720,7789896374530418,0),
  (263308439,6479085849296134,0), (268479479,7710171619560484,0), (270050760,3070803001736618,1), (272765999,5672853775799284,1),
  (277664879,2303186489388859,1), (284741039,580219133303884,0), (291136799,6435734273053159,1), (294198599,4490481812902159,1),
  (295769880,4349323893484718,1), (297260399,7261724105846284,1), (304608719,706520300245834,0), (312297239,7941737508264634,1),
  (312569399,1394412057623659,0), (320530079,9371432069784859,0), (321489000,3055211283544568,0), (321754799,4991644183360909,0),
  (325775520,5840931600524168,1), (326653679,2479521397513234,1), (332164919,6781721924362459,0), (333729839,9760771297337134,0),
  (334348560,5409560730544118,0), (335226719,9124191967025209,1), (336791639,1812707333246884,0), (343187399,5095588971307909,1),
  (349038839,1749597997707634,1), (350535719,1113018667395709,1), (352372799,3118781843387284,0), (355434599,5461251886050034,1),
  (360067680,5830537121729468,1), (365844719,7251329627051584,0), (368906519,9593799669714334,1), (382718639,2219205700396759,0)
]

set_option maxRecDepth 4096 in
private def checkedArc129_1 : {xs : List Point // Path 9861761756471625 (189825239,4285108360843384,0) xs} :=
  ⟨arc129_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc129_1_ok : Path 9861761756471625 (189825239,4285108360843384,0) arc129_1 := checkedArc129_1.property

private def arc129_2 : List Point := [
  (385786800,9252919264884443,1), (389114399,5930859588739159,0), (394965839,8158907868796759,0), (424365480,5596661348848718,0),
  (430142519,7991936241173959,1), (438103199,8251055748270409,1), (440892839,1276277981163259,0), (442389719,639698650851334,0),
  (444226799,6504412079375284,0), (450084600,5160093239471318,1), (453140039,2928257646749509,1), (454371120,4515635554199918,0),
  (460760519,7405390652044459,0), (462325439,9098123274175009,1), (462944160,1082858932250243,1), (473007719,3054558813691459,0),
  (483758039,3628028808464134,0), (488663280,4076468825123843,1), (489881639,1881385139569009,0), (496277399,7308128029036909,1),
  (497502119,8931151646552209,0), (499067039,9766339768120009,1), (502400999,5990256610423159,0), (509749319,1578914056229584,0),
  (514382400,3211128465465068,1), (517709999,5268211565577034,1), (518668920,4281759781319168,0), (521996519,3230893721815834,1),
  (528120119,8344606057422709,0), (549552719,730650340304959,0), (552961080,8987860055619593,0), (557241239,2820600544947259,0),
  (557513399,8278898102184784,1), (561799919,8814213760111834,1), (563364839,645184625770759,0), (564861719,8605295458834,1),
  (566698799,1156823970887659,1), (569488439,3186263459689384,1), (575612039,3154708791919759,0), (578680200,404619190896068,0),
  (582966720,2761567257594293,0), (584797439,5036851916531509,0), (589356119,4170109127194084,1), (590921039,3290208247636384,0),
  (591539760,3187740888176993,0), (593982839,58639036641259,0), (594254999,800441840783659,1), (597316799,8716951137104284,1)
]

set_option maxRecDepth 4096 in
private def checkedArc129_2 : {xs : List Point // Path 9861761756471625 (382718639,2219205700396759,0) xs} :=
  ⟨arc129_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc129_2_ok : Path 9861761756471625 (382718639,2219205700396759,0) arc129_2 := checkedArc129_2.property

private def arc129_3 : List Point := [
  (599153879,4719902809156609,0), (600378599,1626431673576784,1), (605277479,2544486889980109,1), (606230039,5569568954759884,0),
  (607726919,4932989624447959,1), (609563999,507169046218909,0), (610788719,2987737164296959,1), (617258880,1464856027955468,1),
  (621811199,6875643464900284,0), (640181999,1206940207933534,0), (642978000,1885832419140818,1), (646305599,9322058295510034,1),
  (647264520,7672958488090043,0), (649095239,2776052778684259,1), (650592119,2139473448372334,1), (652157039,5976067321909759,0),
  (653653919,5339487991597834,1), (658280639,4229423653014634,1), (661614599,1739657246161909,1), (663451679,7175598424404484,1),
  (666513479,5659118214534859,1), (669575279,2427549003539734,1), (670527839,4595086567756759,1), (679985399,9791665998199159,0),
  (681556680,6805019508732593,1), (682775039,3245660481373384,0), (686108999,7616250079022659,1), (691960439,4699031355703759,0),
  (695294399,2209264948851034,0), (704479799,8807902826557909,0), (706316879,3953309998047484,0), (707275800,1651956646260068,0)
]

set_option maxRecDepth 4096 in
private def checkedArc129_3 : {xs : List Point // Path 9861761756471625 (597316799,8716951137104284,1) xs} :=
  ⟨arc129_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc129_3_ok : Path 9861761756471625 (597316799,8716951137104284,1) arc129_3 := checkedArc129_3.property

private def cycle129 : Orbit := (9861761756471625, 1651956646260068, (arc129_0 ++ (arc129_1 ++ (arc129_2 ++ arc129_3))))

set_option maxRecDepth 4096 in
private lemma cycle129_ok : OrbitValid cycle129 :=
  ⟨by decide, by decide, (joinPath arc129_0_ok (joinPath arc129_1_ok (joinPath arc129_2_ok arc129_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc130_0 : List Point := [
  (6123600,11508039613482602,1), (8164800,15969622148517227,0), (9655319,3468209715751876,1), (11226600,3724554896975102,1),
  (12814200,6400651960740227,1), (13267800,13188480351959102,0), (18370800,8978097721129727,0), (31087919,12420454577687251,1),
  (32108519,494027598720751,0), (33679800,14212460257032227,0), (36741600,9113597176846352,1), (41293919,8924692363993501,0),
  (42201119,14045073115229251,1), (48535200,11229753567444602,1), (48988800,2295932781679727,1), (56602919,11541873631944751,1),
  (59194800,3165232942784102,0), (72819119,12133231479775501,0), (81648000,13653138302841227,0), (83138519,12314653632812626,0),
  (88128119,6174967742099251,1), (101509319,5593509397882501,0), (102060000,13962497790778727,1), (103437119,13794491929999876,1),
  (104668200,12795112576408352,0), (110224800,14657937919662227,1), (113643119,10298729716306126,0), (114874200,7232828983292102,0),
  (120430800,2664070572325352,0), (123849119,371383748391751,0), (125533800,16319198369886602,1), (133147919,11764612463259751,0),
  (144374519,2059386607684501,1), (145945800,906908680840352,1), (148456919,4377107891312251,1), (149477519,5313848420787001,0),
  (150595200,1342624332962102,1), (154467119,15610432124193001,0), (158193000,15527856799742477,1), (160801200,14360471585372102,1),
  (163296000,2742029163285602,1), (178605000,2974048779238727,0), (179982119,1154063252873626,0), (185085119,13698590488739251,1),
  (186316200,5457105522530852,1), (190301519,15627893748623251,0), (191419200,11966029148735852,0), (196522200,9899507769313352,0)
]

set_option maxRecDepth 4096 in
private def checkedArc130_0 : {xs : List Point // Path 16436269594119375 (0,6698737014006227,0) xs} :=
  ⟨arc130_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_0_ok : Path 16436269594119375 (0,6698737014006227,0) arc130_0 := checkedArc130_0.property

private def arc130_1 : List Point := [
  (196975800,10255752406311602,0), (202078800,2472267689804102,1), (204589919,5159787395794126,1), (208672319,11050610765100001,1),
  (210713519,5063267235557626,1), (219898919,1345384909524751,0), (223981319,2948485776016876,1), (231012119,111521778524251,0),
  (235207919,9679529514561001,1), (236115119,1936742757355501,0), (237346200,12662087996595227,0), (241218119,14481269993221126,1),
  (256527119,8523006255544876,1), (256640519,3624745616648251,0), (258211800,4037626698767852,1), (261743519,6879207429750751,1),
  (263314800,6258827822159102,1), (270928919,302843435175376,0), (280114319,3731165280498751,0), (281134919,14672591649872251,0),
  (282042119,12646768229751751,1), (286788600,2898565064181977,1), (293479200,14227447005558977,0), (301077000,13405650712491227,1),
  (306649919,930843195688501,1), (309241800,13386470424239102,0), (329200200,2620279018143977,1), (339859800,10992027987602852,0),
  (341901000,1875822597060602,0), (348494519,5750045298778876,1), (362782919,1713522700170376,1), (365374800,14951829433202852,0),
  (372519000,196000577559977,0), (372988919,7507825909239751,0), (382174319,9506906920291876,1), (393951600,2378841124446977,1),
  (394308119,14212127238715501,0), (394421519,8599246182683251,1), (408240000,5739722601399977,1), (410848200,11718541558385852,0),
  (413812919,15678009985669126,1), (414833519,2322342172431376,0), (426157200,13379802008610227,1), (431713800,10954904849050352,0),
  (448513319,6079203793944376,1), (449533919,584360569198501,0), (465393600,2032358497956977,1), (470966519,3105021676913251,0)
]

set_option maxRecDepth 4096 in
private def checkedArc130_1 : {xs : List Point // Path 16436269594119375 (196522200,9899507769313352,0) xs} :=
  ⟨arc130_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_1_ok : Path 16436269594119375 (196522200,9899507769313352,0) arc130_1 := checkedArc130_1.property

private def arc130_2 : List Point := [
  (472537800,14432105493467852,1), (475956119,13401605380319251,0), (477187200,1290033220012727,1), (479682000,6107860392045602,0),
  (480151919,2245621019422876,0), (481059119,11653724273472376,1), (498052800,14818804853389727,1), (503155800,9179181388289102,0),
  (506574119,15777486247679251,0), (523567800,6630059207684102,0), (530161319,3124820684141251,1), (530712000,9739740780431852,1),
  (531181919,4061561213616001,0), (532202519,2139820074548251,0), (535815000,7673219401009352,0), (538876800,11864421743586602,1),
  (541938600,6765558663400727,0), (542295119,1398457248344251,1), (543526200,12300137395708352,0), (554185800,16384163862353477,0),
  (555676319,12965545995433126,1), (559288800,10744540397252852,1), (578129519,9991363878402001,0), (579247200,16414618585277102,1),
  (584803800,1126553917275977,0), (588222119,14966964389283001,0), (589906800,4776995874938477,1), (591948000,9238578409973102,0),
  (605215800,5009015490891602,1), (608277600,3483254496383852,0), (609865200,10447074062962727,0), (612360000,15264901234995602,1),
  (614968200,2663589346455227,1), (620071200,4884790469846477,1), (623943119,5590278309897376,0), (625174200,10679093678915852,0),
  (627669000,15496920850948727,0), (629159519,9663442821188251,1), (639252119,4634357492170501,1), (643447919,5626920222579751,1),
  (648550919,4593659532868501,1), (654204600,9896276681328227,0), (655792200,15430855413635852,0), (659664119,6218278070410501,0),
  (662839319,13420304442701251,0), (664767119,5185017380699251,0), (666451800,3078612286161602,0), (674065919,3715078587126001,1)
]

set_option maxRecDepth 4096 in
private def checkedArc130_2 : {xs : List Point // Path 16436269594119375 (470966519,3105021676913251,0) xs} :=
  ⟨arc130_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_2_ok : Path 16436269594119375 (470966519,3105021676913251,0) arc130_2 := checkedArc130_2.property

private def arc130_3 : List Point := [
  (680189519,14337864683923876,1), (681760800,1881391067843477,0), (686410200,8748690474185852,1), (688905000,13566517646218727,1),
  (694477919,3155137913959126,1), (702172800,7907713892865977,1), (704683919,5376339037350376,0), (705704519,9886181652503251,0),
  (714420000,5377772000513102,1), (715797119,7000957574892376,0), (720543600,6613972514311352,0), (720900119,5967696885181126,1),
  (727234200,5794307364382727,1), (731106119,2471934671487376,0), (735852600,15421437135891977,0), (736322519,15120544188405751,0),
  (744487319,461235492999376,0), (745038000,15131876655182477,1), (745507919,14975763948051001,0), (746415119,5089115939438626,0),
  (746528519,12339402391847626,1), (751631519,7018419199322626,0), (753202800,5822630944167227,1), (756621119,878733308609251,0),
  (766827119,4529175266271751,0), (771930119,7783637079374251,0), (776125919,7346958975512251,1), (792342119,7938316823343001,1),
  (794026800,5012109085770977,1), (802548119,5871795443920501,1), (806743919,4720496922922876,1), (809335800,7387989953130977,0),
  (811846919,7974958736025376,0), (815929319,13151161688195626,0), (821583000,12718872649269977,0), (823073519,14706002474569501,0),
  (831789000,1439625719068727,0), (833279519,4064036089519501,1), (834397200,272240504698352,0), (841444319,11557960325317501,0),
  (841995000,13742852554343102,1), (845056800,8643989474157227,1), (852201000,5322087292684352,0), (852670919,1852734469742251,0),
  (854809200,13444767501077102,1), (863427600,2347905175653227,0), (865015200,14314067662181477,0), (868530600,15288412556078852,1)
]

set_option maxRecDepth 4096 in
private def checkedArc130_3 : {xs : List Point // Path 16436269594119375 (674065919,3715078587126001,1) xs} :=
  ⟨arc130_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_3_ok : Path 16436269594119375 (674065919,3715078587126001,1) arc130_3 := checkedArc130_3.property

private def arc130_4 : List Point := [
  (873082919,7724377550796001,1), (878185919,14551941449576626,0), (880777800,7041507326640977,0), (883288919,4228615337102251,1),
  (884309519,14455421289340126,0), (890983800,9340048322016602,0), (894515519,10959659075646376,0), (900736200,12711585514665227,1),
  (901189800,10209348483120977,0), (904608119,9503675832306751,0), (908803919,2635413974224126,0), (913906919,887532867377251,0),
  (919009919,6285855931886626,0), (921148200,15879426671145227,0), (928746000,2194462869636227,1), (933849000,15849590667197477,1),
  (934869600,1286802132027602,0), (935226119,6877213779717376,1), (938952000,11639208036368102,0), (946663200,3402958522625852,1),
  (952219800,5265783865879727,0), (954730919,7628476109535376,1), (960741119,10286355336788626,1), (960854519,1814992612213876,1),
  (961972200,3634978138578977,1), (970039919,1670212371859126,1), (970947119,8219833957366126,1), (979776000,5826343258022477,1),
  (987487200,12597122504128352,1), (987940800,7951024221177227,1), (990451919,16117300458540376,0), (996575519,16020780298303876,0),
  (1001678519,6412074602965126,0), (1003249800,12470766339944102,0), (1013002200,15842303532592727,1), (1015497000,4223861110506227,1),
  (1018558800,11273545121625977,0), (1021069919,4200772983187876,0), (1027193519,16252799914257001,1), (1028311200,12501221062867727,0),
  (1036378919,11105676753952876,0), (1036929600,3548219988850727,0), (1038970800,863598352529102,0), (1041012000,5325180887563727,0),
  (1043620200,14162481513092102,0), (1052595119,11697034601783626,0), (1056790919,11260356497921626,0), (1062914519,13307697589092001,1)
]

set_option maxRecDepth 4096 in
private def checkedArc130_4 : {xs : List Point // Path 16436269594119375 (868530600,15288412556078852,1) xs} :=
  ⟨arc130_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_4_ok : Path 16436269594119375 (868530600,15288412556078852,1) arc130_4 := checkedArc130_4.property

private def arc130_5 : List Point := [
  (1066527000,3568018996078727,1), (1068017519,1555130642346376,0), (1069135200,971392947437102,1), (1072099919,10304435680194751,0),
  (1081285319,5157312519890626,0), (1084444200,14066580071831477,0), (1084897800,5847379703202227,0), (1094650200,2072712724494602,1),
  (1108841519,1149869713148251,0), (1112923919,12043036002403501,1), (1113944519,7977433611928876,0), (1120165200,315550833009602,0),
  (1120618800,9961860892770977,1), (1122660000,5133378005042477,0), (1123129919,9976514622981001,0), (1124037119,7950691202860501,1),
  (1125268200,2536751956400852,0), (1128232919,11087115184676626,0), (1135474200,4835292951776477,0), (1139346119,10567872470811751,1),
  (1143072000,4013496658708727,1), (1143541919,9416573949814126,1), (1144449119,11678473032507376,0), (1146133800,343874412794102,0),
  (1148175000,10522420284913727,1), (1162933319,7919892747172501,1), (1163953919,8142012859511626,0), (1164974519,1932549217630126,1),
  (1166545800,4226335986409727,0), (1169056919,12825715506885376,1), (1174159919,14650936485716626,1), (1178793000,6698737014006227,1)
]

set_option maxRecDepth 4096 in
private def checkedArc130_5 : {xs : List Point // Path 16436269594119375 (1062914519,13307697589092001,1) xs} :=
  ⟨arc130_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc130_5_ok : Path 16436269594119375 (1062914519,13307697589092001,1) arc130_5 := checkedArc130_5.property

private def cycle130 : Orbit := (16436269594119375, 6698737014006227, (arc130_0 ++ (arc130_1 ++ (arc130_2 ++ (arc130_3 ++ (arc130_4 ++ arc130_5))))))

set_option maxRecDepth 4096 in
private lemma cycle130_ok : OrbitValid cycle130 :=
  ⟨by decide, by decide, (joinPath arc130_0_ok (joinPath arc130_1_ok (joinPath arc130_2_ok (joinPath arc130_3_ok (joinPath arc130_4_ok arc130_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc131_0 : List Point := [
  (29386919,18241819029221288,0), (32108519,38528789289528038,0), (84159119,1496602426481663,1), (93344519,29767728591138038,0),
  (108653519,10426573405285538,1), (123962519,27531059493349913,0), (136209719,5197779340165913,1), (136549919,766101555631913,0),
  (139271519,40347823078600538,1), (145395119,37756628007636038,0), (151858919,15726726392289413,0), (176013119,37663820161254788,0),
  (185198519,42352472560435538,1), (191322119,5459497466961038,1), (197785919,37026127136786288,0), (200507519,8004288614734913,0),
  (243372719,15592258134865913,1), (243712919,4728996596111288,0), (283176119,30907408944699788,0), (368906519,26788596722299913,1),
  (390339119,15575552722517288,1), (399524519,11688760116070538,0), (414833519,48087997466796788,1), (442389719,14989007133387788,1),
  (445451519,47995189620415538,1), (460760519,15790866926121788,1), (466884119,38926006872039788,1), (604665119,23501342803476038,0),
  (656715719,35777964722787788,0), (665901119,14740282105086038,1), (779187719,3248814566159663,0), (810145919,26594525203533788,0),
  (843485519,44644826366052413,0)
]

set_option maxRecDepth 4096 in
private def checkedArc131_0 : {xs : List Point // Path 49308808782358125 (0,1,0) xs} :=
  ⟨arc131_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc131_0_ok : Path 49308808782358125 (0,1,0) arc131_0 := checkedArc131_0.property

private def arc131_1 : List Point := [
  (864918119,31287921114862913,1), (950648519,5730496378394288,1), (1009162919,6696522939393788,1), (1011884519,14120325691259288,0),
  (1039780919,32330050109895038,0), (1042502519,3308211587843663,1), (1085367719,10896181107974663,0), (1085707919,32919569220038,0),
  (1094553119,15584833507155413,1), (1103738519,43855959671811788,0), (1171098119,21784397645422913,0), (1186407119,2443242459570413,0),
  (1201716119,19547728547634788,1), (1223488919,21053896774573163,1), (1354806119,21227550567135413,1), (1361269919,33499428974298788,1),
  (1416042119,29617379880000413,0), (1437814919,1109490587242538,1), (1471154519,29879098006795538,0), (1486463519,42695861592046163,1),
  (1492587119,40104666521081663,0), (1514359919,13740638479730663,0), (1529328719,41708386106549663,0), (1544977919,39374165650231913,1),
  (1606213919,19893798694807538,0), (1630368119,33255447458145413,1), (1639553519,48663406114360538,1), (1652140919,21898448176642538,1),
  (1676295119,28828513185759788,1), (1682758919,32524946587295663,1)
]

set_option maxRecDepth 4096 in
private def checkedArc131_1 : {xs : List Point // Path 49308808782358125 (843485519,44644826366052413,0) xs} :=
  ⟨arc131_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc131_1_ok : Path 49308808782358125 (843485519,44644826366052413,0) arc131_1 := checkedArc131_1.property

private def arc131_2 : List Point := [
  (1728685919,28098012314910038,1), (1743994919,8756857129057538,1), (1746716519,14036798629516163,0), (1807952519,18138905439567413,0),
  (1851157919,2000445912502538,0), (1899806519,43586816917306163,0), (1905930119,36707899343527913,1), (1927362719,6200104081083413,0),
  (1927702919,44645651324686913,0), (1951857119,25849381316921663,0), (1958320919,35977398472678163,1), (2003907719,38126003236233413,0),
  (2065143719,25077220035029663,1), (2104947119,29673064587829163,1), (2135565119,40299562998482288,0), (2157337919,28942563716979413,1),
  (2166183119,16624281386625413,1), (2172646919,43903188553636913,0), (2187955919,39569062127632538,0), (2227419119,46452723213559163,1),
  (2242728119,24967706776299788,0), (2264160719,43768720296213413,1), (2295118919,24237205905450038,1), (2297840519,8078534891839913,1),
  (2319273119,48318160925822288,1), (2325736919,47726871824544413,0), (2359076519,16468364204704913,1), (2371663919,47587660054972538,1),
  (2374385519,40004434046989913,0), (2402281919,4617627180453788,0), (2426436119,43705610960674163,1), (2441745119,17932872020601038,0),
  (2494135919,17202371149751288,1), (2502981119,4884088819397288,1)
]

set_option maxRecDepth 4096 in
private def checkedArc131_2 : {xs : List Point // Path 49308808782358125 (1682758919,32524946587295663,1) xs} :=
  ⟨arc131_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc131_2_ok : Path 49308808782358125 (1682758919,32524946587295663,1) arc131_2 := checkedArc131_2.property

private def arc131_3 : List Point := [
  (2564217119,34712530646331038,0), (2570340719,32121335575366538,1), (2594835119,13181110285881038,1), (2680565519,4774575560667413,1),
  (2723770919,22937896056112538,1), (2793852119,21153304290030413,0), (2855088119,12392243591640413,0), (2870397119,42359897188146038,1),
  (2885706119,10155574493852288,0), (2892169919,41722204163677538,0), (2940818519,33999766386123038,0), (2962251119,39937612397595413,0),
  (3023487119,31176551699205413,0), (3029950919,34872985100741288,1), (3091186919,11104895642503163,0), (3100032119,20225225826217913,0),
  (3109217519,3475265711329913,0), (3115341119,43761295668502913,1), (3130650119,9413111722802288,1), (3176577119,30712512467299163,1),
  (3222504119,47724190708982288,0), (3228627719,21550521872542163,0), (3244276919,49230358935920663,0), (3259585919,29889203750068163,1),
  (3262307519,35169145250526788,0), (3283740119,13236794993709788,0), (3290203919,10501644641025038,1), (3336130919,12506294122860038,0),
  (3338852519,2779206863470538,0), (3351099719,40474041749679038,0), (3351439919,27466918959517538,1)
]

set_option maxRecDepth 4096 in
private def checkedArc131_3 : {xs : List Point // Path 49308808782358125 (2502981119,4884088819397288,1) xs} :=
  ⟨arc131_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc131_3_ok : Path 49308808782358125 (2502981119,4884088819397288,1) arc131_3 := checkedArc131_3.property

private def arc131_4 : List Point := [
  (3354161519,30602999208569288,1), (3412675919,18705858261127538,1), (3415397519,15410354755958663,1), (3436830119,8485033258989788,1),
  (3467448119,46981727937932288,0), (3473911919,7800936311330663,1), (3513375119,18972319900071038,1), (3534807719,24910165911543413,1),
  (3536379000,1,0)
]

set_option maxRecDepth 4096 in
private def checkedArc131_4 : {xs : List Point // Path 49308808782358125 (3351439919,27466918959517538,1) xs} :=
  ⟨arc131_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc131_4_ok : Path 49308808782358125 (3351439919,27466918959517538,1) arc131_4 := checkedArc131_4.property

private def cycle131 : Orbit := (49308808782358125, 1, (arc131_0 ++ (arc131_1 ++ (arc131_2 ++ (arc131_3 ++ arc131_4)))))

set_option maxRecDepth 4096 in
private lemma cycle131_ok : OrbitValid cycle131 :=
  ⟨by decide, by decide, (joinPath arc131_0_ok (joinPath arc131_1_ok (joinPath arc131_2_ok (joinPath arc131_3_ok arc131_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20, cycle21, cycle22, cycle23, cycle24, cycle25, cycle26, cycle27, cycle28, cycle29, cycle30, cycle31, cycle32, cycle33, cycle34, cycle35, cycle36, cycle37, cycle38, cycle39, cycle40, cycle41, cycle42, cycle43, cycle44, cycle45, cycle46, cycle47, cycle48, cycle49, cycle50, cycle51, cycle52, cycle53, cycle54, cycle55, cycle56, cycle57, cycle58, cycle59, cycle60, cycle61, cycle62, cycle63, cycle64, cycle65, cycle66, cycle67, cycle68, cycle69, cycle70, cycle71, cycle72, cycle73, cycle74, cycle75, cycle76, cycle77, cycle78, cycle79, cycle80, cycle81, cycle82, cycle83, cycle84, cycle85, cycle86, cycle87, cycle88, cycle89, cycle90, cycle91, cycle92, cycle93, cycle94, cycle95, cycle96, cycle97, cycle98, cycle99, cycle100, cycle101, cycle102, cycle103, cycle104, cycle105, cycle106, cycle107, cycle108, cycle109, cycle110, cycle111, cycle112, cycle113, cycle114, cycle115, cycle116, cycle117, cycle118, cycle119, cycle120, cycle121, cycle122, cycle123, cycle124, cycle125, cycle126, cycle127, cycle128, cycle129, cycle130, cycle131]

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
    (valid_cons cycle102_ok
    (valid_cons cycle103_ok
    (valid_cons cycle104_ok
    (valid_cons cycle105_ok
    (valid_cons cycle106_ok
    (valid_cons cycle107_ok
    (valid_cons cycle108_ok
    (valid_cons cycle109_ok
    (valid_cons cycle110_ok
    (valid_cons cycle111_ok
    (valid_cons cycle112_ok
    (valid_cons cycle113_ok
    (valid_cons cycle114_ok
    (valid_cons cycle115_ok
    (valid_cons cycle116_ok
    (valid_cons cycle117_ok
    (valid_cons cycle118_ok
    (valid_cons cycle119_ok
    (valid_cons cycle120_ok
    (valid_cons cycle121_ok
    (valid_cons cycle122_ok
    (valid_cons cycle123_ok
    (valid_cons cycle124_ok
    (valid_cons cycle125_ok
    (valid_cons cycle126_ok
    (valid_cons cycle127_ok
    (valid_cons cycle128_ok
    (valid_cons cycle129_ok
    (valid_cons cycle130_ok
    (valid_cons cycle131_ok
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def lifts : List ℕ := [9910, 28810, 38260, 42040, 42145, 57160, 59050, 61045, 87400, 113860, 123310, 136540, 142210, 144100, 202690, 240490, 250045, 266950, 293410, 312310, 321760, 334990, 335095, 340660, 361450, 370900, 418150, 420145, 437050, 454060, 467395, 476845, 495745, 503200, 533545, 539110, 558010, 571345, 586360, 588250, 618490, 637390, 665845, 675295, 692200, 709210, 728110, 731995, 741445, 748900, 769795, 862300, 881200, 890650, 892645, 907660, 956800, 966250, 994600, 996490, 1006045, 1013500, 1015495, 1030510, 1034290, 1034395, 1053295, 1060750, 1070200, 1072195, 1090990, 1100545, 1117450, 1125010, 1134460, 1136350, 1138345, 1145800, 1153360, 1166590, 1166695, 1211950, 1219510, 1228960, 1278100, 1297000, 1351810, 1402945, 1412395, 1429300, 1457650, 1469095, 1535245, 1550260, 1552150, 1563490, 1597510, 1601395, 1608850, 1610845, 1629745, 1686340, 1686445, 1693900, 1695895, 1741150, 1750600, 1760050, 1762045, 1778950, 1790290, 1799845, 1807300, 1809295, 1824310, 1845100, 1864000, 1882900, 1884790, 1892350, 1918810, 1932145, 1977400, 2005750, 2024650, 2026645, 2045545, 2051110, 2053000, 2071900, 2092795, 2098360, 2121145, 2126710, 2145610, 2175850]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [9910, 28810, 38260, 42040, 42145, 57160, 59050, 61045, 87400, 113860, 123310, 136540, 142210, 144100, 202690, 240490, 250045]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows23 cycles batch0 [
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,0,3), (93,0,3), (118,0,3), (57,0,5), (82,0,1), (68,0,1), (105,0,1), (13,0,5), (35,0,6), (34,0,128), (104,0,6), (81,0,23), (80,0,22), (79,0,42), (130,0,9), (116,0,51), (129,0,10), (117,0,2), (131,0,2), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,0,4), (94,0,10), (119,0,3), (58,0,15), (83,0,8), (69,0,1), (106,0,1), (14,0,4), (36,0,14), (34,209,64), (104,56,77), (81,183,253), (80,266,58), (79,140,268), (130,72,86), (116,6,119), (129,61,90), (117,46,50), (131,0,4), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,0,7), (95,0,17), (120,0,7), (59,0,1), (84,0,7), (70,0,2), (107,0,2), (15,0,6), (37,0,1), (34,56,27), (104,226,251), (81,266,85), (80,264,76), (79,210,104), (130,236,268), (116,10,145), (129,97,120), (117,154,161), (131,0,6), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,0,4), (96,0,1), (121,0,7), (60,0,3), (85,0,3), (71,0,1), (108,0,1), (16,0,2), (38,0,3), (34,197,217), (104,244,262), (81,77,192), (80,197,39), (79,18,208), (130,84,107), (116,120,5), (129,5,40), (117,91,97), (131,0,7), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,0,2), (97,0,2), (122,0,8), (61,0,4), (86,0,16), (72,0,2), (109,0,2), (17,0,3), (39,0,5), (34,247,11), (104,253,271), (81,202,29), (80,160,8), (79,236,158), (130,183,219), (116,83,226), (129,108,140), (117,155,162), (131,0,8), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,1,2), (97,12,19), (122,2,14), (61,18,7), (86,2,21), (72,9,12), (109,10,13), (18,0,7), (39,25,11), (34,269,211), (104,23,43), (81,170,37), (80,262,125), (79,76,60), (130,41,78), (116,14,218), (129,155,31), (117,29,36), (131,0,13), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,3,7), (95,1,11), (120,20,9), (59,8,21), (84,15,3), (70,0,3), (107,14,2), (15,1,14), (37,14,5), (34,74,55), (104,163,193), (81,73,227), (80,88,241), (79,249,239), (130,229,8), (116,78,19), (129,27,72), (117,82,86), (131,0,14), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,0,2), (98,0,11), (123,0,15), (62,0,23), (87,0,19), (73,0,3), (110,0,3), (19,0,4), (40,0,17), (34,189,196), (104,36,69), (81,98,257), (80,156,45), (79,102,106), (130,259,38), (116,88,49), (129,3,53), (117,30,38), (131,0,15), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,0,2), (99,0,4), (124,0,12), (63,0,7), (88,0,16), (74,0,3), (111,0,3), (20,0,8), (41,0,6), (34,121,207), (104,126,165), (81,63,10), (80,86,36), (79,194,34), (130,195,267), (116,82,127), (129,114,19), (117,64,74), (131,0,19), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,1,3), (93,4,1), (118,15,11), (57,11,16), (82,12,16), (68,0,4), (105,13,1), (13,4,16), (35,13,16), (34,101,5), (104,209,264), (81,146,159), (80,251,269), (79,220,191), (130,241,62), (116,31,173), (129,0,95), (117,158,2), (131,0,20), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,0,5), (100,0,1), (125,0,1), (64,0,4), (89,0,2), (75,0,1), (112,0,1), (21,0,7), (42,0,5), (34,204,234), (104,103,167), (81,238,267), (80,249,19), (79,17,25), (130,133,231), (116,35,209), (129,32,125), (117,90,111), (131,0,22), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,0,3), (101,0,4), (126,0,2), (65,0,14), (90,0,9), (76,0,2), (113,0,2), (22,0,5), (43,0,14), (34,191,129), (104,10,79), (81,137,209), (80,190,268), (79,172,233), (130,155,266), (116,136,113), (129,141,82), (117,143,164), (131,0,24), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,1,7), (95,6,15), (120,12,16), (59,16,13), (84,12,21), (70,0,5), (107,12,2), (15,5,13), (37,10,8), (34,156,163), (104,168,236), (81,134,221), (80,246,56), (79,157,245), (130,207,53), (116,46,25), (129,97,36), (117,138,161), (131,0,26), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,2,5), (100,2,10), (125,14,4), (64,3,2), (89,12,1), (75,0,2), (112,9,1), (21,2,1), (42,9,8), (34,223,265), (104,32,111), (81,41,130), (80,77,163), (79,62,168), (130,125,244), (116,100,94), (129,127,77), (117,25,45), (131,0,27), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,1,2), (97,18,19), (122,11,5), (61,2,17), (86,5,1), (72,9,16), (109,6,13), (18,8,17), (39,20,7), (34,137,144), (104,94,195), (81,208,166), (80,178,143), (79,109,206), (130,1,141), (116,154,107), (129,25,9), (117,39,70), (131,0,29), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,1,3), (101,3,2), (126,12,11), (65,12,6), (90,15,18), (76,0,6), (113,8,2), (22,6,11), (43,10,2), (34,35,8), (104,221,62), (81,3,59), (80,173,234), (79,117,105), (130,126,52), (116,161,245), (129,141,164), (117,128,164), (131,0,31), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,3,2), (97,13,16), (122,3,6), (61,12,9), (86,7,18), (72,0,10), (109,12,2), (17,8,2), (39,26,22), (34,184,24), (104,128,248), (81,216,14), (80,136,211), (79,136,173), (130,127,60), (116,126,239), (129,108,128), (117,118,162), (131,0,32), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows23_sound cycles_valid certificate0

private def batch1 : List ℕ := [266950, 293410, 312310, 321760, 334990, 335095, 340660, 361450, 370900, 418150, 420145, 437050, 454060, 467395, 476845, 495745, 503200]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows23 cycles batch1 [
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,5,7), (95,12,5), (120,3,5), (59,18,4), (84,22,8), (70,0,6), (107,11,2), (15,10,12), (37,13,20), (34,14,70), (104,28,169), (81,87,214), (80,63,184), (79,151,258), (130,173,101), (116,121,36), (129,27,63), (117,48,86), (131,0,34), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,0,3), (102,0,6), (127,0,15), (66,0,2), (91,0,19), (77,0,10), (114,0,10), (23,0,16), (44,0,2), (34,252,120), (104,127,267), (81,174,80), (80,222,139), (79,184,135), (130,220,166), (116,80,89), (129,79,132), (117,148,22), (131,0,35), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,2,4), (96,7,4), (121,14,9), (60,8,1), (85,4,2), (71,0,6), (108,5,1), (16,11,10), (38,1,7), (34,195,57), (104,180,63), (81,70,34), (80,220,181), (79,45,88), (130,23,251), (116,84,151), (129,136,45), (117,19,67), (131,0,37), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,4,3), (93,14,13), (118,19,8), (57,3,21), (82,22,20), (68,0,9), (105,8,1), (13,0,15), (35,11,6), (34,41,23), (104,78,238), (81,161,145), (80,218,201), (79,116,203), (130,185,152), (116,86,184), (129,0,86), (117,127,2), (131,0,39), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,6,3), (102,1,11), (127,22,19), (66,19,23), (91,10,14), (77,0,13), (114,14,10), (23,3,15), (44,11,17), (34,31,179), (104,259,154), (81,60,76), (80,162,180), (79,269,139), (130,209,184), (116,182,92), (129,111,34), (117,174,54), (131,0,40), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,2,7), (95,8,14), (120,13,8), (59,9,14), (84,17,20), (70,7,4), (107,13,10), (24,0,4), (37,12,17), (34,77,226), (104,265,160), (81,186,203), (80,126,145), (79,218,90), (130,48,24), (116,144,53), (129,51,135), (117,62,113), (131,0,41), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,3,4), (94,12,3), (119,13,8), (58,3,10), (83,17,20), (69,0,9), (106,6,1), (14,0,9), (36,6,14), (34,249,208), (104,146,34), (81,55,92), (80,214,259), (79,254,154), (130,261,242), (116,93,266), (129,61,161), (117,170,50), (131,0,43), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,7,4), (94,13,11), (119,12,10), (58,9,7), (83,12,18), (69,0,10), (106,5,1), (14,2,3), (36,2,1), (34,7,239), (104,70,256), (81,144,233), (80,54,137), (79,27,16), (130,253,250), (116,139,130), (129,169,102), (117,93,153), (131,0,44), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,6,7), (95,16,3), (120,14,15), (59,10,15), (84,11,23), (70,0,10), (107,7,2), (15,1,4), (37,3,5), (34,110,202), (104,241,155), (81,236,66), (80,53,157), (79,94,127), (130,146,151), (116,143,166), (129,27,144), (117,34,86), (131,0,46), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,4,3), (102,8,16), (127,17,25), (66,1,15), (91,7,3), (77,0,16), (114,11,10), (23,5,13), (44,4,18), (34,107,29), (104,260,197), (81,119,74), (80,51,14), (79,177,146), (130,186,230), (116,153,98), (129,12,171), (117,58,121), (131,0,48), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,1,5), (100,6,12), (125,10,3), (64,7,15), (89,14,9), (75,5,4), (112,7,6), (25,0,2), (42,6,2), (34,229,173), (104,145,73), (81,148,102), (80,113,71), (79,26,7), (130,217,263), (116,164,114), (129,157,142), (117,175,68), (131,0,49), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,1,4), (96,2,10), (121,8,15), (60,9,10), (85,12,13), (71,0,8), (108,3,1), (16,4,9), (38,4,5), (34,61,213), (104,45,268), (81,19,20), (80,48,49), (79,39,93), (130,264,51), (116,157,159), (129,73,74), (117,96,171), (131,0,50), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,4,7), (95,4,9), (120,6,1), (59,19,7), (84,10,13), (70,0,13), (107,4,2), (15,5,3), (37,18,8), (34,187,52), (104,245,200), (81,17,57), (80,200,254), (79,2,131), (130,124,197), (116,116,170), (129,97,104), (117,85,161), (131,0,52), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,0,2), (99,9,4), (124,4,1), (63,15,11), (88,13,20), (74,8,6), (111,11,9), (26,0,8), (41,3,1), (34,224,264), (104,159,124), (81,38,112), (80,106,185), (79,96,22), (130,257,69), (116,175,28), (129,137,170), (117,27,95), (131,0,55), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,5,2), (98,4,20), (123,9,8), (62,27,29), (87,17,27), (73,0,17), (110,5,3), (19,5,3), (40,22,1), (34,72,222), (104,48,21), (81,121,231), (80,104,204), (79,175,133), (130,147,238), (116,178,72), (129,3,35), (117,135,38), (131,0,57), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,5,3), (101,9,12), (126,9,10), (65,8,4), (90,19,13), (76,9,8), (113,6,5), (27,0,5), (43,13,5), (34,21,157), (104,120,93), (81,24,181), (80,101,261), (79,38,85), (130,221,58), (116,181,134), (129,64,107), (117,4,83), (131,0,58), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,5,2), (99,3,8), (124,5,7), (63,16,13), (88,9,1), (74,0,12), (111,5,3), (20,2,7), (41,18,13), (34,267,236), (104,137,115), (81,88,260), (80,40,196), (79,251,63), (130,92,196), (116,171,150), (129,114,174), (117,169,74), (131,0,59), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows23_sound cycles_valid certificate1

private def batch2 : List ℕ := [533545, 539110, 558010, 571345, 586360, 588250, 618490, 637390, 665845, 675295, 692200, 709210, 728110, 731995, 741445, 748900, 769795]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows23 cycles batch2 [
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,5,4), (94,14,1), (119,15,2), (58,16,11), (83,2,19), (69,7,6), (106,9,8), (28,0,6), (36,8,3), (34,169,16), (104,242,234), (81,101,72), (80,96,68), (79,43,262), (130,88,215), (116,189,20), (129,21,96), (117,89,3), (131,0,64), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,3,5), (100,3,9), (125,6,12), (64,14,10), (89,7,6), (75,0,9), (112,2,1), (21,4,6), (42,11,10), (34,82,260), (104,119,117), (81,261,248), (80,193,174), (79,83,51), (130,42,165), (116,129,236), (129,32,109), (117,31,111), (131,0,66), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,5,7), (95,10,5), (120,19,10), (59,12,20), (84,1,2), (70,0,1), (107,1,2), (15,8,11), (37,7,15), (34,30,186), (104,178,182), (81,163,196), (80,191,219), (79,221,4), (130,100,249), (116,133,60), (129,97,22), (117,71,161), (131,0,67), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,1,2), (99,14,1), (124,16,9), (63,9,2), (88,5,11), (74,8,9), (111,8,9), (26,4,5), (41,14,8), (34,69,134), (104,96,110), (81,190,250), (80,91,158), (79,47,169), (130,227,105), (116,200,160), (129,137,76), (117,8,95), (131,0,68), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,3,2), (99,6,13), (124,18,13), (63,1,6), (88,7,15), (74,0,1), (111,2,3), (20,4,6), (41,12,15), (34,81,83), (104,143,157), (81,152,256), (80,188,24), (79,161,69), (130,77,240), (116,141,156), (129,18,126), (117,53,147), (131,0,69), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,0,2), (103,0,5), (128,0,13), (67,0,2), (92,0,6), (78,0,1), (115,0,1), (29,0,7), (45,0,2), (34,155,180), (104,7,26), (81,53,168), (80,31,130), (79,64,250), (130,7,163), (116,191,213), (129,56,7), (117,106,32), (131,0,70), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,6,2), (97,1,8), (122,20,25), (61,26,25), (86,23,9), (72,9,13), (109,9,13), (18,16,15), (39,17,16), (34,17,171), (104,107,147), (81,234,139), (80,129,44), (79,182,228), (130,159,83), (116,261,124), (129,25,165), (117,146,70), (131,0,75), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,6,2), (98,1,17), (123,23,2), (62,28,17), (87,21,15), (73,8,12), (110,10,14), (30,0,1), (40,16,4), (34,220,100), (104,172,217), (81,131,84), (80,127,83), (79,41,186), (130,234,161), (116,263,193), (129,85,69), (117,17,115), (131,0,76), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,7,2), (97,15,5), (122,9,26), (61,8,14), (86,26,27), (72,0,4), (109,18,2), (17,0,1), (39,23,5), (34,65,47), (104,139,194), (81,241,264), (80,84,109), (79,204,198), (130,40,260), (116,220,269), (129,108,115), (117,56,162), (131,0,79), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,3,2), (99,5,13), (124,6,19), (63,3,14), (88,18,2), (74,8,10), (111,7,9), (26,6,7), (41,2,17), (34,166,13), (104,27,95), (81,45,99), (80,82,134), (79,271,33), (130,200,158), (116,227,50), (129,137,158), (117,166,95), (131,0,82), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,1,2), (103,3,4), (128,9,4), (67,9,10), (92,9,14), (78,0,3), (115,8,1), (29,5,1), (45,6,8), (34,255,60), (104,215,16), (81,207,18), (80,20,99), (79,10,125), (130,247,218), (116,217,102), (129,56,91), (117,88,32), (131,0,84), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,4,3), (102,3,16), (127,11,3), (66,22,9), (91,12,27), (77,0,7), (114,3,10), (23,4,11), (44,21,12), (34,123,147), (104,138,218), (81,199,51), (80,168,41), (79,238,166), (130,108,96), (116,168,111), (129,79,117), (117,77,22), (131,0,87), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,1,4), (96,9,10), (121,3,4), (60,5,6), (85,15,8), (71,0,2), (108,9,1), (16,3,8), (38,12,13), (34,73,79), (104,196,17), (81,94,4), (80,166,79), (79,111,113), (130,181,182), (116,172,176), (129,136,29), (117,124,67), (131,0,90), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,4,5), (100,4,5), (125,7,8), (64,9,11), (89,11,4), (75,5,8), (112,3,6), (25,0,1), (42,12,2), (34,3,66), (104,219,33), (81,28,226), (80,73,10), (79,145,167), (130,132,135), (116,240,262), (129,157,48), (117,126,68), (131,0,91), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,7,4), (94,8,11), (119,17,1), (58,5,14), (83,7,4), (69,7,12), (106,3,8), (28,4,5), (36,7,15), (34,108,28), (104,114,210), (81,116,56), (80,72,25), (79,214,3), (130,45,56), (116,243,37), (129,21,89), (117,59,3), (131,0,93), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,2,4), (96,11,4), (121,1,6), (60,12,4), (85,10,7), (71,0,3), (108,8,1), (16,4,1), (38,8,5), (34,94,106), (104,135,225), (81,189,142), (80,16,244), (79,156,246), (130,176,194), (116,231,59), (129,73,146), (117,51,171), (131,0,94), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,0,2), (97,0,2), (122,0,8), (61,0,4), (86,12,16), (72,0,8), (109,14,2), (17,4,7), (39,8,12), (34,161,182), (104,67,179), (81,103,118), (80,70,85), (79,152,68), (130,14,44), (116,254,137), (129,108,30), (117,42,162), (131,0,96), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows23_sound cycles_valid certificate2

private def batch3 : List ℕ := [862300, 881200, 890650, 892645, 907660, 956800, 966250, 994600, 996490, 1006045, 1013500, 1015495, 1030510, 1034290, 1034395, 1053295, 1060750]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows23 cycles batch3 [
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,5,3), (93,5,12), (118,10,16), (57,2,12), (82,17,10), (68,0,8), (105,9,1), (13,14,12), (35,14,4), (34,37,206), (104,227,121), (81,138,107), (80,2,237), (79,179,229), (130,63,149), (116,264,219), (129,100,98), (117,144,104), (131,0,103), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,5,4), (94,4,1), (119,7,14), (58,1,4), (83,14,15), (69,0,8), (106,7,1), (14,8,7), (36,9,11), (34,244,135), (104,24,187), (81,39,54), (80,1,18), (79,40,189), (130,118,239), (116,270,39), (129,169,1), (117,16,153), (131,0,104), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,4,7), (95,7,9), (120,11,18), (59,2,11), (84,14,19), (70,0,8), (107,9,2), (15,10,9), (37,11,20), (34,89,103), (104,188,89), (81,127,175), (80,270,35), (79,108,24), (130,29,137), (116,4,79), (129,27,41), (117,122,86), (131,0,106), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,1,2), (98,7,8), (123,16,27), (62,25,7), (87,29,6), (73,0,13), (110,9,3), (19,7,2), (40,21,9), (34,205,250), (104,64,239), (81,155,206), (80,57,100), (79,231,164), (130,59,170), (116,18,99), (129,3,20), (117,69,38), (131,0,107), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,3,2), (98,16,5), (123,19,5), (62,14,12), (87,1,13), (73,8,2), (110,1,14), (30,12,4), (40,19,15), (34,218,192), (104,112,19), (81,117,210), (80,146,235), (79,72,65), (130,162,36), (116,215,90), (129,49,75), (117,108,81), (131,0,108), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,3,4), (96,5,3), (121,5,2), (60,2,7), (85,14,11), (71,0,7), (108,4,1), (16,12,13), (38,6,11), (34,33,116), (104,270,205), (81,198,129), (80,258,187), (79,50,265), (130,121,35), (116,23,69), (129,73,133), (117,20,171), (131,0,113), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,6,3), (93,10,9), (118,2,1), (57,13,6), (82,6,3), (68,0,12), (105,5,1), (13,1,3), (35,22,15), (34,133,86), (104,170,104), (81,6,245), (80,257,205), (79,122,97), (130,34,205), (116,26,105), (129,100,8), (117,130,104), (131,0,116), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,5,7), (95,12,5), (120,3,5), (59,18,4), (84,6,8), (70,0,12), (107,5,2), (15,1,2), (37,19,5), (34,185,241), (104,130,72), (81,268,25), (80,250,15), (79,58,170), (130,2,193), (116,34,201), (129,27,116), (117,103,86), (131,0,118), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,0,5), (100,7,1), (125,9,11), (64,5,13), (89,5,8), (75,0,6), (112,5,1), (21,10,3), (42,3,7), (34,263,76), (104,266,222), (81,185,217), (80,81,117), (79,230,81), (130,190,117), (116,95,271), (129,67,166), (117,163,150), (131,0,119), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,6,3), (102,12,11), (127,24,6), (66,7,24), (91,5,11), (77,12,9), (114,1,15), (31,0,4), (44,14,3), (34,148,92), (104,173,132), (81,105,172), (80,47,97), (79,252,144), (130,191,122), (116,55,265), (129,33,131), (117,160,149), (131,0,121), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,7,2), (97,3,5), (122,4,12), (61,13,10), (86,14,24), (72,9,5), (109,17,13), (18,2,5), (39,24,19), (34,130,168), (104,183,151), (81,177,255), (80,247,52), (79,201,119), (130,74,16), (116,45,17), (129,93,28), (117,152,139), (131,0,123), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,2,3), (101,15,1), (126,4,13), (65,1,18), (90,1,10), (76,9,5), (113,9,5), (27,4,1), (43,1,18), (34,256,59), (104,58,25), (81,201,2), (80,46,124), (79,49,253), (130,91,43), (116,57,47), (129,64,6), (117,92,83), (131,0,124), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,4,3), (101,6,14), (126,7,16), (65,13,2), (90,3,14), (76,0,11), (113,3,2), (22,12,10), (43,17,4), (34,4,271), (104,109,74), (81,169,13), (80,132,260), (79,163,159), (130,208,160), (116,250,33), (129,106,58), (117,140,132), (131,0,126), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,3,2), (97,4,16), (122,1,15), (61,21,6), (86,3,20), (72,9,7), (109,15,13), (18,4,13), (39,14,28), (34,153,193), (104,123,91), (81,258,109), (80,75,202), (79,237,256), (130,70,22), (116,104,146), (129,25,145), (117,76,70), (131,0,127), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,2,3), (93,6,16), (118,17,4), (57,7,18), (82,2,11), (68,7,6), (105,11,10), (32,0,3), (35,19,7), (34,198,246), (104,133,100), (81,97,232), (80,43,164), (79,195,207), (130,157,114), (116,64,115), (129,123,84), (117,141,133), (131,0,128), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,2,4), (94,5,6), (119,11,4), (58,8,6), (83,5,16), (69,7,5), (106,10,8), (28,4,3), (36,17,15), (34,143,175), (104,189,174), (81,271,184), (80,42,208), (79,56,162), (130,232,202), (116,66,179), (129,21,160), (117,10,3), (131,0,130), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,0,4), (96,8,1), (121,13,10), (60,14,15), (85,6,1), (71,0,9), (108,2,1), (16,4,7), (38,2,5), (34,127,259), (104,207,192), (81,62,262), (80,242,159), (79,1,132), (130,97,82), (116,56,194), (129,73,50), (117,1,171), (131,0,132), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows23_sound cycles_valid certificate3

private def batch4 : List ℕ := [1070200, 1072195, 1090990, 1100545, 1117450, 1125010, 1134460, 1136350, 1138345, 1145800, 1153360, 1166590, 1166695, 1211950, 1219510, 1228960, 1278100]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows23 cycles batch4 [
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,7,3), (93,15,7), (118,18,9), (57,9,19), (82,24,18), (68,0,14), (105,3,1), (13,6,11), (35,12,20), (34,237,216), (104,102,92), (81,154,95), (80,240,179), (79,71,242), (130,10,262), (116,61,232), (129,100,92), (117,107,104), (131,0,133), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,1,2), (103,11,4), (128,12,11), (67,6,1), (92,4,3), (78,6,5), (115,6,5), (33,0,4), (45,11,4), (34,95,104), (104,254,243), (81,180,126), (80,38,267), (79,199,107), (130,37,21), (116,70,257), (129,81,65), (117,55,52), (131,0,134), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,2,3), (93,17,16), (118,13,12), (57,15,14), (82,15,14), (68,0,15), (105,2,1), (13,7,2), (35,2,1), (34,258,248), (104,30,29), (81,240,237), (80,69,67), (79,114,110), (130,4,3), (116,112,110), (129,38,37), (117,41,40), (131,0,136), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,4,2), (98,18,2), (123,20,22), (62,5,13), (87,9,10), (73,0,1), (110,2,3), (19,5,1), (40,20,1), (34,140,268), (104,212,216), (81,167,193), (80,34,55), (79,130,178), (130,5,13), (116,77,108), (129,3,11), (117,35,38), (131,0,1), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,0,2), (97,10,2), (122,18,27), (61,5,24), (86,31,6), (72,9,11), (109,11,13), (18,6,12), (39,9,1), (34,232,45), (104,129,140), (81,40,104), (80,233,29), (79,148,261), (130,49,68), (116,68,152), (129,93,105), (117,136,139), (131,0,3), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,1,3), (102,7,2), (127,18,23), (66,20,17), (91,25,6), (77,0,1), (114,9,10), (23,12,10), (44,20,19), (34,270,174), (104,149,164), (81,224,33), (80,121,199), (79,36,192), (130,19,46), (116,8,128), (129,79,101), (117,14,22), (131,0,5), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,5,3), (101,10,12), (126,17,6), (65,7,11), (90,16,4), (76,0,1), (113,1,2), (22,3,2), (43,7,11), (34,105,136), (104,37,57), (81,36,143), (80,119,226), (79,103,28), (130,179,216), (116,12,165), (129,106,139), (117,119,132), (131,0,9), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,0,2), (98,9,11), (123,21,4), (62,6,15), (87,31,14), (73,8,9), (110,13,14), (30,6,14), (40,10,13), (34,178,238), (104,181,206), (81,220,50), (80,230,65), (79,11,215), (130,103,136), (116,74,222), (129,152,15), (117,5,13), (131,0,10), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,4,3), (93,11,13), (118,5,14), (57,4,8), (82,19,5), (68,7,10), (105,7,10), (32,2,1), (35,9,17), (34,39,119), (104,54,85), (81,247,83), (80,32,142), (79,138,78), (130,129,169), (116,85,246), (129,123,167), (117,120,133), (131,0,11), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,4,3), (102,8,16), (127,17,25), (66,1,15), (91,18,3), (77,0,3), (114,7,10), (23,14,2), (44,15,24), (34,25,201), (104,80,108), (81,32,171), (80,227,87), (79,82,52), (130,17,57), (116,76,267), (129,12,55), (117,112,121), (131,0,12), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,5,3), (93,2,12), (118,6,21), (57,17,10), (82,21,7), (68,0,3), (105,14,1), (13,13,10), (35,5,21), (34,54,71), (104,105,141), (81,215,90), (80,114,12), (79,241,247), (130,254,33), (116,16,237), (129,0,52), (117,167,2), (131,0,16), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,0,3), (102,10,6), (127,14,1), (66,11,14), (91,8,1), (77,0,4), (114,6,10), (23,17,9), (44,5,7), (34,42,228), (104,12,44), (81,111,27), (80,60,256), (79,126,196), (130,11,67), (116,125,131), (129,111,175), (117,43,54), (131,0,17), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,3,7), (95,13,11), (120,4,17), (59,5,6), (84,16,9), (70,7,11), (107,6,10), (24,3,2), (37,6,9), (34,90,19), (104,22,52), (81,235,147), (80,28,206), (79,75,142), (130,99,156), (116,96,103), (129,51,103), (117,98,113), (131,0,18), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,5,2), (103,9,8), (128,7,6), (67,3,7), (92,11,12), (78,0,2), (115,9,1), (29,0,6), (45,12,2), (34,225,212), (104,161,223), (81,96,122), (80,215,252), (79,23,21), (130,106,204), (116,91,259), (129,56,153), (117,9,32), (131,0,21), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,6,2), (98,13,17), (123,11,13), (62,19,2), (87,28,4), (73,8,15), (110,7,14), (30,12,13), (40,3,15), (34,262,87), (104,184,252), (81,1,44), (80,105,153), (79,193,219), (130,87,180), (116,38,228), (129,49,149), (117,63,81), (131,0,23), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,2,3), (102,14,18), (127,4,10), (66,12,5), (91,16,21), (77,0,5), (114,5,10), (23,0,1), (44,8,2), (34,99,50), (104,83,152), (81,89,164), (80,103,175), (79,257,59), (130,265,90), (116,42,3), (129,79,16), (117,172,22), (131,0,25), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,1,3), (93,8,1), (118,20,7), (57,20,1), (82,4,23), (68,0,5), (105,12,1), (13,1,9), (35,10,15), (34,170,235), (104,247,59), (81,165,82), (80,207,131), (79,234,259), (130,222,89), (116,106,248), (129,100,80), (117,75,104), (131,0,28), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows23_sound cycles_valid certificate4

private def batch5 : List ℕ := [1297000, 1351810, 1402945, 1412395, 1429300, 1457650, 1469095, 1535245, 1550260, 1552150, 1563490, 1597510, 1601395, 1608850, 1610845, 1629745, 1686340]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows23 cycles batch5 [
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,1,4), (94,7,9), (119,16,6), (58,17,12), (83,6,3), (69,0,3), (106,12,1), (14,2,6), (36,5,1), (34,117,164), (104,31,144), (81,65,35), (80,203,171), (79,99,212), (130,26,171), (116,109,67), (129,169,154), (117,117,153), (131,0,30), (0,0,0)],
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,0,4), (96,6,1), (121,11,12), (60,11,13), (85,9,16), (71,0,5), (108,6,1), (16,3,6), (38,9,13), (34,145,115), (104,81,211), (81,136,246), (80,89,194), (79,73,155), (130,39,225), (116,73,212), (129,136,4), (117,28,67), (131,0,33), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,3,2), (99,5,13), (124,6,19), (63,3,14), (88,4,2), (74,8,2), (111,1,9), (26,0,3), (41,10,1), (34,78,183), (104,125,3), (81,239,197), (80,4,223), (79,183,217), (130,28,256), (116,138,210), (129,137,46), (117,49,95), (131,0,36), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,7,2), (98,15,14), (123,12,3), (62,9,3), (87,2,30), (73,0,11), (110,11,3), (19,5,6), (40,5,1), (34,181,151), (104,18,177), (81,43,31), (80,3,253), (79,244,55), (130,189,154), (116,142,253), (129,3,87), (117,157,38), (131,0,38), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,4,2), (97,6,14), (122,10,7), (61,11,15), (86,28,29), (72,9,1), (109,1,13), (18,6,3), (39,21,1), (34,10,190), (104,202,98), (81,205,228), (80,192,212), (79,263,147), (130,235,214), (116,132,52), (129,93,13), (117,84,139), (131,0,42), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,0,3), (102,4,6), (127,7,8), (66,4,6), (91,15,22), (77,0,15), (114,12,10), (23,14,8), (44,23,24), (34,63,91), (104,158,65), (81,194,12), (80,189,23), (79,202,211), (130,201,203), (116,140,147), (129,12,122), (117,66,121), (131,0,45), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,7,4), (94,8,11), (119,17,1), (58,5,14), (83,13,4), (69,7,2), (106,13,8), (28,0,2), (36,13,3), (34,26,200), (104,204,122), (81,21,156), (80,265,107), (79,123,188), (130,120,131), (116,155,202), (129,21,138), (117,116,3), (131,0,47), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,0,3), (101,5,4), (126,1,14), (65,10,16), (90,5,7), (76,9,4), (113,10,5), (27,2,3), (43,8,12), (34,227,210), (104,14,231), (81,91,106), (80,255,6), (79,67,153), (130,237,30), (116,169,195), (129,64,70), (117,12,83), (131,0,51), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,1,3), (101,13,2), (126,3,19), (65,5,17), (90,8,11), (76,0,10), (113,4,2), (22,8,1), (43,6,16), (34,243,165), (104,49,11), (81,58,115), (80,64,122), (79,176,53), (130,81,145), (116,118,188), (129,106,124), (117,57,132), (131,0,53), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,5,2), (98,12,20), (123,1,24), (62,1,24), (87,16,23), (73,8,6), (110,16,14), (30,15,11), (40,7,23), (34,58,266), (104,198,156), (81,249,30), (80,172,239), (79,79,235), (130,15,79), (116,162,255), (129,152,173), (117,110,13), (131,0,54), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,4,2), (99,2,11), (124,17,14), (63,5,4), (88,8,14), (74,0,11), (111,6,3), (20,5,1), (41,5,4), (34,230,67), (104,233,201), (81,243,46), (80,21,95), (79,48,266), (130,95,178), (116,216,97), (129,54,78), (117,101,7), (131,0,56), (0,0,0)],
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,1,7), (95,6,15), (120,12,16), (59,16,13), (84,5,21), (70,0,14), (107,3,2), (15,0,7), (37,4,1), (34,242,251), (104,71,50), (81,230,124), (80,61,236), (79,243,70), (130,111,224), (116,123,117), (129,97,151), (117,79,161), (131,0,60), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,1,2), (97,7,19), (122,13,19), (61,19,20), (86,8,30), (72,0,19), (109,3,2), (17,0,6), (39,4,5), (34,172,233), (104,97,76), (81,162,69), (80,245,149), (79,6,118), (130,75,174), (116,183,185), (129,108,172), (117,80,162), (131,0,61), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,5,4), (94,4,1), (119,7,14), (58,1,4), (83,1,15), (69,0,13), (106,2,1), (14,2,1), (36,16,1), (34,158,53), (104,116,99), (81,225,153), (80,165,92), (79,222,92), (130,213,66), (116,177,203), (129,169,57), (117,72,153), (131,0,62), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,5,2), (99,12,8), (124,10,15), (63,12,19), (88,10,3), (74,8,7), (111,10,9), (26,6,2), (41,9,17), (34,18,194), (104,261,250), (81,251,188), (80,243,169), (79,77,227), (130,243,85), (116,186,223), (129,137,39), (117,18,95), (131,0,63), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,5,3), (102,5,13), (127,12,21), (66,16,10), (91,26,23), (77,12,11), (114,16,15), (31,0,3), (44,9,3), (34,221,124), (104,47,42), (81,151,128), (80,238,213), (79,216,185), (130,47,168), (116,190,48), (129,33,110), (117,61,149), (131,0,65), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,5,3), (102,17,13), (127,9,5), (66,25,8), (91,13,24), (77,0,2), (114,8,10), (23,7,19), (44,16,22), (34,20,126), (104,228,257), (81,11,132), (80,11,118), (79,137,87), (130,138,55), (116,251,41), (129,111,66), (117,134,54), (131,0,71), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows23_sound cycles_valid certificate5

private def batch6 : List ℕ := [1686445, 1693900, 1695895, 1741150, 1750600, 1760050, 1762045, 1778950, 1790290, 1799845, 1807300, 1809295, 1824310, 1845100, 1864000, 1882900, 1884790]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows23 cycles batch6 [
  [(0,0,0), (0,4,3), (1,2,17), (4,0,1), (48,1,7), (95,2,15), (120,2,21), (59,17,3), (84,18,4), (70,7,9), (107,8,10), (24,1,5), (37,16,2), (34,68,177), (104,240,263), (81,125,254), (80,231,78), (79,89,35), (130,248,142), (116,204,260), (129,51,2), (117,24,113), (131,0,72), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,6,3), (93,10,9), (118,2,1), (57,13,6), (82,13,3), (68,0,2), (105,15,1), (13,6,8), (35,8,20), (34,49,261), (104,258,15), (81,195,52), (80,155,33), (79,31,12), (130,112,32), (116,196,9), (129,100,60), (117,11,104), (131,0,73), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,0,2), (103,6,5), (128,3,2), (67,11,5), (92,1,7), (78,6,7), (115,4,5), (33,0,3), (45,10,4), (34,167,139), (104,142,166), (81,218,86), (80,229,98), (79,160,150), (130,139,61), (116,206,32), (129,81,42), (117,131,52), (131,0,74), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,7,2), (97,3,5), (122,4,12), (61,13,10), (86,25,24), (72,9,14), (109,8,13), (18,6,10), (39,6,1), (34,46,84), (104,5,51), (81,75,67), (80,151,140), (79,101,29), (130,150,94), (116,205,187), (129,93,88), (117,37,139), (131,0,77), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,3,2), (99,7,13), (124,2,11), (63,8,10), (88,17,19), (74,0,4), (111,13,3), (20,2,3), (41,11,13), (34,150,48), (104,176,224), (81,173,187), (80,150,161), (79,181,141), (130,65,12), (116,208,225), (129,114,119), (117,145,74), (131,0,78), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,7,2), (98,3,14), (123,6,18), (62,16,26), (87,24,25), (73,8,14), (110,8,14), (30,6,10), (40,6,13), (34,257,15), (104,66,134), (81,259,15), (80,148,183), (79,240,248), (130,226,177), (116,211,268), (129,152,163), (117,78,13), (131,0,80), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,2,3), (93,6,16), (118,17,4), (57,7,18), (82,8,11), (68,7,13), (105,4,10), (32,2,4), (35,3,17), (34,112,160), (104,220,9), (81,5,42), (80,216,271), (79,95,115), (130,252,210), (116,224,22), (129,123,134), (117,26,133), (131,0,81), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,6,3), (101,7,8), (126,5,18), (65,3,19), (90,6,12), (76,0,3), (113,11,2), (22,4,7), (43,19,15), (34,199,203), (104,136,203), (81,160,244), (80,147,232), (79,112,205), (130,31,271), (116,214,81), (129,43,68), (117,125,60), (131,0,83), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,6,3), (102,1,11), (127,22,19), (66,19,23), (91,2,14), (77,0,6), (114,4,10), (23,17,6), (44,1,7), (34,114,1), (104,171,246), (81,157,263), (80,263,90), (79,86,226), (130,113,93), (116,13,167), (129,111,147), (117,114,54), (131,0,85), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,1,2), (103,11,4), (128,12,11), (67,6,1), (92,10,3), (78,6,8), (115,3,5), (33,2,1), (45,1,9), (34,6,22), (104,68,153), (81,81,222), (80,210,74), (79,100,19), (130,115,102), (116,234,163), (129,81,118), (117,109,52), (131,0,86), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,4,5), (100,11,5), (125,2,15), (64,12,6), (89,10,3), (75,0,3), (112,8,1), (21,5,9), (42,4,13), (34,254,97), (104,88,175), (81,150,22), (80,144,30), (79,46,267), (130,269,258), (116,221,180), (129,127,14), (117,100,45), (131,0,88), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,4,2), (97,17,14), (122,17,16), (61,3,23), (86,17,4), (72,0,6), (109,16,2), (17,8,5), (39,2,22), (34,109,245), (104,237,46), (81,176,49), (80,209,94), (79,180,129), (130,25,18), (116,235,199), (129,108,162), (117,47,162), (131,0,89), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,5,2), (97,9,11), (122,22,23), (61,22,27), (86,22,10), (72,9,15), (109,7,13), (18,11,9), (39,27,3), (34,122,188), (104,8,101), (81,141,61), (80,37,228), (79,9,32), (130,128,134), (116,174,192), (129,155,47), (117,87,36), (131,0,92), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,0,2), (97,10,2), (122,18,27), (61,5,24), (86,11,6), (72,9,17), (109,5,13), (18,14,1), (39,18,10), (34,141,214), (104,213,39), (81,229,204), (80,141,110), (79,54,174), (130,123,144), (116,233,75), (129,93,168), (117,23,139), (131,0,95), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,0,2), (98,9,11), (123,21,4), (62,6,15), (87,12,14), (73,8,16), (110,6,14), (30,15,3), (40,18,23), (34,93,149), (104,2,118), (81,123,149), (80,138,154), (79,197,124), (130,198,233), (116,238,135), (129,152,71), (117,65,13), (131,0,97), (0,0,0)],
  [(0,0,0), (0,1,3), (1,6,19), (10,0,1), (54,0,3), (101,11,4), (126,15,8), (65,15,9), (90,17,2), (76,0,7), (113,7,2), (22,9,13), (43,9,3), (34,40,80), (104,60,185), (81,26,93), (80,135,198), (79,61,74), (130,6,54), (116,244,207), (129,43,150), (117,105,60), (131,0,98), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,4,2), (98,10,2), (123,17,7), (62,18,11), (87,3,11), (73,8,18), (110,4,14), (30,0,9), (40,11,4), (34,111,176), (104,208,53), (81,212,9), (80,248,50), (79,232,260), (130,192,245), (116,43,7), (129,85,23), (117,165,115), (131,0,99), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows23_sound cycles_valid certificate6

private def batch7 : List ℕ := [1892350, 1918810, 1932145, 1977400, 2005750, 2024650, 2026645, 2045545, 2051110, 2053000, 2071900, 2092795, 2098360, 2121145, 2126710, 2145610, 2175850]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate7 : checkRows23 cycles batch7 [
  [(0,0,0), (0,6,3), (1,14,1), (5,0,1), (49,1,4), (96,2,10), (121,8,15), (60,9,10), (85,5,13), (71,0,4), (108,7,1), (16,12,5), (38,10,11), (34,138,43), (104,229,87), (81,114,211), (80,133,224), (79,128,190), (130,167,223), (116,247,249), (129,73,17), (117,44,171), (131,0,100), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,3,2), (103,7,1), (128,8,5), (67,13,8), (92,5,13), (78,0,4), (115,7,1), (29,4,3), (45,7,3), (34,118,102), (104,41,186), (81,200,78), (80,27,177), (79,165,66), (130,211,20), (116,197,44), (129,121,94), (117,142,94), (131,0,101), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,5,2), (98,4,20), (123,9,8), (62,27,29), (87,7,27), (73,0,10), (110,12,3), (19,0,8), (40,12,17), (34,159,51), (104,235,113), (81,219,135), (80,195,116), (79,264,225), (130,71,140), (116,2,148), (129,3,148), (117,73,38), (131,0,102), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,5,3), (102,15,13), (127,2,13), (66,21,3), (91,17,20), (77,0,14), (114,13,10), (23,5,18), (44,10,18), (34,36,253), (104,106,1), (81,79,113), (80,123,152), (79,213,98), (130,76,188), (116,1,62), (129,12,26), (117,156,121), (131,0,105), (0,0,0)],
  [(0,0,0), (0,0,3), (1,0,5), (2,0,1), (46,1,3), (93,8,1), (118,20,7), (57,20,1), (82,9,23), (68,0,11), (105,6,1), (13,6,17), (35,18,20), (34,88,142), (104,55,249), (81,71,182), (80,120,221), (79,149,171), (130,50,175), (116,11,158), (129,100,129), (117,137,104), (131,0,109), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,1,4), (94,7,9), (119,16,6), (58,17,12), (83,11,3), (69,0,11), (106,4,1), (14,5,10), (36,12,4), (34,34,75), (104,131,40), (81,252,120), (80,115,7), (79,15,120), (130,104,270), (116,15,230), (129,169,44), (117,6,153), (131,0,110), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,1,2), (99,14,1), (124,16,9), (63,9,2), (88,21,11), (74,8,5), (111,12,9), (26,0,1), (41,7,1), (34,154,219), (104,4,199), (81,270,158), (80,186,66), (79,143,255), (130,130,27), (116,30,256), (129,137,24), (117,123,95), (131,0,111), (0,0,0)],
  [(0,0,0), (0,7,3), (1,20,15), (11,0,1), (55,2,3), (102,9,18), (127,20,16), (66,13,18), (91,9,4), (77,12,8), (114,2,15), (31,1,2), (44,6,13), (34,98,152), (104,61,269), (81,179,100), (80,182,112), (79,8,209), (130,206,98), (116,40,71), (129,33,99), (117,168,149), (131,0,112), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,7,2), (98,19,14), (123,29,25), (62,8,22), (87,26,22), (73,8,4), (110,18,14), (30,5,8), (40,24,8), (34,12,132), (104,214,150), (81,48,269), (80,17,217), (79,44,270), (130,148,64), (116,229,21), (129,49,112), (117,99,81), (131,0,114), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,3,2), (97,20,16), (122,24,21), (61,16,1), (86,19,13), (72,9,3), (109,19,13), (18,6,18), (39,15,1), (34,85,231), (104,84,20), (81,242,191), (80,111,62), (79,224,187), (130,80,255), (116,24,87), (129,93,156), (117,159,139), (131,0,115), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,3,2), (98,21,5), (123,26,28), (62,21,20), (87,20,18), (73,8,5), (110,17,14), (30,6,2), (40,14,13), (34,32,162), (104,148,90), (81,140,133), (80,108,102), (79,91,134), (130,143,73), (116,29,149), (129,152,62), (117,33,13), (131,0,117), (0,0,0)],
  [(0,0,0), (0,10,3), (1,16,13), (3,0,1), (47,6,4), (94,2,15), (119,5,9), (58,13,2), (83,9,10), (69,7,4), (106,11,8), (28,0,1), (36,10,3), (34,96,240), (104,86,35), (81,64,110), (80,176,225), (79,84,223), (130,246,172), (116,54,242), (129,21,113), (117,21,3), (131,0,120), (0,0,0)],
  [(0,0,0), (0,5,3), (1,8,9), (9,0,1), (53,4,5), (100,8,5), (125,13,5), (64,8,1), (89,13,15), (75,0,7), (112,4,1), (21,4,8), (42,1,10), (34,9,215), (104,230,191), (81,223,7), (80,13,59), (79,121,13), (130,187,119), (116,241,198), (129,32,130), (117,129,111), (131,0,122), (0,0,0)],
  [(0,0,0), (0,3,3), (1,18,3), (6,0,1), (50,7,2), (97,15,5), (122,9,26), (61,8,14), (86,15,27), (72,0,18), (109,4,2), (17,8,9), (39,13,22), (34,146,131), (104,38,13), (81,47,178), (80,170,26), (79,20,14), (130,212,164), (116,63,101), (129,108,59), (117,173,162), (131,0,125), (0,0,0)],
  [(0,0,0), (0,9,3), (1,10,21), (12,0,1), (56,4,2), (103,2,10), (128,10,1), (67,4,12), (92,8,2), (78,0,9), (115,2,1), (29,8,2), (45,5,13), (34,62,113), (104,190,162), (81,213,68), (80,9,128), (79,57,80), (130,153,110), (116,252,58), (129,121,83), (117,102,94), (131,0,129), (0,0,0)],
  [(0,0,0), (0,8,3), (1,4,7), (8,0,1), (52,4,2), (99,10,11), (124,8,3), (63,18,17), (88,12,6), (74,0,13), (111,4,3), (20,4,9), (41,16,15), (34,2,44), (104,255,232), (81,108,16), (80,5,167), (79,200,30), (130,228,199), (116,258,122), (129,18,159), (117,151,147), (131,0,131), (0,0,0)],
  [(0,0,0), (0,2,3), (1,12,11), (7,0,1), (51,4,2), (98,6,2), (123,14,10), (62,10,4), (87,8,5), (73,8,7), (110,15,14), (30,15,7), (40,2,23), (34,125,38), (104,82,75), (81,8,265), (80,93,80), (79,37,5), (130,116,109), (116,65,27), (129,152,143), (117,15,13), (131,0,135), (0,0,0)]
] = true := by decide +kernel

private theorem rows7 : EvenRows batch7 :=
  checkRows23_sound cycles_valid certificate7

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows (append_rows rows0 rows1) (append_rows rows2 rows3)) (append_rows (append_rows rows4 rows5) (append_rows rows6 rows7)))

end PascalColumnTwentyThree

open PascalColumnTwentyThree

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := allRows
