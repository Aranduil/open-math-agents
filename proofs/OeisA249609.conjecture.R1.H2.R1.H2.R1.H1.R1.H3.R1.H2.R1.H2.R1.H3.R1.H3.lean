import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385936

/-!
# Even digit weight in column 23 for 117 residues of 3240 r + 2705

Write the falling factorial in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 23! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 2574 nonzero starting fractions
lie on 122 cycles. The kernel checks all 3671 segments in blocks of at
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
  | r :: rs, ws :: wss => checkRow23 orbs (3240 * r + 2705 - 90) ws && checkRows23 orbs rs wss
  | _, _ => false

private theorem checkRows23_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows23 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows23, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow23_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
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


private def cycle0 : Orbit := (23, 22, [
  (1,21,1), (2,19,0), (3,15,1), (4,7,0),
  (5,14,0), (6,5,1), (7,10,1), (8,20,1),
  (9,17,0), (10,11,1), (11,22,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle0 : {o : Orbit // OrbitValid o} :=
  ⟨cycle0, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle0_ok : OrbitValid cycle0 := checkedCycle0.property

private def cycle1 : Orbit := (7436429, 1537362, [
  (95,1633454,1), (360,3800623,0), (455,1310131,1), (720,3153977,0),
  (815,340162,0), (1080,1214039,1), (1175,4866684,1), (1440,2830654,0),
  (1535,3573392,0), (1800,244070,0), (1895,7129945,0), (2160,7357176,0),
  (2255,2926746,0), (2520,6387207,1), (2615,5190007,1), (2880,3477300,0),
  (2975,4543361,1), (3240,2184008,1), (3335,2603423,0), (3600,5740561,1),
  (3695,4220038,0), (3960,1537362,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (231905038365, 200181846493, [
  (49055,169320151724,0), (83160,200181846493,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property

private def cycle3 : Orbit := (231905038365, 153434190538, [
  (79295,68491874174,0), (83160,153434190538,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle3 : {o : Orbit // OrbitValid o} :=
  ⟨cycle3, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle3_ok : OrbitValid cycle3 := checkedCycle3.property

private def cycle4 : Orbit := (231905038365, 76438051318, [
  (26375,159237323969,0), (83160,76438051318,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle4 : {o : Orbit // OrbitValid o} :=
  ⟨cycle4, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle4_ok : OrbitValid cycle4 := checkedCycle4.property

private def cycle5 : Orbit := (231905038365, 140601500668, [
  (56615,7994907644,1), (83160,140601500668,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle5 : {o : Orbit // OrbitValid o} :=
  ⟨cycle5, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle5_ok : OrbitValid cycle5 := checkedCycle5.property

private def cycle6 : Orbit := (231905038365, 164433638998, [
  (3695,28160563154,0), (83160,164433638998,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle6 : {o : Orbit // OrbitValid o} :=
  ⟨cycle6, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle6_ok : OrbitValid cycle6 := checkedCycle6.property

private def cycle7 : Orbit := (231905038365, 199265225788, [
  (41495,58409046419,0), (83160,199265225788,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle7 : {o : Orbit // OrbitValid o} :=
  ⟨cycle7, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle7_ok : OrbitValid cycle7 := checkedCycle7.property

private def cycle8 : Orbit := (231905038365, 145184604193, [
  (11255,128988840704,0), (83160,145184604193,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle8 : {o : Orbit // OrbitValid o} :=
  ⟨cycle8, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle8_ok : OrbitValid cycle8 := checkedCycle8.property

private def cycle9 : Orbit := (231905038365, 4941636328, [
  (18815,108823185194,1), (83160,4941636328,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle9 : {o : Orbit // OrbitValid o} :=
  ⟨cycle9, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle9_ok : OrbitValid cycle9 := checkedCycle9.property

private def cycle10 : Orbit := (231905038365, 192848880853, [
  (71735,98740357439,0), (83160,192848880853,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle10 : {o : Orbit // OrbitValid o} :=
  ⟨cycle10, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle10_ok : OrbitValid cycle10 := checkedCycle10.property

private def cycle11 : Orbit := (231905038365, 70938327088, [
  (64175,179402979479,0), (83160,70938327088,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle11 : {o : Orbit // OrbitValid o} :=
  ⟨cycle11, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle11_ok : OrbitValid cycle11 := checkedCycle11.property

private def cycle12 : Orbit := (231905038365, 67271844268, [
  (33935,149154496214,1), (83160,67271844268,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle12 : {o : Orbit // OrbitValid o} :=
  ⟨cycle12, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle12_ok : OrbitValid cycle12 := checkedCycle12.property

private def cycle13 : Orbit := (4958150707125, 4446801924962, [
  (1746360,2904266149412,1), (1878575,790321314166,0), (2710175,3492382281541,0), (5239080,4777345305437,1),
  (8149680,2206452346187,1), (8323475,659153306041,0), (9238235,2143975158016,1), (10187100,406827274712,0),
  (13097700,2794085022587,1), (14976275,2443038216541,1), (18336780,3124628403062,0), (21421175,2311870208416,0),
  (23125955,2149221878341,1), (24331775,4331857533541,0), (25828655,2254156284841,0), (27941760,4556983051787,1),
  (28739255,4274143609966,0), (29570855,2018053870216,0), (31691435,727360670266,1), (32481455,4038041195341,0),
  (32647775,1603562964541,0), (34345080,3859169248562,1), (35184155,4142975601841,0), (35433635,491258255641,0),
  (36382500,2059544177087,1), (38261075,3728484696166,0), (39293100,4446801924962,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle13 : {o : Orbit // OrbitValid o} :=
  ⟨cycle13, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle13_ok : OrbitValid cycle13 := checkedCycle13.property

private def cycle14 : Orbit := (4958150707125, 1759050194837, [
  (411935,3939473362516,1), (1201955,2292003180466,0), (2407775,4474638835666,0), (2910600,4146307942712,0),
  (4656960,2603772167162,1), (5110475,4579573242166,0), (8852675,4343470827541,1), (13509635,634039557766,1),
  (13634375,3766331591791,1), (15505475,1169205030916,1), (16008300,2493591040337,0), (17754660,951055264787,1),
  (21118775,3294126762541,0), (21950375,1038037022791,1), (22989875,697000201666,0), (24157980,253241461562,0),
  (24736235,4883883021016,1), (26195400,3411767097212,0), (27397355,639286278091,1), (27563675,3162958754416,0),
  (29106000,840874137962,0), (35962835,4175575777141,1), (36087575,2349717104041,0), (37255680,3558675266312,1),
  (39293100,1759050194837,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle14 : {o : Orbit // OrbitValid o} :=
  ⟨cycle14, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle14_ok : OrbitValid cycle14 := checkedCycle14.property

private def cycle15 : Orbit := (4958150707125, 2523640438562, [
  (2910600,4910898186437,0), (4948020,3111273114962,1), (5639675,1903079716,0), (9381875,4723951372216,0),
  (9548195,2289473141416,1), (13097700,870923536187,0), (13955675,2231759217841,1), (16008300,3258181284062,1),
  (17697875,1995656803216,1), (18903695,4178292458416,1), (20956320,3845813960462,0), (21440075,1759554388591,0),
  (24516995,1345063482916,0), (25431755,2829885334891,1), (26195400,4176357340937,0), (29106000,1605464381687,1),
  (31143420,4763990017337,0), (34537775,3412271290966,0), (35577275,3071234469841,1), (35800380,650561282537,0),
  (38654195,2656743564166,1), (39293100,2523640438562,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle15 : {o : Orbit // OrbitValid o} :=
  ⟨cycle15, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle15_ok : OrbitValid cycle15 := checkedCycle15.property

private def cycle16 : Orbit := (4958150707125, 4610404204187, [
  (12780095,4944977242666,0), (18045720,3545319978212,1), (19058675,2290136758216,1), (22010855,3701504525641,0),
  (30285275,1581829514341,0), (32889780,350067300287,1), (36382500,2223146456312,1), (36730175,1450661506216,1),
  (39293100,4610404204187,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle16 : {o : Orbit // OrbitValid o} :=
  ⟨cycle16, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle16_ok : OrbitValid cycle16 := checkedCycle16.property

private def cycle17 : Orbit := (4958150707125, 1922652474062, [
  (1043195,2564770423291,1), (4948020,2510285150462,1), (6656495,4689692154916,0), (7695995,4348655333791,0),
  (7858620,4897542898337,0), (9604980,3355007122787,0), (16008300,2657193319562,0), (16677275,1798749255841,1),
  (29106000,1004476417187,1), (30814475,3110429337091,0), (31143420,4163002052837,0), (34556675,2874326922466,0),
  (36594095,2800872837916,0), (37508855,4285694689891,0), (39130475,382134768091,0), (39293100,1922652474062,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle17 : {o : Orbit // OrbitValid o} :=
  ⟨cycle17, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle17_ok : OrbitValid cycle17 := checkedCycle17.property

private def cycle18 : Orbit := (4958150707125, 3805748096162, [
  (2328395,3958718249716,0), (3159995,1702628509966,1), (3492720,720676545062,0), (6902195,1466526095341,1),
  (9022775,175832895391,1), (11351340,3695566969337,1), (13721315,815932775041,1), (16590420,4026110349812,0),
  (19501020,1455217390562,1), (24449040,2042850066962,0), (24781595,2542103761966,0), (25987415,4724739417166,1),
  (27858515,2127612856291,1), (29729615,4488637002541,1), (30561215,2232547262791,0), (34636140,2961026123837,0),
  (37546740,390133164587,0), (39293100,3805748096162,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle18 : {o : Orbit // OrbitValid o} :=
  ⟨cycle18, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle18_ok : OrbitValid cycle18 := checkedCycle18.property

private def cycle19 : Orbit := (4958150707125, 3408428275187, [
  (3254495,3083221048291,1), (4948020,3996060951587,0), (6694380,2453525176037,0), (9533075,428380563841,0),
  (10614155,4436874892141,0), (15135120,4914237008462,0), (26195400,102994470437,0), (28244075,4206019197841,0),
  (28410395,1771540967041,0), (33067355,3020260404391,0), (34023695,3896462698666,1), (39293100,3408428275187,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle19 : {o : Orbit // OrbitValid o} :=
  ⟨cycle19, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle19_ok : OrbitValid cycle19 := checkedCycle19.property

private def cycle20 : Orbit := (4958150707125, 4012755061712, [
  (517775,2723416314541,0), (3303635,1611111605641,1), (4259975,2487313899916,1), (5964755,2324665569841,0),
  (14280755,4554521707966,0), (14654975,4035096395791,1), (17754660,3204760131662,1), (19894055,1721292732466,1),
  (20268275,1201867420291,0), (22970975,1306801826791,0), (24157980,2506946328437,1), (26195400,707321256962,1),
  (27627935,2555521264141,1), (29106000,3094579004837,1), (30852360,1552043229287,0), (34345080,3425122385312,0),
  (39293100,4012755061712,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle20 : {o : Orbit // OrbitValid o} :=
  ⟨cycle20, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle20_ok : OrbitValid cycle20 := checkedCycle20.property

private def cycle21 : Orbit := (4958150707125, 89639182337, [
  (13097700,3395072987087,0), (14844060,1852537211537,1), (15996875,3071089303666,1), (17743235,2299821415891,0),
  (21247380,1154723408312,0), (25352375,1757913541,1), (27223475,2362782059791,0), (31434480,2072899465187,0),
  (31797275,4828740612541,0), (34333655,2410002542716,1), (36382500,2660532141587,0), (37244255,4429989867841,1),
  (39293100,89639182337,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle21 : {o : Orbit // OrbitValid o} :=
  ⟨cycle21, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle21_ok : OrbitValid cycle21 := checkedCycle21.property

private def cycle22 : Orbit := (4958150707125, 1101302255912, [
  (3492720,2974381411937,1), (10043375,1738028318641,0), (10833395,90558136591,1), (11664995,2792619103966,0),
  (13097700,4406736060662,0), (13536095,195492543091,0), (18484115,2142025783666,0), (21538440,1909297185962,1),
  (23141075,3390745221016,0), (25136915,3925910694166,1), (26883275,3154642806391,1), (29688120,4627098314312,1),
  (32598720,2056205355062,1), (34367675,2682437977141,0), (35989295,3737028762466,0), (37546740,2643838031462,1),
  (39293100,1101302255912,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle22 : {o : Orbit // OrbitValid o} :=
  ⟨cycle22, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle22_ok : OrbitValid cycle22 := checkedCycle22.property

private def cycle23 : Orbit := (4958150707125, 557074265837, [
  (1863455,1571978952466,1), (2237675,1052553640291,1), (2910600,2944332013712,1), (4656960,1401796238162,0),
  (5979875,816451225666,1), (8149680,3274875394187,0), (10387355,758737302091,1), (11060280,703982434937,0),
  (12424775,685283217541,0), (13097700,3862508070587,0), (15210635,4531129215766,0), (15335375,2705270542666,1),
  (16000655,2883659033716,1), (16008300,1291615111337,0), (16166975,449180802916,1), (16832255,627569293966,1),
  (19909175,213078388291,1), (23485055,2411454204466,1), (25522475,2338000119916,0), (26195400,2209791168212,0),
  (29106000,4597048916087,0), (34345080,4927592296562,0), (37255680,2356699337312,1), (38620175,3990717022291,0),
  (39293100,557074265837,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle23 : {o : Orbit // OrbitValid o} :=
  ⟨cycle23, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle23_ok : OrbitValid cycle23 := checkedCycle23.property

private def cycle24 : Orbit := (14874452121375, 12197967594997, [
  (1878575,1587506565296,1), (13721400,2360366985622,1), (16839900,14322889326622,0), (19085220,11631321799897,0),
  (19342175,9300185443046,0), (23201640,4217705980672,0), (30693515,12825981501446,0), (31566695,2799498960371,0),
  (33430320,10136006507272,1), (36174600,5193595961122,0), (39293100,2281666180747,0), (41538420,14464550775397,0),
  (47401200,6610210448872,1), (49030295,10512177838121,1), (55883520,12969235482772,1), (62494740,9175856687797,0),
  (69854400,9443439424372,0), (69986615,7867830794321,1), (79334640,11300778419422,1), (80464775,6545657272421,1),
  (86694300,11568361155997,0), (88323395,5554027130996,0), (89563320,2344626824647,1), (97928375,14258336150171,0),
  (103284720,7381478336647,1), (110152895,7757649667496,0), (117879300,12197967594997,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle24 : {o : Orbit // OrbitValid o} :=
  ⟨cycle24, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle24_ok : OrbitValid cycle24 := checkedCycle24.property

private def cycle25 : Orbit := (14874452121375, 9863384430622, [
  (4486775,10602326032796,0), (16839900,11988306162247,0), (21950375,3440552789171,0), (30935520,4181186318647,0),
  (31185000,10492990869622,1), (33301715,6966348847571,1), (33679800,14113227893872,0), (34174895,11814318427871,0),
  (37546740,387807523672,0), (43779875,5644175325671,1), (54386640,2512729255297,1), (61243475,13356854203421,1),
  (70228620,9139337025772,1), (70478100,576689455372,1), (72594815,2008198140446,1), (73467995,6856167720746,1),
  (76091400,1284996699247,1), (78586200,4905233723497,0), (83072975,686024618546,0), (98544600,4118225674747,1),
  (104157900,4826532918622,1), (104906340,8887494450172,0), (115384500,6243147406372,1), (116132940,10304108937922,0),
  (117879300,9863384430622,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle25 : {o : Orbit // OrbitValid o} :=
  ⟨cycle25, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle25_ok : OrbitValid cycle25 := checkedCycle25.property

private def cycle26 : Orbit := (14874452121375, 6465998223022, [
  (249480,12777802773997,1), (4849655,2539070842421,0), (8981280,10574180237497,1), (11476080,14194417261747,1),
  (16839900,8590919954647,0), (17074175,10912836481121,1), (26569620,1885611379297,0), (26679155,4742693378921,1),
  (34537775,3751063237496,1), (53638200,9928833637522,1), (55494095,1106716193696,0), (56367275,5954685773996,0),
  (72972900,799540272022,1), (73830875,13667364651746,0), (76091400,12762062613022,1), (78586200,1507847515897,1),
  (83435855,7497221549546,0), (95660375,996535066871,1), (95675580,9944573798497,1), (113123975,8709213944621,1),
  (115384500,2845761198772,1), (117879300,6465998223022,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle26 : {o : Orbit // OrbitValid o} :=
  ⟨cycle26, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle26_ok : OrbitValid cycle26 := checkedCycle26.property

private def cycle27 : Orbit := (14874452121375, 11611413295897, [
  (58351775,10011354534371,1), (67359600,5236648101022,0), (67956755,3841211432171,1), (73222380,12256759895872,0),
  (75815375,2849581290746,0), (96771695,205234246946,1), (107650620,5693112769297,1), (114760800,14523343076272,1),
  (117879300,11611413295897,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle27 : {o : Orbit // OrbitValid o} :=
  ⟨cycle27, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle27_ok : OrbitValid cycle27 := checkedCycle27.property

private def cycle28 : Orbit := (14874452121375, 9923545441147, [
  (9442355,736106948921,0), (17089380,3485819602372,0), (32182920,6051465841297,1), (39130475,1948099343996,0),
  (42411600,11969766367897,1), (60959975,4151721880496,0), (70727580,6948655016872,1), (78835680,11277199284997,1),
  (88028555,5694257656046,1), (98544600,4178386685272,0), (99379895,9220053714446,0), (100253075,14068023294746,1),
  (101039400,7798623709522,0), (109858055,7897880192546,1), (112515480,652590626872,1), (117879300,9923545441147,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle28 : {o : Orbit // OrbitValid o} :=
  ⟨cycle28, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle28_ok : OrbitValid cycle28 := checkedCycle28.property

private def cycle29 : Orbit := (14874452121375, 13921235258422, [
  (1746360,13480510751122,0), (9022775,10572276634571,1), (9895955,545794093496,0), (16091460,11985195458497,1),
  (18586260,730980361372,1), (19500935,9250103112671,1), (23950080,10001935175647,0), (27359555,8258472971246,0),
  (36964535,2088329869046,1), (44157960,652279556497,0), (58794035,4291952405546,0), (66361680,12048156102397,0),
  (80083080,2210555493022,0), (83201580,14173077834022,1), (98087135,14208253819796,0), (105904260,8443659239122,1),
  (105945755,13216623678371,0), (117879300,13921235258422,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle29 : {o : Orbit // OrbitValid o} :=
  ⟨cycle29, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle29_ok : OrbitValid cycle29 := checkedCycle29.property

private def cycle30 : Orbit := (14874452121375, 4298770920397, [
  (249480,10610575471372,0), (2744280,14230812495622,1), (27370895,6515607874196,1), (28244075,11363577454496,0),
  (36424080,3606203837497,1), (37849055,5193434352296,1), (44906400,9965228871397,0), (62744220,7588464564172,0),
  (67537175,6405426747371,1), (79584120,9713386295797,1), (94605755,7947962522921,0), (117879300,4298770920397,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle30 : {o : Orbit // OrbitValid o} :=
  ⟨cycle30, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle30_ok : OrbitValid cycle30 := checkedCycle30.property

private def cycle31 : Orbit := (14874452121375, 7637675897497, [
  (14095620,14705008175272,1), (14345100,6142360604872,1), (22970975,5243516682671,1), (33430320,5575714809772,1),
  (34322315,8769312741071,0), (44906400,13304133848497,0), (52659095,6455509077746,1), (67110120,9825558273022,0),
  (73615415,3811162033946,0), (76839840,3120249697672,1), (84093575,2488988512046,0), (88066440,4536864185422,1),
  (98544600,1892517141622,0), (101039400,5512754165872,1), (101557175,10201667389796,0), (113781695,3700980907121,0),
  (117879300,7637675897497,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle31 : {o : Orbit // OrbitValid o} :=
  ⟨cycle31, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle31_ok : OrbitValid cycle31 := checkedCycle31.property

private def cycle32 : Orbit := (14874452121375, 8648032475497, [
  (15747395,14518764268121,1), (22453200,11481261450997,0), (25352375,8348621165921,1), (30311820,9498001168147,1),
  (42815975,1186847922296,1), (47401200,3060275329372,0), (51268140,4209307080547,0), (54167315,4712643980696,1),
  (64645475,3390470458796,1), (72504095,2398840317371,0), (78336720,12252529338772,0), (89812800,5106496256122,1),
  (117879300,8648032475497,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle32 : {o : Orbit // OrbitValid o} :=
  ⟨cycle32, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle32_ok : OrbitValid cycle32 := checkedCycle32.property

private def cycle33 : Orbit := (14874452121375, 4581658319422, [
  (10043375,12375240528071,0), (10916555,2348757986996,0), (28380155,10061436864746,1), (39293100,9539809026547,0),
  (57629880,4912201699897,1), (67673255,5103286157621,1), (71974980,3416886407272,1), (72224460,9728690958247,0),
  (74469780,7037123431522,0), (77278235,13807595176796,0), (80332560,14057235226372,0), (85696380,8453737919272,0),
  (88629575,2458939113821,0), (99107735,1136765591921,0), (101039400,2456736587797,0), (106652700,3165043831672,1),
  (117879300,4581658319422,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle33 : {o : Orbit // OrbitValid o} :=
  ⟨cycle33, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle33_ok : OrbitValid cycle33 := checkedCycle33.property

private def cycle34 : Orbit := (14874452121375, 13452514417372, [
  (2445575,2038247538671,0), (3118500,10540584636997,1), (19708920,6353701817647,0), (19909175,9750926416421,0),
  (32133695,3250239933746,1), (33679800,2827905759247,0), (41738675,11954548952921,0), (42411600,624283222747,1),
  (49597295,10962918811496,1), (53388720,10603545280897,0), (55883520,14223782305147,1), (56133000,5661134734747,0),
  (59002020,11311852524772,1), (59202275,4792775709296,0), (64864800,3457512198247,0), (67110120,765944671522,0),
  (71426795,13166541347996,1), (72972900,7786056466372,0), (81031775,6996398245796,1), (88890395,6004768104371,0),
  (98495375,14709077123546,0), (99293040,11768317193047,1), (109846715,3360421060571,0), (112266000,12744207173497,0),
  (117879300,13452514417372,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle34 : {o : Orbit // OrbitValid o} :=
  ⟨cycle34, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle34_ok : OrbitValid cycle34 := checkedCycle34.property

private def cycle35 : Orbit := (24350029028325, 23218667501182, [
  (132215,23315355943001,1), (249480,16261516350232,1), (498960,9304365199282,1), (748440,2347214048332,0),
  (1247400,12782940774757,1), (1496880,5825789623807,0), (1746360,23218667501182,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle35 : {o : Orbit // OrbitValid o} :=
  ⟨cycle35, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle35_ok : OrbitValid cycle35 := checkedCycle35.property

private def cycle36 : Orbit := (24350029028325, 19726342615132, [
  (249480,12769191464182,1), (498960,5812040313232,1), (748440,23204918190607,1), (994055,22641639724826,1),
  (997920,16247767039657,1), (1247400,9290615888707,0), (1496880,2333464737757,1), (1746360,19726342615132,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle36 : {o : Orbit // OrbitValid o} :=
  ⟨cycle36, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle36_ok : OrbitValid cycle36 := checkedCycle36.property

private def cycle37 : Orbit := (24350029028325, 12906684569932, [
  (249480,5949533418982,1), (498960,23342411296357,1), (997920,9428108994457,1), (1247400,2470957843507,1),
  (1356935,2911379049701,1), (1746360,12906684569932,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle37 : {o : Orbit // OrbitValid o} :=
  ⟨cycle37, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle37_ok : OrbitValid cycle37 := checkedCycle37.property

private def cycle38 : Orbit := (24350029028325, 18488904663382, [
  (249480,11531753512432,0), (721895,23411601117026,1), (748440,21967480238857,0), (997920,15010329087907,1),
  (1247400,8053177936957,1), (1746360,18488904663382,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle38 : {o : Orbit // OrbitValid o} :=
  ⟨cycle38, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle38_ok : OrbitValid cycle38 := checkedCycle38.property

private def cycle39 : Orbit := (24350029028325, 4409610634582, [
  (249480,21802488511957,0), (498960,14845337361007,0), (748440,7888186210057,1), (1496880,11366761785532,0),
  (1583735,18503097241751,1), (1746360,4409610634582,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle39 : {o : Orbit // OrbitValid o} :=
  ⟨cycle39, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle39_ok : OrbitValid cycle39 := checkedCycle39.property

private def cycle40 : Orbit := (24350029028325, 21293764020682, [
  (249480,14336612869732,0), (290975,9456050883401,0), (498960,7379461718782,1), (1247400,10858037294257,1),
  (1496880,3900886143307,1), (1746360,21293764020682,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle40 : {o : Orbit // OrbitValid o} :=
  ⟨cycle40, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle40_ok : OrbitValid cycle40 := checkedCycle40.property

private def cycle41 : Orbit := (24350029028325, 1494756792682, [
  (249480,18887634670057,0), (748440,4973332368157,0), (997920,22366210245532,0), (1175495,19658039330051,1),
  (1247400,15409059094582,1), (1496880,8451907943632,0), (1746360,1494756792682,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle41 : {o : Orbit // OrbitValid o} :=
  ⟨cycle41, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle41_ok : OrbitValid cycle41 := checkedCycle41.property

private def cycle42 : Orbit := (24350029028325, 4780842020107, [
  (249480,22173719897482,0), (268295,17636890675526,0), (748440,8259417595582,0), (997920,1302266444632,1),
  (1247400,18695144322007,1), (1496880,11737993171057,1), (1746360,4780842020107,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle42 : {o : Orbit // OrbitValid o} :=
  ⟨cycle42, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle42_ok : OrbitValid cycle42 := checkedCycle42.property

private def cycle43 : Orbit := (24350029028325, 7668197240857, [
  (249480,711046089907,1), (748440,11146772816332,1), (903335,9841031579501,0), (1496880,14625348391807,1),
  (1746360,7668197240857,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle43 : {o : Orbit // OrbitValid o} :=
  ⟨cycle43, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle43_ok : OrbitValid cycle43 := checkedCycle43.property

private def cycle44 : Orbit := (24350029028325, 24346110968332, [
  (249480,17388959817382,0), (997920,20867535392857,1), (1247400,13910384241907,0), (1311575,17155664805401,0),
  (1496880,6953233090957,1), (1746360,24346110968332,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle44 : {o : Orbit // OrbitValid o} :=
  ⟨cycle44, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle44_ok : OrbitValid cycle44 := checkedCycle44.property

private def cycle45 : Orbit := (24350029028325, 19973830205482, [
  (249480,13016679054532,1), (498960,6059527903582,0), (699215,10418502623651,0), (748440,23452405780957,1),
  (997920,16495254630007,0), (1496880,2580952328107,0), (1746360,19973830205482,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle45 : {o : Orbit // OrbitValid o} :=
  ⟨cycle45, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle45_ok : OrbitValid cycle45 := checkedCycle45.property


private def arc46_0 : List Point := [
  (378000,4480183918051,0), (631175,14982809777468,0), (1701000,18593965282426,1), (2218775,7675144527968,0),
  (2929500,19304242638676,0), (3919775,16013385929843,0), (4630500,13737638278051,1), (5103000,22550780452426,0),
  (5582975,14465603433968,1), (6811475,24260172641468,1), (8512475,9963378206468,0), (9022775,4380909256718,0),
  (9733500,5660695991176,0), (10251275,15253337313593,1), (11574275,20660777332343,1), (14976275,23325095094218,1),
  (15826775,11865262479218,1), (15951600,2473572619051,0), (16329600,14051093525926,1), (17652600,19542004095301,0),
  (17860500,21220954599301,0), (18491675,676683231218,1), (19190975,10032850590218,1), (19228775,16685297939843,0),
  (19334700,15390562560676,1), (20891975,15137515443968,0), (21043175,9411539361218,0), (21307775,8552881436093,1),
  (23814000,121051063051,1), (25685100,15231605599051,0), (26372975,7513699003343,1), (26410775,3387557859218,1),
  (28236600,6342769633426,0), (31260600,24590676281551,0), (31948475,20293506909593,1), (32099675,23190401621843,0),
  (32798975,21767980487093,0), (32942700,23672811295051,0), (33812100,17857558014676,0), (37195200,3828076721926,0),
  (37901975,11213362663343,1), (37939775,17865810012968,1), (38650500,15580730249926,1), (40351500,24026290931176,0),
  (43375500,20717020591801,1), (43382975,355969674593,1), (43420775,10241993572343,0), (44271275,13872184848593,0)
]

set_option maxRecDepth 4096 in
private def checkedArc46_0 : {xs : List Point // Path 24790753535625 (0,7992686902426,0) xs} :=
  ⟨arc46_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc46_0_ok : Path 24790753535625 (0,7992686902426,0) arc46_0 := checkedArc46_0.property

private def arc46_1 : List Point := [
  (44743775,5948703946718,1), (47420100,6738347460301,0), (49336475,16066578963968,1), (50349600,14816326648426,1),
  (51547775,10199480621093,0), (51672600,1983636778426,1), (52504200,8699438794426,1), (52738475,13341602478968,0),
  (52776275,23227626376718,1), (53581500,8874571415551,0), (55282500,1152249356176,0), (56764175,18524345996843,0),
  (57463475,18179783711468,0), (57501275,17287219115468,0), (57626100,23998087217176,1), (58684500,4031205676801,0),
  (61614000,21809914509301,0), (62944475,3010955325218,1), (63315000,21632604395551,1), (63832775,5748582005468,0),
  (65495975,4200799509593,1), (65658600,11064817925926,0), (66112200,21293122926301,0), (66119675,6719225265593,1),
  (67813200,7103647770676,1), (68519975,3934315888343,0), (68663700,10248569261926,0), (68897975,23033000012093,0),
  (70591500,6023611428676,0), (70598975,20592652920218,0), (73143000,21925528998676,1), (73622975,13859016202718,0),
  (73993500,3513273502426,0), (74889275,11982432320468,1), (75361775,20226834159218,0), (75739775,6989752801718,0),
  (78869700,12418285127551,0), (79141775,4264776316718,0), (79720200,4784618125051,0), (79739100,5525172997801,1),
  (80464775,15061510582343,0), (81693275,16233208994843,1), (82127975,13513728086468,0), (82271700,17452959146926,1),
  (82505975,11055235222718,1), (82668600,15758869884676,0), (82876500,17437820388676,0), (83016275,3317048574218,0)
]

set_option maxRecDepth 4096 in
private def checkedArc46_1 : {xs : List Point // Path 24790753535625 (44271275,13872184848593,0) xs} :=
  ⟨arc46_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc46_1_ok : Path 24790753535625 (44271275,13872184848593,0) arc46_1 := checkedArc46_1.property

private def arc46_2 : List Point := [
  (83141100,3014835071551,1), (85529975,7555175053343,1), (86070600,8937096560926,0), (86380475,6873930932093,0),
  (86758475,18427603110218,1), (87129000,5138097761176,0), (87646775,23320947489218,0), (88622100,22683296432176,1),
  (89680500,560697193051,0), (89933675,24291590749343,1), (91483475,1708607355218,1), (92749775,8454894267968,0),
  (93184475,19747578401468,0), (93347100,18118857129676,1), (96276600,4639659330301,1), (97002275,11515826757968,1),
  (97335000,22397837518051,0), (99988475,23998355075843,1), (100366475,5371979471468,0), (100737000,1563899152426,1),
  (103390475,2949778151468,1), (104989500,12977071211176,1), (105129275,1772584162343,1), (105254100,8254815538426,0),
  (105462000,9933766042426,0), (105507275,1469808997343,0), (107163000,3289302832426,1), (109034100,18399857368426,0),
  (109343975,12193234344593,0), (109381775,17767822844843,0), (109487700,9226703080051,1), (110943000,20979356608051,0),
  (112058100,20479881275926,1), (112266000,22158831779926,0), (114137100,12478632780301,1), (116896500,3113029619926,0),
  (117149675,15426085061843,1), (118389600,19580369441551,1), (121394700,14452685380051,0), (122139275,10782737574218,0),
  (122850000,1414585372426,1), (123322500,9149868697426,0), (124343100,8181195549676,0), (125023500,13283993981176,1),
  (127355675,1861861359968,0), (128803500,5105435371801,0), (129056675,22056550104968,0), (129068100,2538897397801,0)
]

set_option maxRecDepth 4096 in
private def checkedArc46_2 : {xs : List Point // Path 24790753535625 (83016275,3317048574218,0) xs} :=
  ⟨arc46_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc46_2_ok : Path 24790753535625 (83016275,3317048574218,0) arc46_2 := checkedArc46_2.property

private def arc46_3 : List Point := [
  (129654000,23340380754301,1), (130977000,24519855926176,1), (131147100,19328402437801,1), (131834975,9268135918343,0),
  (132451200,24078758134426,0), (132848100,14839656926551,1), (134046275,17413202617343,1), (135274775,7806312536093,1),
  (135399600,3795103262176,1), (135853200,11867690563801,0), (136597775,18603046801718,1), (138412175,10251429373718,1),
  (138676775,10470630297968,0), (139489475,18226962718343,0), (139961975,10303481816468,0), (140124600,24021417495301,0),
  (140339975,8922847802093,1), (140850275,11963249647343,0), (141228275,23516921825468,0), (141806700,468516671926,1),
  (142033500,11510892843676,0), (142411500,17699119503676,1), (143779775,2071730172968,1), (145208700,13048202636926,1),
  (145216175,4801476403718,0), (146664000,10102629301,0), (147514500,7466459518051,1), (148032275,23456263102343,0),
  (148504775,19844217597968,0), (148837500,12957370087426,0), (149695475,21908480606468,0), (150311700,7126978048801,1),
  (150538500,21402930768676,1), (150583775,11711801094218,1), (150916500,4956121591801,0), (154798475,13509580481468,1),
  (156272675,9957467869343,0), (156284100,20181253715926,1), (157123175,11431941446843,0), (157860275,8039096866718,0),
  (159939275,24697433898593,0), (161122500,20060143649926,1), (161375675,5870003141843,1), (161640275,5011345216718,1),
  (165042275,5519945279843,0), (165892775,9150136556093,0), (166327475,6430655647718,0), (166868100,1592725007176,0)
]

set_option maxRecDepth 4096 in
private def checkedArc46_3 : {xs : List Point // Path 24790753535625 (129068100,2538897397801,0) xs} :=
  ⟨arc46_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc46_3_ok : Path 24790753535625 (129068100,2538897397801,0) arc46_3 := checkedArc46_3.property

private def arc46_4 : List Point := [
  (169767275,24370291554218,1), (170478000,21240655723051,0), (170995775,17996978021093,0), (172280975,16751970690218,1),
  (172443600,9873936840301,1), (173282675,18967621281218,1), (174832475,3929649832718,1), (175845600,8441457763426,0),
  (176684675,19476221344343,0), (176904000,16498906306801,1), (177527700,21535757818801,0), (177924600,440209267801,0),
  (178132500,2119159771801,0), (178605000,153713452426,0), (180306000,19377862627426,1), (180937175,2057835696218,0),
  (182638175,7162500549968,0), (182649600,18510805802176,0), (182902775,24627443064218,0), (183500100,11954997649051,1),
  (184225775,22489871137343,1), (186032700,16337771852551,0), (186259500,17679418379926,1), (186266975,8782866133343,0),
  (186429600,15721541439676,0), (186883200,22716269891926,0), (187155275,19065504759218,0), (187627775,2519153062343,0),
  (188338500,9678169884301,0), (188591675,15328097893718,1), (189189000,23601679869301,0), (189453600,18879424196551,0),
  (190304100,19868627989051,0), (191135700,1793676469426,1), (192692975,1479970629593,1), (193233600,4233712490926,0),
  (194292000,13369019883676,0), (194545175,13792965593093,1), (194556600,10802481909676,0), (194809775,14012166517343,1),
  (195622475,21768498937718,1), (196465500,7992686902426,0)
]

set_option maxRecDepth 4096 in
private def checkedArc46_4 : {xs : List Point // Path 24790753535625 (166868100,1592725007176,0) xs} :=
  ⟨arc46_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc46_4_ok : Path 24790753535625 (166868100,1592725007176,0) arc46_4 := checkedArc46_4.property

private def cycle46 : Orbit := (24790753535625, 7992686902426, (arc46_0 ++ (arc46_1 ++ (arc46_2 ++ (arc46_3 ++ arc46_4)))))

set_option maxRecDepth 4096 in
private lemma cycle46_ok : OrbitValid cycle46 :=
  ⟨by decide, by decide, (joinPath arc46_0_ok (joinPath arc46_1_ok (joinPath arc46_2_ok (joinPath arc46_3_ok arc46_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle47 : Orbit := (193367877577875, 164313705517649, [
  (1871100,161244374127524,1), (1878575,12524814112882,1), (3001235,69614377969207,0), (3367980,120115333499849,1),
  (10859855,82505569807732,1), (18336780,95560682378849,0), (18711000,133620391616399,1), (29945075,86188767475882,1),
  (37047780,64867368477599,1), (50152955,146961529000357,1), (52390800,78372426594149,0), (52398275,67772779135132,0),
  (61379555,137753534829982,0), (68856480,12688734845474,0), (69238175,150644726668507,1), (70360835,14366412946957,1),
  (79708860,149580914845049,1), (80464775,141436732498132,1), (84199500,26193792962024,0), (86070600,23124461571899,0),
  (87567480,175363298522099,0), (100672655,8841616444732,0), (102536280,150808647401099,0), (102917975,123020744157382,1),
  (111899255,193001499852232,0), (113388660,94332949822799,1), (117512555,91713563978107,0), (117879300,164313705517649,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle47 : {o : Orbit // OrbitValid o} :=
  ⟨cycle47, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle47_ok : OrbitValid cycle47 := checkedCycle47.property

private def cycle48 : Orbit := (193367877577875, 5982306416774, [
  (10478160,104814777178799,0), (10723775,125204458189882,1), (31808700,147171550362524,1), (33305580,106042509734849,1),
  (36544955,84689283840232,1), (45526235,154670039535082,0), (48648600,119547567851399,1), (50519700,116478236461274,0),
  (55630175,88372481508382,0), (61243475,180452423212132,0), (72470075,171244429041757,0), (78083375,69956493167632,1),
  (79206035,127046057023957,0), (82328400,64299602829149,0), (84199500,61230271439024,0), (89309975,60748498997257,0),
  (94677660,160062742201049,1), (99168300,36675620318024,1), (106149875,143620446530632,1), (111517560,132438759689924,1),
  (112885835,99422074512832,0), (117879300,5982306416774,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle48 : {o : Orbit // OrbitValid o} :=
  ⟨cycle48, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle48_ok : OrbitValid cycle48 := checkedCycle48.property

private def cycle49 : Orbit := (193367877577875, 135073774622474, [
  (13471920,151648164129149,0), (14968800,110519123501474,1), (19943195,102166275147007,0), (28924475,172147030841857,0),
  (31169795,92958280976632,0), (32182920,120954850227899,1), (34537775,70859094967732,0), (36783095,185038222680382,0),
  (48648600,55271158479224,0), (50519700,52201827089099,1), (51377675,153731042501107,1), (59500980,192163338478799,1),
  (65862720,65706885205649,1), (70462895,157414240169257,1), (82702620,38082902694524,0), (84199500,190321739644724,1),
  (88425455,104007873981082,1), (96284075,116899065819607,1), (101897375,15611129945482,1), (117879300,135073774622474,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle49 : {o : Orbit // OrbitValid o} :=
  ⟨cycle49, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle49_ok : OrbitValid cycle49 := checkedCycle49.property

private def cycle50 : Orbit := (193367877577875, 101784267371474, [
  (1871100,98714935981349,1), (10852380,45308569793174,1), (58351775,170727616720732,1), (80804975,152311628379982,1),
  (92031575,143103634209607,1), (101039400,129408249882599,1), (111116795,146786831877757,0), (116382420,142913307999149,0),
  (117852755,102588459859957,0), (117879300,101784267371474,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle50 : {o : Orbit // OrbitValid o} :=
  ⟨cycle50, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle50_ok : OrbitValid cycle50 := checkedCycle50.property

private def cycle51 : Orbit := (193367877577875, 44340456572099, [
  (8981280,184301967961799,1), (16677275,60013315272982,1), (24535895,72904507111507,1), (32182920,30221532177524,1),
  (33679800,182460369127724,0), (39130475,41597326932232,1), (47151720,5666881056524,1), (65862720,168341444733149,1),
  (75055595,128152472133757,1), (76178255,185242035990082,0), (82328400,102657752984474,1), (84036875,4765350250732,1),
  (86282195,118944477963382,1), (89650175,96845291954482,1), (91895495,17656542089257,1), (116008200,47409787962224,0),
  (116382420,85469497199774,1), (117879300,44340456572099,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle51 : {o : Orbit // OrbitValid o} :=
  ⟨cycle51, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle51_ok : OrbitValid cycle51 := checkedCycle51.property

private def cycle52 : Orbit := (193367877577875, 47273912422424, [
  (2286815,84441796249882,1), (4490640,117254668117274,0), (9022775,40243424232082,1), (16881395,53134616070607,1),
  (21330540,89630685606149,1), (24740015,66025807909132,0), (39334595,34718627729857,0), (39667320,20877662467349,0),
  (41538420,17808331077224,1), (52806515,139689761272132,1), (73347120,158997575022974,1), (73721340,3689406682649,1),
  (75218220,155928243632849,1), (84240995,191254528626232,1), (86486315,112065778761007,0), (92099615,10777842886882,0),
  (105530040,144878650628399,1), (106694195,172838540285482,1), (107401140,141809319238274,0), (117879300,47273912422424,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle52 : {o : Orbit // OrbitValid o} :=
  ⟨cycle52, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle52_ok : OrbitValid cycle52 := checkedCycle52.property

private def cycle53 : Orbit := (193367877577875, 63241714697849, [
  (8036195,180343237510507,1), (17214120,73677441424274,0), (25998755,126936871322332,1), (27692280,172509912186299,1),
  (50697275,29332133116357,0), (61372080,117261947164049,1), (65862720,187242702858899,0), (67359600,146113662231224,1),
  (67537175,112204080649732,0), (67733820,184173371468774,1), (93358355,71688906300082,0), (103462295,5391348273382,1),
  (109075595,97471289977132,1), (117879300,63241714697849,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle53 : {o : Orbit // OrbitValid o} :=
  ⟨cycle53, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle53_ok : OrbitValid cycle53 := checkedCycle53.property

private def cycle54 : Orbit := (193367877577875, 72694770109649, [
  (3885755,188015352811357,0), (6131075,108826602946132,0), (7253735,165916166802457,0), (10478160,171527240871674,0),
  (14968800,48140118988649,1), (20725655,77519422766857,1), (22970975,191698550479507,1), (27318060,143903258360549,0),
  (33679800,17446805087399,1), (35176680,169685642037599,1), (48792155,151183376129857,1), (66985380,117507008405474,0),
  (67359600,155566717643024,0), (67877375,154866573798007,0), (73490675,53578637923882,1), (82328400,131012066522024,0),
  (84717275,44370643753507,1), (91453235,172271735707,0), (102536280,59189711993099,1), (117879300,72694770109649,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle54 : {o : Orbit // OrbitValid o} :=
  ⟨cycle54, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle54_ok : OrbitValid cycle54 := checkedCycle54.property

private def cycle55 : Orbit := (193367877577875, 160164648855899, [
  (14125775,182308580139757,0), (16839900,132540666344774,0), (18711000,129471334954649,1), (25352375,173100585969382,1),
  (28720355,151001399960482,0), (33679800,104916683833649,0), (52016580,36163660694849,0), (75872075,34980673413757,1),
  (96548760,117807875672174,1), (99447935,73654248929332,1), (104407380,143590259349224,1), (107306555,86545440767857,1),
  (109551875,7356690902632,1), (117879300,160164648855899,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle55 : {o : Orbit // OrbitValid o} :=
  ⟨cycle55, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle55_ok : OrbitValid cycle55 := checkedCycle55.property

private def cycle56 : Orbit := (193367877577875, 80357180014799, [
  (4430075,82716662164207,0), (7858620,106139563691849,1), (17901995,187687795706482,0), (21269975,165588609697582,0),
  (22827420,81584912570849,1), (33679800,25109214992549,1), (51581795,160063813195357,0), (79648295,40359888980482,0),
  (85261595,132439830684232,1), (88629575,110340644675332,1), (88690140,12218023154024,1), (92058120,161387528714099,1),
  (101039400,107981162525924,1), (104346815,136123028352382,0), (107401140,174892586830649,1), (108898020,133763546202974,0),
  (115573415,126915034182007,0), (117879300,80357180014799,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle56 : {o : Orbit // OrbitValid o} :=
  ⟨cycle56, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle56_ok : OrbitValid cycle56 := checkedCycle56.property

private def cycle57 : Orbit := (193367877577875, 74332555634024, [
  (16465680,8648863885349,1), (17663855,52188339989857,0), (18336780,5579532495224,1), (19909175,166367467702507,1),
  (28890455,42980345819482,0), (31808700,22153922001899,1), (35176680,171323427561974,0), (36749075,55871537658007,0),
  (44157960,117917061373799,1), (45730355,125852293352857,0), (47975675,46663543487632,1), (50519700,184828485678524,0),
  (51343655,24564357478732,0), (54711635,2465171469832,1), (66985380,119144793929849,0), (84199500,129580520656274,1),
  (87268775,111119502680257,0), (115335275,184783456043257,1), (116008200,77401887024149,1), (117879300,74332555634024,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle57 : {o : Orbit // OrbitValid o} :=
  ⟨cycle57, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle57_ok : OrbitValid cycle57 := checkedCycle57.property


private def arc58_0 : List Point := [
  (61753775,103313308290202,1), (63624875,53259596389702,1), (80464775,49009752926452,1), (243250475,156672453995452,0),
  (392931000,195141899365139,1), (400422875,191379508945327,1), (482751275,220184003529577,1), (587532875,94577518949077,0),
  (589396500,170351145829514,1), (669861275,123382013533327,0)
]

set_option maxRecDepth 4096 in
private def checkedArc58_0 : {xs : List Point // Path 223116781820625 (0,21606624615764,0) xs} :=
  ⟨arc58_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc58_0_ok : Path 223116781820625 (0,21606624615764,0) arc58_0 := checkedArc58_0.property

private def arc58_1 : List Point := [
  (924330875,9580649684077,1), (987948275,92688699632077,0), (1072147775,71439482315827,0), (1324746275,7691830367077,0),
  (1326617375,180754900287202,1), (1375258500,71188131687014,0), (1422043475,82300193388577,1), (1429527875,105202127607202,0)
]

set_option maxRecDepth 4096 in
private def checkedArc58_1 : {xs : List Point // Path 223116781820625 (669861275,123382013533327,0) xs} :=
  ⟨arc58_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc58_1_ok : Path 223116781820625 (669861275,123382013533327,0) arc58_1 := checkedArc58_1.property

private def arc58_2 : List Point := [
  (1596055775,112757404875202,0), (1758841475,220420105944202,1), (1768189500,21606624615764,0)
]

set_option maxRecDepth 4096 in
private def checkedArc58_2 : {xs : List Point // Path 223116781820625 (1429527875,105202127607202,0) xs} :=
  ⟨arc58_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc58_2_ok : Path 223116781820625 (1429527875,105202127607202,0) arc58_2 := checkedArc58_2.property

private def cycle58 : Orbit := (223116781820625, 21606624615764, (arc58_0 ++ (arc58_1 ++ arc58_2)))

set_option maxRecDepth 4096 in
private lemma cycle58_ok : OrbitValid cycle58 :=
  ⟨by decide, by decide, (joinPath arc58_0_ok (joinPath arc58_1_ok arc58_2_ok rfl) rfl), by decide +kernel⟩


private def arc59_0 : List Point := [
  (179122775,50274254000827,0), (192220475,146131834338577,0), (199704875,169033768557202,1), (392931000,26897931694514,1),
  (529018475,61134965073577,0), (781616975,220504094945452,1), (785862000,200433206443889,1), (789101375,20289247343452,0)
]

set_option maxRecDepth 4096 in
private def checkedArc59_0 : {xs : List Point // Path 223116781820625 (0,76479438765764,0) xs} :=
  ⟨arc59_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc59_0_ok : Path 223116781820625 (0,76479438765764,0) arc59_0 := checkedArc59_0.property

private def arc59_1 : List Point := [
  (871429775,49093741927702,1), (955629275,27844524611452,0), (982327500,175642452908264,1), (1039828775,6595307295202,1),
  (1357915775,199018775214577,1), (1442115275,177769557898327,0), (1460826275,123466002534577,1), (1539412475,29261139099202,1),
  (1545025775,102216785218327,0)
]

set_option maxRecDepth 4096 in
private def checkedArc59_1 : {xs : List Point // Path 223116781820625 (789101375,20289247343452,0) xs} :=
  ⟨arc59_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc59_1_ok : Path 223116781820625 (789101375,20289247343452,0) arc59_1 := checkedArc59_1.property

private def arc59_2 : List Point := [
  (1694713775,114021905949577,1), (1713424775,59718350585827,0), (1768189500,76479438765764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc59_2 : {xs : List Point // Path 223116781820625 (1545025775,102216785218327,0) xs} :=
  ⟨arc59_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc59_2_ok : Path 223116781820625 (1545025775,102216785218327,0) arc59_2 := checkedArc59_2.property

private def cycle59 : Orbit := (223116781820625, 76479438765764, (arc59_0 ++ (arc59_1 ++ arc59_2)))

set_option maxRecDepth 4096 in
private lemma cycle59_ok : OrbitValid cycle59 :=
  ⟨by decide, by decide, (joinPath arc59_0_ok (joinPath arc59_1_ok arc59_2_ok rfl) rfl), by decide +kernel⟩


private def arc60_0 : List Point := [
  (17697875,178613180755327,0), (120608375,103060408075327,0), (184225775,186168458023327,1), (270296375,114865528806577,0),
  (354495875,93616311490327,0), (392931000,79615028145764,0), (589396500,54824274610139,1)
]

set_option maxRecDepth 4096 in
private def checkedArc60_0 : {xs : List Point // Path 223116781820625 (0,129196535217014,0) xs} :=
  ⟨arc60_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc60_0_ok : Path 223116781820625 (0,129196535217014,0) arc60_0 := checkedArc60_0.property

private def arc60_1 : List Point := [
  (960732275,163738728633952,1), (962603375,113685016733452,1), (1026220775,196793066681452,0), (1207717475,27035430566077,0),
  (1375258500,178778042288264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc60_1 : {xs : List Point // Path 223116781820625 (589396500,54824274610139,1) xs} :=
  ⟨arc60_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc60_1_ok : Path 223116781820625 (589396500,54824274610139,1) arc60_1 := checkedArc60_1.property

private def arc60_2 : List Point := [
  (1447218275,90546980100202,1), (1449089375,40493268199702,1), (1551999875,188057277340327,1), (1768189500,129196535217014,1)
]

set_option maxRecDepth 4096 in
private def checkedArc60_2 : {xs : List Point // Path 223116781820625 (1375258500,178778042288264,1) xs} :=
  ⟨arc60_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc60_2_ok : Path 223116781820625 (1375258500,178778042288264,1) arc60_2 := checkedArc60_2.property

private def cycle60 : Orbit := (223116781820625, 129196535217014, (arc60_0 ++ (arc60_1 ++ arc60_2)))

set_option maxRecDepth 4096 in
private lemma cycle60_ok : OrbitValid cycle60 :=
  ⟨by decide, by decide, (joinPath arc60_0_ok (joinPath arc60_1_ok arc60_2_ok rfl) rfl), by decide +kernel⟩


private def arc61_0 : List Point := [
  (196465500,98918500266389,0), (294110375,167353988532202,1)
]

set_option maxRecDepth 4096 in
private def checkedArc61_0 : {xs : List Point // Path 223116781820625 (0,123709253802014,0) xs} :=
  ⟨arc61_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc61_0_ok : Path 223116781820625 (0,123709253802014,0) arc61_0 := checkedArc61_0.property

private def arc61_1 : List Point := [
  (1051905875,199227814506577,0), (1128620975,155076662971702,1), (1134234275,4915527270202,0)
]

set_option maxRecDepth 4096 in
private def checkedArc61_1 : {xs : List Point // Path 223116781820625 (294110375,167353988532202,1) xs} :=
  ⟨arc61_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc61_1_ok : Path 223116781820625 (294110375,167353988532202,1) arc61_1 := checkedArc61_1.property

private def arc61_2 : List Point := [
  (1375258500,173290760873264,1), (1454192375,147285283289077,1), (1768189500,123709253802014,0)
]

set_option maxRecDepth 4096 in
private def checkedArc61_2 : {xs : List Point // Path 223116781820625 (1134234275,4915527270202,0) xs} :=
  ⟨arc61_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc61_2_ok : Path 223116781820625 (1134234275,4915527270202,0) arc61_2 := checkedArc61_2.property

private def cycle61 : Orbit := (223116781820625, 123709253802014, (arc61_0 ++ (arc61_1 ++ arc61_2)))

set_option maxRecDepth 4096 in
private lemma cycle61_ok : OrbitValid cycle61 :=
  ⟨by decide, by decide, (joinPath arc61_0_ok (joinPath arc61_1_ok arc61_2_ok rfl) rfl), by decide +kernel⟩


private def arc62_0 : List Point := [
  (54099275,177559585395202,0), (158880875,51953100814702,0), (392768375,42509004229702,0), (392931000,158102749813889,0),
  (559296275,50064281497702,1), (589396500,133311996278264,0), (645366875,201878134101577,1), (656593475,124672644519202,0),
  (746406275,176379073322077,1)
]

set_option maxRecDepth 4096 in
private def checkedArc62_0 : {xs : List Point // Path 223116781820625 (0,207684256885139,0) xs} :=
  ⟨arc62_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc62_0_ok : Path 223116781820625 (0,207684256885139,0) arc62_0 := checkedArc62_0.property

private def arc62_1 : List Point := [
  (896094275,188184194053327,0), (1375258500,34148982135764,1), (1590272375,136949970079702,1)
]

set_option maxRecDepth 4096 in
private def checkedArc62_1 : {xs : List Point // Path 223116781820625 (746406275,176379073322077,1) xs} :=
  ⟨arc62_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc62_1_ok : Path 223116781820625 (746406275,176379073322077,1) arc62_1 := checkedArc62_1.property

private def arc62_2 : List Point := [
  (1768189500,207684256885139,1)
]

set_option maxRecDepth 4096 in
private def checkedArc62_2 : {xs : List Point // Path 223116781820625 (1590272375,136949970079702,1) xs} :=
  ⟨arc62_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc62_2_ok : Path 223116781820625 (1590272375,136949970079702,1) arc62_2 := checkedArc62_2.property

private def cycle62 : Orbit := (223116781820625, 207684256885139, (arc62_0 ++ (arc62_1 ++ arc62_2)))

set_option maxRecDepth 4096 in
private lemma cycle62_ok : OrbitValid cycle62 :=
  ⟨by decide, by decide, (joinPath arc62_0_ok (joinPath arc62_1_ok arc62_2_ok rfl) rfl), by decide +kernel⟩


private def arc63_0 : List Point := [
  (214843775,31460717720827,1), (467442275,190829847592702,0), (480539975,63570646109827,0), (553512875,119526918375952,0),
  (785862000,65014940095139,0)
]

set_option maxRecDepth 4096 in
private def checkedArc63_0 : {xs : List Point // Path 223116781820625 (0,164177954237639,0) xs} :=
  ⟨arc63_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc63_0_ok : Path 223116781820625 (0,164177954237639,0) arc63_0 := checkedArc63_0.property

private def arc63_1 : List Point := [
  (890310875,34530049110952,1), (1178793000,15433433023889,0), (1328148275,147150900887077,1), (1496547275,104652466254577,1),
  (1498418375,54598754354077,0), (1571724000,188968707773264,0)
]

set_option maxRecDepth 4096 in
private def checkedArc63_1 : {xs : List Point // Path 223116781820625 (785862000,65014940095139,0) xs} :=
  ⟨arc63_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc63_1_ok : Path 223116781820625 (785862000,65014940095139,0) arc63_1 := checkedArc63_1.property

private def arc63_2 : List Point := [
  (1664946275,62154031622077,1), (1751016875,213967884225952,1), (1768189500,164177954237639,1)
]

set_option maxRecDepth 4096 in
private def checkedArc63_2 : {xs : List Point // Path 223116781820625 (1571724000,188968707773264,0) xs} :=
  ⟨arc63_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc63_2_ok : Path 223116781820625 (1571724000,188968707773264,0) arc63_2 := checkedArc63_2.property

private def cycle63 : Orbit := (223116781820625, 164177954237639, (arc63_0 ++ (arc63_1 ++ arc63_2)))

set_option maxRecDepth 4096 in
private lemma cycle63_ok : OrbitValid cycle63 :=
  ⟨by decide, by decide, (joinPath arc63_0_ok (joinPath arc63_1_ok arc63_2_ok rfl) rfl), by decide +kernel⟩


private def arc64_0 : List Point := [
  (13275275,41077458363952,1), (196465500,81280810003889,0), (454854875,53590886339077,1), (539054375,32341669022827,0)
]

set_option maxRecDepth 4096 in
private def checkedArc64_0 : {xs : List Point // Path 223116781820625 (0,106071563539514,0) xs} :=
  ⟨arc64_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc64_0_ok : Path 223116781820625 (0,106071563539514,0) arc64_0 := checkedArc64_0.property

private def arc64_1 : List Point := [
  (982327500,205234577682014,0), (1205165975,62562778094827,0), (1276267775,168572762261452,1), (1294978775,114269206897702,0),
  (1375258500,155653070610764,0)
]

set_option maxRecDepth 4096 in
private def checkedArc64_1 : {xs : List Point // Path 223116781820625 (539054375,32341669022827,0) xs} :=
  ⟨arc64_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc64_1_ok : Path 223116781820625 (539054375,32341669022827,0) arc64_1 := checkedArc64_1.property

private def arc64_2 : List Point := [
  (1457764475,221931907966702,0), (1768189500,106071563539514,1)
]

set_option maxRecDepth 4096 in
private def checkedArc64_2 : {xs : List Point // Path 223116781820625 (1375258500,155653070610764,0) xs} :=
  ⟨arc64_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc64_2_ok : Path 223116781820625 (1375258500,155653070610764,0) arc64_2 := checkedArc64_2.property

private def cycle64 : Orbit := (223116781820625, 106071563539514, (arc64_0 ++ (arc64_1 ++ arc64_2)))

set_option maxRecDepth 4096 in
private lemma cycle64_ok : OrbitValid cycle64 :=
  ⟨by decide, by decide, (joinPath arc64_0_ok (joinPath arc64_1_ok arc64_2_ok rfl) rfl), by decide +kernel⟩


private def arc65_0 : List Point := [
  (153947975,139034763732952,0), (392931000,152125532558264,1), (496359275,126993540587077,0), (574945475,32788677151702,0),
  (646047275,138798661318327,0), (730246775,117549444002077,1), (732117875,67495732101577,0), (785862000,102544025487014,1)
]

set_option maxRecDepth 4096 in
private def checkedArc65_0 : {xs : List Point // Path 223116781820625 (0,201707039629514,0) xs} :=
  ⟨arc65_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc65_0_ok : Path 223116781820625 (0,201707039629514,0) arc65_0 := checkedArc65_0.property

private def arc65_1 : List Point := [
  (982327500,77753271951389,0), (982845275,53801792053327,1), (1003427375,172561306609702,0), (1237314875,163117210024702,1)
]

set_option maxRecDepth 4096 in
private def checkedArc65_1 : {xs : List Point // Path 223116781820625 (785862000,102544025487014,1) xs} :=
  ⟨arc65_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc65_1_ok : Path 223116781820625 (785862000,102544025487014,1) arc65_1 := checkedArc65_1.property

private def arc65_2 : List Point := [
  (1759351775,31372062663952,1), (1768189500,201707039629514,0)
]

set_option maxRecDepth 4096 in
private def checkedArc65_2 : {xs : List Point // Path 223116781820625 (1237314875,163117210024702,1) xs} :=
  ⟨arc65_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc65_2_ok : Path 223116781820625 (1237314875,163117210024702,1) arc65_2 := checkedArc65_2.property

private def cycle65 : Orbit := (223116781820625, 201707039629514, (arc65_0 ++ (arc65_1 ++ arc65_2)))

set_option maxRecDepth 4096 in
private lemma cycle65_ok : OrbitValid cycle65 :=
  ⟨by decide, by decide, (joinPath arc65_0_ok (joinPath arc65_1_ok arc65_2_ok rfl) rfl), by decide +kernel⟩


private def arc66_0 : List Point := [
  (42192275,109817789831452,1), (392931000,155457096274514,1), (589396500,130666342738889,0), (710174975,89985187002952,0),
  (799987775,141691615805827,1)
]

set_option maxRecDepth 4096 in
private def checkedArc66_0 : {xs : List Point // Path 223116781820625 (0,205038603345764,0) xs} :=
  ⟨arc66_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc66_0_ok : Path 223116781820625 (0,205038603345764,0) arc66_0 := checkedArc66_0.property

private def arc66_1 : List Point := [
  (867347375,124692241952827,0), (968386775,99193181173327,1), (1370673275,47250649955827,1), (1375258500,31503328596389,1),
  (1391255375,166010164512202,1)
]

set_option maxRecDepth 4096 in
private def checkedArc66_1 : {xs : List Point // Path 223116781820625 (799987775,141691615805827,1) xs} :=
  ⟨arc66_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc66_1_ok : Path 223116781820625 (799987775,141691615805827,1) arc66_1 := checkedArc66_1.property

private def arc66_2 : List Point := [
  (1768189500,205038603345764,0)
]

set_option maxRecDepth 4096 in
private def checkedArc66_2 : {xs : List Point // Path 223116781820625 (1391255375,166010164512202,1) xs} :=
  ⟨arc66_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc66_2_ok : Path 223116781820625 (1391255375,166010164512202,1) arc66_2 := checkedArc66_2.property

private def cycle66 : Orbit := (223116781820625, 205038603345764, (arc66_0 ++ (arc66_1 ++ arc66_2)))

set_option maxRecDepth 4096 in
private lemma cycle66_ok : OrbitValid cycle66 :=
  ⟨by decide, by decide, (joinPath arc66_0_ok (joinPath arc66_1_ok arc66_2_ok rfl) rfl), by decide +kernel⟩


private def arc67_0 : List Point := [
  (346841375,193731200980327,1), (429169775,222535695564577,1), (599439875,129983549031577,1), (610666475,52778059449202,1),
  (616279775,125733705568327,0), (767838875,87485114399077,0), (785862000,93235244515139,1)
]

set_option maxRecDepth 4096 in
private def checkedArc67_0 : {xs : List Point // Path 223116781820625 (0,192398258657639,0) xs} :=
  ⟨arc67_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc67_0_ok : Path 223116781820625 (0,192398258657639,0) arc67_0 := checkedArc67_0.property

private def arc67_1 : List Point := [
  (1031663975,169648754688577,1), (1178793000,43653737443889,1), (1284262475,105901102739827,1), (1571724000,217189012193264,0),
  (1621060475,20904233474827,0), (1628544875,43806167693452,1)
]

set_option maxRecDepth 4096 in
private def checkedArc67_1 : {xs : List Point // Path 223116781820625 (785862000,93235244515139,1) xs} :=
  ⟨arc67_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc67_1_ok : Path 223116781820625 (785862000,93235244515139,1) arc67_1 := checkedArc67_1.property

private def arc67_2 : List Point := [
  (1768189500,192398258657639,1)
]

set_option maxRecDepth 4096 in
private def checkedArc67_2 : {xs : List Point // Path 223116781820625 (1628544875,43806167693452,1) xs} :=
  ⟨arc67_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc67_2_ok : Path 223116781820625 (1628544875,43806167693452,1) arc67_2 := checkedArc67_2.property

private def cycle67 : Orbit := (223116781820625, 192398258657639, (arc67_0 ++ (arc67_1 ++ arc67_2)))

set_option maxRecDepth 4096 in
private lemma cycle67_ok : OrbitValid cycle67 :=
  ⟨by decide, by decide, (joinPath arc67_0_ok (joinPath arc67_1_ok arc67_2_ok rfl) rfl), by decide +kernel⟩


private def arc68_0 : List Point := [
  (3069275,186420425027077,0), (274378775,68369217714577,0), (339867275,101423555762077,1), (392931000,203274834319514,0),
  (528848375,177684635685952,1), (785862000,153693327248264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc68_0 : {xs : List Point // Path 223116781820625 (0,29739559570139,0) xs} :=
  ⟨arc68_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_0_ok : Path 223116781820625 (0,29739559570139,0) arc68_0 := checkedArc68_0.property

private def arc68_1 : List Point := [
  (863775275,142741478321452,1), (929263775,175795816368952,0), (982327500,128902573712639,1), (1015334375,104492887152202,0),
  (1034045375,50189331788452,0), (1434460775,48300512471452,0), (1436331875,221363582391577,1), (1518660275,27051295155202,0),
  (1623441875,124561592395327,1)
]

set_option maxRecDepth 4096 in
private def checkedArc68_1 : {xs : List Point // Path 223116781820625 (785862000,153693327248264,1) xs} :=
  ⟨arc68_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_1_ok : Path 223116781820625 (785862000,153693327248264,1) arc68_1 := checkedArc68_1.property

private def arc68_2 : List Point := [
  (1700156975,80410440860452,0), (1705770275,153366086979577,0), (1768189500,29739559570139,1)
]

set_option maxRecDepth 4096 in
private def checkedArc68_2 : {xs : List Point // Path 223116781820625 (1623441875,124561592395327,1) xs} :=
  ⟨arc68_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc68_2_ok : Path 223116781820625 (1623441875,124561592395327,1) arc68_2 := checkedArc68_2.property

private def cycle68 : Orbit := (223116781820625, 29739559570139, (arc68_0 ++ (arc68_1 ++ arc68_2)))

set_option maxRecDepth 4096 in
private lemma cycle68_ok : OrbitValid cycle68 :=
  ⟨by decide, by decide, (joinPath arc68_0_ok (joinPath arc68_1_ok arc68_2_ok rfl) rfl), by decide +kernel⟩


private def arc69_0 : List Point := [
  (517775,31209888821924,0), (1247400,83392379648293,1), (3957575,300234021824549,0), (5280575,124539400222049,0),
  (5575500,79217711525668,0), (5821200,159443590759168,1), (6093275,297656700077549,0), (7276500,168992621750668,1),
  (8644775,305117723021924,0), (9759875,145422176636549,1), (9828000,191557666753168,1), (10073700,215734885819168,1),
  (12247200,64216135311043,0), (12897275,298869874540049,0), (13161875,244113919160924,0), (13230000,132900681491293,0),
  (14458500,29592136151293,0), (15448775,236270072275049,0), (16299275,145342646310674,0), (16337075,161541221328299,1),
  (16677275,307328396486924,1), (17527775,258437465648174,0), (19965875,245327093623424,0), (20752200,316920375849793,0),
  (20884500,102510661205668,1), (23436000,97051376124418,0), (23681700,93204265106668,1), (23953775,223774375311299,1),
  (26070575,23933537990174,1), (26883275,197050837845674,0), (28066500,75207495941293,1), (29389500,74971600906918,0),
  (30171875,289183350442799,1), (30485700,200084935252918,0), (30757775,14805074145674,0), (31173575,277062389590799,1),
  (31336200,287008885491043,0), (31808700,283922030469793,0), (32458775,281339503556924,1), (33509700,121477969941043,1),
  (34020000,39115555681918,0), (34360200,306487075472293,0), (34575575,53474336152049,1), (35343000,122952650898793,1),
  (35388275,184555140881924,0), (36238775,135664210043174,1), (36749075,81107754464549,1), (36975875,108238379360924,0)
]

set_option maxRecDepth 4096 in
private def checkedArc69_0 : {xs : List Point // Path 322279795963125 (0,121247466793168,0) xs} :=
  ⟨arc69_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_0_ok : Path 322279795963125 (0,121247466793168,0) arc69_0 := checkedArc69_0.property

private def arc69_1 : List Point := [
  (37289700,264929110273543,1), (37826375,283542089192174,1), (39300575,32520117241424,0), (39841200,77311679647918,1),
  (40151075,137763001863299,1), (40313700,18176164459168,1), (40377875,108844966592174,1), (40529075,215675761788299,1),
  (41296500,86860710639418,0), (42071400,66104643557668,1), (42230075,159930395236424,1), (43515275,52110188867549,1),
  (44403575,299661133883924,1), (45473400,287690959133293,1), (49034075,301265220117674,0), (51426900,265611183915793,1),
  (51880500,183058705657543,0), (52020275,39614491903799,1), (52398275,75490756703174,1), (53581500,202772790673168,0),
  (53721275,222075931063799,0), (53759075,238274506081424,0), (54099275,61781885276924,1), (55150200,212701949662918,0),
  (55838075,260441899454549,0), (57701700,221254829623543,1), (58306500,255977230711918,1), (59674775,314216531490674,0),
  (59939375,259460576111549,1), (60090575,254194050972674,0), (61791575,240485179546424,0), (61954200,67363649055418,1),
  (62559000,256219865604418,1), (63333900,277500293648293,0), (63655200,227199384489793,1), (63787500,138899155222543,1),
  (64184400,42144447923293,0), (64978200,268999984581043,0), (65488500,228674065447543,1), (65628275,182162491247549,0),
  (68217575,275882914418924,0), (69230700,115108804012918,0), (69880775,35792992346924,0), (70137900,20064672705793,1),
  (71581775,190230101423174,0), (72696875,128619710330924,0), (73547375,247874759994674,1), (73615500,237233685266293,1)
]

set_option maxRecDepth 4096 in
private def checkedArc69_1 : {xs : List Point // Path 322279795963125 (36975875,108238379360924,0) xs} :=
  ⟨arc69_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_1_ok : Path 322279795963125 (36975875,108238379360924,0) arc69_1 := checkedArc69_1.property

private def arc69_2 : List Point := [
  (73698575,102486584437049,1), (74511275,121470068831924,1), (75562200,881688510418,1), (76250075,180008432590799,1),
  (76722575,109253401994549,0), (77017500,10430719501918,1), (79652075,236663679989549,1), (80343900,124337017757668,1),
  (80464775,213610669258799,0), (82676075,299479157714549,0), (83016275,151010866993799,1), (84672000,176211009802543,1),
  (86751000,5692599240043,1), (86890775,291044899256924,0), (87147900,105108202527043,0), (87779075,34157902765799,1),
  (88924500,204477974778793,0), (89706875,47579656235924,0), (89858075,56325296138924,0), (90871200,304417939027918,0),
  (91559075,238786735298924,1), (92194200,248133383826043,1), (92371775,89624239191299,1), (93260075,14895388244549,1),
  (94072775,61903202723174,0), (94110575,260259923285174,0), (97361375,13914064901549,1), (98325275,251825664827549,1),
  (99508500,146542154336293,1), (100699200,220594323527293,0), (101549700,125360128221043,0), (102199775,13531240960049,1),
  (104157900,22005751845793,1), (106785000,194287309293793,0), (107030700,8282052731668,1), (109268375,282268256006549,0),
  (110187000,107605993948168,0), (110565000,169592469123793,1), (110742575,115319274307049,0), (111082775,289130779549424,1),
  (111933275,198203353585049,1), (112443575,171671228090174,0), (115807775,268176560638799,0), (116064900,244077337206418,0),
  (116140500,71514053688793,0), (116185775,276028495354424,0), (116991000,158438003926918,1), (117236700,154590892909168,1)
]

set_option maxRecDepth 4096 in
private def checkedArc69_2 : {xs : List Point // Path 322279795963125 (73615500,237233685266293,1) xs} :=
  ⟨arc69_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_2_ok : Path 322279795963125 (73615500,237233685266293,1) arc69_2 := checkedArc69_2.property

private def arc69_3 : List Point := [
  (118692000,164139923900668,0), (118737275,73307042670674,1), (119070000,310199389327543,0), (119209775,114649332409424,0),
  (119474375,143966367281549,1), (120324875,263221416945299,1), (121961700,109710177654793,1), (123662700,255533748047293,1),
  (125023500,288119614110043,1), (125163275,206789932836299,1), (125201075,110891187518924,0), (125427875,152033977457174,0),
  (128425500,187426133722543,1), (128765700,174554352675418,0), (129453575,314825814665174,1), (129672900,149571046577668,0),
  (129748500,145153743562543,0), (133233575,71065365858299,1), (134046275,216158335630049,1), (134775900,320810621959543,0),
  (135097200,284521877842918,0), (135626400,127491271360168,1), (136930500,300008723842543,1), (140672700,186443462407918,0),
  (141322775,132604314454424,0), (142884000,235892453499418,0), (145057500,112398033075043,0), (145953275,106184070604424,0),
  (146463575,233785760570174,0), (147476700,251287637428543,0), (147540875,282086279837174,0), (147609000,261072563454418,0),
  (147854700,89079471934168,1), (148977275,28877897910674,1), (149234400,285203951485168,1), (150678275,71217686651924,1),
  (150942875,30473896314674,0), (151785900,13513530608293,0), (151906775,296409826324424,0), (153229775,22630049428799,0),
  (154968575,109192743271424,1), (156114000,317606493406918,1), (157342500,200285783025043,1), (157739400,103531075725793,1),
  (158193000,147088082844418,0), (159440400,109232995699543,0), (160411775,311938459444424,1), (160744500,127616632721293,1)
]

set_option maxRecDepth 4096 in
private def checkedArc69_3 : {xs : List Point // Path 322279795963125 (117236700,154590892909168,1) xs} :=
  ⟨arc69_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_3_ok : Path 322279795963125 (117236700,154590892909168,1) arc69_3 := checkedArc69_3.property

private def arc69_4 : List Point := [
  (162313200,179582286836668,0), (163001075,223500737071424,1), (164146500,321178618213168,1), (164864700,5977021252918,1),
  (165393900,283323531068293,1), (165552575,160900934806424,0), (165715200,289071282077293,1), (165847500,18612907265668,0),
  (166320000,15526052244418,0), (166403075,69973508842049,1), (167038200,232786726875418,0), (169117200,62268316312918,0),
  (169646400,129432350500168,0), (170818200,292164876956668,0), (172141200,53722176210418,1), (172273500,301713907948168,1),
  (172791275,5099678445674,1), (173974500,125257682377543,0), (174692700,76287221212918,1), (175203000,218119447623793,0),
  (175342775,68609361557549,0), (175380575,84807936575174,0), (176193275,131815751053799,1), (177081575,127147725316424,0),
  (177421775,90776754930674,0), (178227000,237597637605043,1), (178272275,153983144426924,0), (178605000,5328646901293,1),
  (178744775,209337599207549,1), (179633075,78560088093299,1), (179852400,289753355719543,1), (180778500,246150517565668,0),
  (182007000,100805477100043,1), (184698275,7222733755049,1), (184962875,36539768627174,0), (186815075,45588702145799,1),
  (188364875,107207181067799,1), (190179275,170118364778174,1), (191766875,275959748801549,1), (193914000,294852732376918,1),
  (195104700,186746756023543,0), (196465500,121247466793168,0)
]

set_option maxRecDepth 4096 in
private def checkedArc69_4 : {xs : List Point // Path 322279795963125 (160744500,127616632721293,1) xs} :=
  ⟨arc69_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc69_4_ok : Path 322279795963125 (160744500,127616632721293,1) arc69_4 := checkedArc69_4.property

private def cycle69 : Orbit := (322279795963125, 121247466793168, (arc69_0 ++ (arc69_1 ++ (arc69_2 ++ (arc69_3 ++ arc69_4)))))

set_option maxRecDepth 4096 in
private lemma cycle69_ok : OrbitValid cycle69 :=
  ⟨by decide, by decide, (joinPath arc69_0_ok (joinPath arc69_1_ok (joinPath arc69_2_ok (joinPath arc69_3_ok arc69_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc70_0 : List Point := [
  (687875,17303440652216,0), (721895,378499447023416,0), (2252795,162420943507541,1), (2959740,104570772720487,1),
  (3749675,568800419560091,1), (8376395,433092297835916,0), (8920715,512079660740366,1), (12969095,238850934645041,0),
  (16166975,393933452535341,1), (17520300,52608084142687,1), (19637015,235403092822616,0), (20759675,250135883495216,0),
  (23507820,16389973739212,0), (23515295,123502306750541,0), (23821475,574635788724716,0), (26577095,94895652924791,0),
  (27454140,387470925630862,0), (28822415,124361234269991,0), (29767500,105781520834062,0), (31298400,8387874984562,1),
  (32148900,290572254962062,0), (32693220,138241216752712,1), (34360200,494591804320687,1), (34367675,459287160830216,0),
  (34401695,240379534467791,0), (34946015,395032588598366,0), (35898575,66655377786716,0), (37599575,471127743584216,1),
  (40661375,215524016080091,1), (41069615,438706869248366,1), (42022175,34663967210591,0), (44396100,545520868256437,0),
  (45620820,64055598370837,1), (48179795,338646665930291,0), (50213520,503309676008212,1), (54125820,414153484759087,0),
  (54269375,71568734359841,1), (55112400,40318626837562,0), (55656720,568978809663337,0), (55664195,50129515258541,0),
  (55792800,442619410347187,0), (57501275,436515876169091,0), (63454775,389299126088591,1), (64297800,313501252303312,0),
  (64849595,140862833308916,0), (64985675,147998725497341,1), (67903920,168158098997962,0), (68217575,185061205326716,1)
]

set_option maxRecDepth 4096 in
private def checkedArc70_0 : {xs : List Point // Path 580103632733625 (0,116311875168562,0) xs} :=
  ⟨arc70_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_0_ok : Path 580103632733625 (0,116311875168562,0) arc70_0 := checkedArc70_0.property

private def arc70_1 : List Point := [
  (68890500,399648770885437,0), (70319340,132194755231612,1), (72504095,271121375347541,0), (72674195,362012406078041,0),
  (74707920,180884299109587,0), (74912040,571448832868987,1), (75565895,393846103974041,1), (76545000,366674688994687,0),
  (80464775,221965972475966,0), (82403915,102960836751491,0), (84887375,542159108363591,1), (86274720,235307305497337,1),
  (87261300,315466594932562,0), (87949175,513552454537841,1), (88119275,553999691117591,0), (88486020,514992546082087,1),
  (88527515,524963573532116,0), (90323100,297232582761187,1), (91547820,42764386553962,1), (94242875,471564486390716,0),
  (95460120,130161474832462,1), (95603675,265482540445841,1), (96446700,285986455493812,0), (97134575,251179213532966,0),
  (97875540,346417101819862,0), (98658000,36011857495687,1), (101039400,447799665302062,1), (101897375,46941292771091,0),
  (104781600,352650392208187,1), (104959175,194887918472966,0), (106856820,2038119847837,1), (108387720,484748106731962,0),
  (109245695,255726191418416,0), (109415795,18732560169041,0), (112477595,65791597569416,1), (112980420,91679580881962,1),
  (114511320,221283008710837,1), (114817500,479245147370062,1), (117036275,468786316871591,1), (118423620,333901994064712,0),
  (118559700,384095874276187,1), (120090600,84927051823687,0), (120098075,11407412764466,0), (120676415,401146987889366,1),
  (121621500,214530479652562,1), (123696720,444021840025837,1), (126214200,552896968988437,1), (129139920,434025282454837,0)
]

set_option maxRecDepth 4096 in
private def checkedArc70_1 : {xs : List Point // Path 580103632733625 (68217575,185061205326716,1) xs} :=
  ⟨arc70_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_1_ok : Path 580103632733625 (68217575,185061205326716,1) arc70_1 := checkedArc70_1.property

private def arc70_2 : List Point := [
  (130806900,437269310967562,1), (132515375,38315622342716,1), (137474820,374579733792337,0), (138468875,16320769337591,1),
  (139209840,289422165571612,1), (140842800,462976477827937,0), (141523200,386061216905437,0), (141564695,374132018958416,0),
  (142271640,18969182646487,0), (142925495,117606278862791,1), (143054100,414777056432812,1), (144448920,40192456693462,0),
  (144626495,522078644660291,1), (146123375,348354487979216,1), (146701715,511096989425741,1), (148232615,244574691759116,0),
  (148497300,203005322258812,0), (149722020,200756096805337,1), (150708600,356581077466687,1), (158363100,247941304349812,1),
  (158948915,245338991670491,0), (159901475,421399722366341,1), (161288820,482176176871462,0), (163704240,168771965275987,1),
  (164528195,487466777245166,1), (167419895,393190989764291,0), (170617775,94279360297841,1), (172012595,198949626573416,0),
  (173672100,55883655191437,1), (174420540,268895253666112,0), (175074395,372118149350666,1), (176911475,481063642432091,1),
  (178850615,8951947652366,1), (182721420,102319120918087,0), (184974215,557064169809866,1), (186096875,571796960482466,1),
  (186769800,12913015729687,1), (187321595,81138254520041,1), (190512000,497867375369437,1), (190689575,125336626537841,1),
  (192084395,457003966491791,0), (192628715,107219079114866,0), (192893400,354773447517562,1), (193581275,283279809810716,1),
  (198344075,28598094898091,1), (199561320,544302841096087,1), (199568795,168486815820041,1), (203609700,454896735907687,0)
]

set_option maxRecDepth 4096 in
private def checkedArc70_2 : {xs : List Point // Path 580103632733625 (129139920,434025282454837,0) xs} :=
  ⟨arc70_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_2_ok : Path 580103632733625 (129139920,434025282454837,0) arc70_2 := checkedArc70_2.property

private def arc70_3 : List Point := [
  (205692395,60829714017791,0), (205821000,104034549608062,1), (207351900,359747462813812,1), (215856900,230629304769937,1),
  (216714875,563171290054091,1), (217081620,228380079316462,0), (220347540,348491630150737,1), (221715815,566890882956116,1),
  (222838475,1520040895091,1), (224777615,311287155451991,0), (227261075,145159897255091,0), (233554775,204059517409466,1),
  (235656540,459096745896862,0), (235758600,503047630324312,1), (236983320,172913742890962,0), (237841295,164010202053416,1),
  (240249240,40806322971487,1), (241073195,251516476033541,1), (241209275,208208574071216,0), (242562600,137445374305312,1),
  (242570075,77792319352466,0), (244944000,145682828905687,0), (247019220,47289527299087,0), (248550120,101227263901837,0),
  (249230520,276530973733087,1), (250217100,533243542695937,1), (252292320,6077990807962,0), (255395615,428770970400491,0),
  (256340700,269778444674812,1), (256348175,403056524493341,0), (257089140,482790043149487,1), (259266420,403125728894962,0),
  (259443995,180764141380541,1), (259988315,411082886737241,0), (260804795,504342034018541,1), (261783900,7562916350062,0),
  (262505795,328710767082416,0), (265533575,140683283488466,1), (266070420,138411061177462,1), (267064475,479486515630841,0),
  (267805440,28031595881362,0), (270118800,301223926742812,1), (270160295,433747412045666,1), (270867240,514235525217487,1),
  (271691195,217668908529791,1), (273044520,358905519736837,1), (273358175,84391988428466,1), (274582895,22505532747416,0)
]

set_option maxRecDepth 4096 in
private def checkedArc70_3 : {xs : List Point // Path 580103632733625 (203609700,454896735907687,0) xs} :=
  ⟨arc70_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_3_ok : Path 580103632733625 (203609700,454896735907687,0) arc70_3 := checkedArc70_3.property

private def arc70_4 : List Point := [
  (274718975,357526086915716,1), (277780775,228031844788466,0), (279304200,423075169756312,0), (282543575,553453762609466,1),
  (284482715,434448626884991,0), (289340100,398338542465937,1), (289884420,220785607181212,0), (291551400,249251532769312,0),
  (293089775,160664266885841,0), (295361640,544916707374112,0), (296008020,537424141893712,1), (296015495,150143617947041,1),
  (297546395,463724953014041,0), (297682475,16866697845716,0), (297852575,410420493480716,1), (298219320,312671440970962,0),
  (300056400,120133374725437,1), (302309195,108155649799916,0), (305507075,465013344293216,1), (306077940,518930510387362,1),
  (307446215,497339591020991,0), (309241800,241984617738937,0), (321386940,99875787550612,1), (322210895,300540856063166,1),
  (322917840,380810597831737,1), (323700300,297402427185937,1), (323741795,34018558396541,1), (325095120,99371106974212,1),
  (329695295,12023705391416,1), (331362275,458850418023716,0), (333736200,423997182347812,0), (335988995,550139369977916,1),
  (336695940,210480903296737,0), (338022720,504401533024462,0), (338226840,541859507728612,0), (338873220,483923148097462,1),
  (344146320,291380229154087,0), (344996820,573564609131587,0), (345132900,497649003966187,0), (348780515,262481146825616,0),
  (352787400,439453025000062,0), (353637900,116311875168562,1)
]

set_option maxRecDepth 4096 in
private def checkedArc70_4 : {xs : List Point // Path 580103632733625 (274582895,22505532747416,0) xs} :=
  ⟨arc70_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc70_4_ok : Path 580103632733625 (274582895,22505532747416,0) arc70_4 := checkedArc70_4.property

private def cycle70 : Orbit := (580103632733625, 116311875168562, (arc70_0 ++ (arc70_1 ++ (arc70_2 ++ (arc70_3 ++ arc70_4)))))

set_option maxRecDepth 4096 in
private lemma cycle70_ok : OrbitValid cycle70 :=
  ⟨by decide, by decide, (joinPath arc70_0_ok (joinPath arc70_1_ok (joinPath arc70_2_ok (joinPath arc70_3_ok arc70_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc71_0 : List Point := [
  (170100,119182080257101,1), (960035,471677573911793,1), (1122660,80389613644201,1), (3375455,121414695796643,0),
  (6437255,451483071809018,1), (7824600,474035610538351,1), (8777160,183024173171701,0), (9355500,292787345840851,0),
  (10043375,340276221529493,0), (10308060,228772982152576,0), (11029955,404314848707018,0), (11574275,63927210716618,1),
  (14084280,215510558928526,1), (15445080,163695877635151,0), (18540900,441170714349226,1), (19330835,207338990277668,1),
  (19493460,553709630188576,1), (24800580,510530324719276,0), (26161380,156052878521401,1), (27869855,542434761262643,1),
  (30209760,117294380793451,1), (30251255,389999390049518,0), (30754080,343743099614776,0), (35210700,115409107678726,1),
  (37599575,158154471218993,0), (37905755,143239704377018,0), (41504400,446411628027226,0), (42192275,489314704247618,1),
  (42456960,155400190660576,0), (43042775,562784549696618,1), (43825235,426583879140668,1), (43987860,201148999641451,0),
  (46097100,53998216386976,0), (46104575,312749292975368,1), (48315875,115353676181993,1), (50689800,367797922857226,0),
  (53214755,255045862841018,0), (55426055,57650246047643,1), (58174200,297203300884351,1), (63726935,239002843748918,0),
  (63889560,89670398282326,0), (65257835,240094700765168,0), (66992855,63097399384268,0), (69850535,41595095210918,1),
  (73660775,281958925117118,1), (75014100,573443125995601,0), (76715100,237539380818601,1), (77402975,312652239018368,1)
]

set_option maxRecDepth 4096 in
private def checkedArc71_0 : {xs : List Point // Path 580103632733625 (0,526056531490351,0) xs} :=
  ⟨arc71_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_0_ok : Path 580103632733625 (0,526056531490351,0) arc71_0 := checkedArc71_0.property

private def arc71_1 : List Point := [
  (78075900,337056081977476,1), (78246000,434619572251726,0), (79240055,97054152589643,1), (79784375,8885485352993,0),
  (80464775,289614055975493,0), (80729460,365910223393576,0), (86036580,171399535472026,1), (87567480,570254903508151,0),
  (90493200,422281587968101,1), (94344935,260839984073918,1), (96446700,507713333617351,1), (98147700,398806662118726,0),
  (99141755,86026396725518,1), (101216975,99837174806618,1), (102570300,60161142656476,0), (103734455,89301967774268,1),
  (104271300,380026721439226,0), (106754760,462648755033326,1), (108864000,391163663004976,0), (110402375,535160567185493,0),
  (111933275,57036379769618,0), (112613675,312543053316743,1), (112878360,443868814353826,1), (114987600,94942854496351,1),
  (116662055,403987291602143,0), (117308435,579880604222168,0), (118056875,237957087362243,1), (118839335,278309696333918,0),
  (119723855,254839623182393,0), (122063760,62592344279326,0), (124316555,258115194231143,0), (125711375,419969651971118,1),
  (125847455,284428948322768,1), (126493835,435100363867418,0), (126697955,458786382073268,1), (127378355,285520805339018,0),
  (130984475,123870160908743,1), (134352455,35473416873143,0), (136556280,420015378072151,1), (137958575,252151228573493,1),
  (139311900,300588057634726,0), (140271935,16154826732293,1), (144040680,349420756099276,1), (144082175,231296759563118,0),
  (150205775,8667113949743,1), (150886175,11954816743118,0), (154791000,48538931305726,0), (154927080,515006938485901,1)
]

set_option maxRecDepth 4096 in
private def checkedArc71_1 : {xs : List Point // Path 580103632733625 (77402975,312652239018368,1) xs} :=
  ⟨arc71_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_1_ok : Path 580103632733625 (77402975,312652239018368,1) arc71_1 := checkedArc71_1.property

private def arc71_2 : List Point := [
  (157852800,367033622945851,0), (160744500,260080162331851,0), (165337200,296439000972976,1), (166195175,502089431337743,1),
  (167181755,238243396535393,1), (168569100,561165800435101,1), (170065980,547046876040526,0), (172583460,311208186879451,1),
  (173305355,444386001203393,1), (176189580,49050890928901,0), (177217655,293042487006518,0), (179251380,140548508890651,0),
  (180075335,19321212079418,1), (182483280,77390646372901,1), (183035075,60105711159743,0), (185374980,474875127266401,1),
  (186361560,218509526199826,0), (186769800,281153002745476,0), (186939900,303050801793601,0), (186947375,488865829696493,0),
  (188614355,480526468441268,1), (190001700,495436008056851,0), (190009175,541493337879743,1), (191498580,481317083662276,1),
  (192485160,552836144575576,1), (192893400,186707370839851,0), (194016060,321144085727326,0), (198344075,96246178397618,1),
  (200181155,334642239325643,1), (204467675,453720165517868,0), (205998575,379146331307993,1), (206671500,245340092612476,0),
  (209060375,255220559963618,1), (210897455,569282312117768,1), (211400280,294172791077026,0), (211434300,127043450774101,0),
  (211441775,203672777051993,0), (214632180,331902516860776,1), (216170555,197517129829268,1), (219096275,486572929962368,0),
  (223817580,76735532163151,1), (224675555,503443334037893,1), (225042300,390775447176976,0), (227431175,268322844158618,0),
  (229812575,443772134925368,1), (232866900,288310732074226,1), (235758600,332688653912476,0), (236064780,64397547879526,0)
]

set_option maxRecDepth 4096 in
private def checkedArc71_2 : {xs : List Point // Path 580103632733625 (154927080,515006938485901,1) xs} :=
  ⟨arc71_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_2_ok : Path 580103632733625 (154927080,515006938485901,1) arc71_2 := checkedArc71_2.property

private def arc71_3 : List Point := [
  (236881260,467125368799951,1), (238997975,500767071173618,0), (239780435,137569326939293,1), (240487380,255411867000151,0),
  (240528875,375749442812993,0), (241209275,353815248530993,1), (244373135,241732486289543,0), (244535760,569759928327451,1),
  (245904035,343711931607293,0), (248319455,296111818396643,0), (249672780,454239029659276,0), (250394675,32481728648618,1),
  (251067600,210073110987601,0), (251203680,550431632790901,1), (251245175,257282956549868,1), (252912155,475940668973018,1),
  (254435580,33279622916401,0), (255796380,233683912376776,0), (255966480,432134990952526,1), (255973955,452902485930143,0),
  (258892200,284161675412476,1), (261783900,177208214798476,0), (261954000,375659293374226,0), (261961475,37928881985243,1),
  (263314800,475175994533101,1), (263628455,155699006106893,1), (264478955,456165925234268,1), (265968360,504030135949201,1),
  (267234575,170601641204243,1), (268043580,246567825168526,1), (268213680,192799932990526,0), (269030160,40646018252701,0),
  (271275480,309519448027651,1), (272133455,310293827863268,0), (275195255,337699438971143,1), (276522035,264661483630793,1),
  (279481775,229780291484993,0), (279583835,39848123984918,0), (280290780,57676561357276,0), (280332275,278028239858618,0),
  (283386600,536926574674351,1), (286455875,458948947451243,1), (286584480,313013390479651,1), (287945280,160311120884776,0),
  (288973355,448413740418893,1), (289340100,370139349569851,1), (291007080,504027709600276,0), (292715555,479107054320143,1)
]

set_option maxRecDepth 4096 in
private def checkedArc71_3 : {xs : List Point // Path 580103632733625 (236064780,64397547879526,0) xs} :=
  ⟨arc71_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_3_ok : Path 580103632733625 (236064780,64397547879526,0) arc71_3 := checkedArc71_3.property

private def arc71_4 : List Point := [
  (293566055,401245517316893,0), (293932800,103835423306476,1), (294110375,60857879326493,0), (294892835,75988591222793,1),
  (295777355,506512665428018,0), (298695600,136870163920351,1), (300914375,446841466315493,1), (301893480,165175950479401,0),
  (303118200,277440688890226,1), (303288300,450669870390601,1), (304078235,57317836244918,0), (310201835,540901308742043,1),
  (311630675,378818774203118,0), (312609780,434973819194776,0), (315501480,227132770279276,1), (315671580,249030569327401,1),
  (318604775,229658974038743,1), (319591355,394585189517768,1), (320918135,195437748800543,1), (321659100,192554871749101,0),
  (323877875,185778453730118,0), (324550800,438707970190351,1), (327245855,97381709694518,1), (327612600,76211440795351,1),
  (327926255,201557000789393,0), (329313600,320411328351976,0), (330851975,112284344791868,0), (332382875,340373275486493,1),
  (336934080,60515389599526,1), (336975575,293205052384493,1), (337655975,397380343479368,1), (344452500,352451265906601,1),
  (344588580,491034611106901,0), (344630075,475217616993368,0), (344758680,538154307230401,1), (347514300,116064221888476,0),
  (347650380,2428596335026,0), (350746200,481678609652101,0), (350889755,142269164807018,1), (351698760,568995628416076,0),
  (352413180,413791793079526,1), (353637900,526056531490351,1)
]

set_option maxRecDepth 4096 in
private def checkedArc71_4 : {xs : List Point // Path 580103632733625 (292715555,479107054320143,1) xs} :=
  ⟨arc71_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc71_4_ok : Path 580103632733625 (292715555,479107054320143,1) arc71_4 := checkedArc71_4.property

private def cycle71 : Orbit := (580103632733625, 526056531490351, (arc71_0 ++ (arc71_1 ++ (arc71_2 ++ (arc71_3 ++ arc71_4)))))

set_option maxRecDepth 4096 in
private lemma cycle71_ok : OrbitValid cycle71 :=
  ⟨by decide, by decide, (joinPath arc71_0_ok (joinPath arc71_1_ok (joinPath arc71_2_ok (joinPath arc71_3_ok arc71_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle72 : Orbit := (580103632733625, 264449642393809, [
  (13471920,170528101855984,0), (20963795,60751674891662,1), (60256895,383031470854787,0), (69238175,158356413097637,1),
  (80464775,167564407268012,1), (99916740,196310485533034,0), (101039400,430193537460559,1), (107408615,73642866730187,0),
  (117879300,457817519971684,1), (119757875,489844203231137,0), (148191120,391519961944984,0), (153430200,129399061228309,0),
  (170270100,157023043739434,0), (172522895,475111412558537,0), (196839720,277954700510359,0), (200956140,362054380599784,1),
  (211815995,217287575788037,1), (262335695,548775365921537,1), (271309500,322766938806184,1), (271316975,324100308164387,0),
  (282543575,333308302334762,1), (304989300,378014903828434,1), (309487415,239386761796937,0), (321829200,405638886339559,1),
  (321836675,75484465564262,1), (324081995,309367517491787,1), (331558920,498946560599359,0), (335675340,2942607955159,1),
  (348398820,526570543110484,1), (350269920,142904119344859,0), (353637900,264449642393809,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle72 : {o : Orbit // OrbitValid o} :=
  ⟨cycle72, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle72_ok : OrbitValid cycle72 := checkedCycle72.property

private def cycle73 : Orbit := (580103632733625, 419068727639434, [
  (13846140,16372449255034,1), (27563675,211420664087387,0), (38790275,220628658257762,0), (48648600,305503466204809,0),
  (64365840,99244396788409,1), (82328400,360751431227059,1), (101039400,4708989972559,0), (116008200,415999396249309,1),
  (116253815,458194907853437,1), (132848100,443623378760434,0), (179122775,45676769020637,1), (199085040,320236256877409,1),
  (200207700,554119308804934,1), (202078800,170452885039309,0), (211808520,263760559299109,0), (217293215,541066855386812,1),
  (229642475,377164559154137,1), (233887500,29263641093559,0), (235758600,225700850061559,1), (240869075,386372553324512,0),
  (291388775,137756710724387,0), (316964340,513604134455284,1), (318332615,43835170186562,1), (329687820,457128436876984,1),
  (332927195,113815925881412,1), (341908475,469244500857887,0), (353637900,419068727639434,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle73 : {o : Orbit // OrbitValid o} :=
  ⟨cycle73, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle73_ok : OrbitValid cycle73 := checkedCycle73.property

private def cycle74 : Orbit := (580103632733625, 173366930098234, [
  (2245320,61029401219659,0), (55758780,574221609648559,0), (77198855,239263018001762,1), (99168300,142673616196984,1),
  (101039400,339110825164984,0), (116008200,170297598708109,1), (118737275,215322233158787,0), (127718555,570750808135262,0),
  (180483575,556018017462662,1), (189464855,331342959705512,0), (207317880,242733819515059,0), (224157780,270357802026184,0),
  (228757955,73519122935012,1), (233887500,363665476285984,0), (235758600,560102685253984,0), (266928395,568909209301187,0),
  (270296375,49578338092037,1), (289646280,184416523102684,1), (319958100,118118965075984,1), (320816075,381066128225537,1),
  (332042675,390274122395912,1), (353637900,173366930098234,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle74 : {o : Orbit // OrbitValid o} :=
  ⟨cycle74, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle74_ok : OrbitValid cycle74 := checkedCycle74.property

private def cycle75 : Orbit := (580103632733625, 133283645857234, [
  (4116420,217383325946659,0), (41511875,511797808304537,0), (50519700,216155593390609,1), (190477980,175026552762934,1),
  (203949900,81105012225109,1), (228996095,27457314942812,1), (282883775,419717866600787,0), (294110375,428925860771162,0),
  (303091655,204250803014012,0), (353637900,133283645857234,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle75 : {o : Orbit // OrbitValid o} :=
  ⟨cycle75, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle75_ok : OrbitValid cycle75 := checkedCycle75.property

private def cycle76 : Orbit := (580103632733625, 136571348650609, [
  (39130475,382703913749912,1), (48111755,158028855992762,0), (50357075,391911907920287,0), (70727580,368612801744059,1),
  (106278480,40194343000684,0), (109858055,498724640296637,0), (132848100,161125999771609,0), (190689575,216960018683162,0),
  (199670855,572388593659637,1), (252435875,557655802987037,1), (252598500,550931086317484,0), (267567300,382117859860609,0),
  (271683720,466217539950034,1), (308357280,371682133134184,1), (325197180,399306115645309,1), (338880695,570546994825562,0),
  (351229955,406644698592887,1), (353637900,136571348650609,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle76 : {o : Orbit // OrbitValid o} :=
  ⟨cycle76, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle76_ok : OrbitValid cycle76 := checkedCycle76.property

private def cycle77 : Orbit := (580103632733625, 433461829462534, [
  (29230655,440026407103037,1), (38211935,215351349345887,0), (40457255,449234401273412,0), (68482260,197737178700934,0),
  (99958235,556047133649762,1), (126902075,462125593111937,0), (135841860,308233108745434,0), (154552860,532294300224559,0),
  (166153680,241935550718734,0), (189771035,49607454279137,1), (200997635,58815448449512,1), (203201460,418729038789934,1),
  (214802280,128370289284109,0), (231309455,25666669436162,1), (242536055,34874663606537,0), (255592260,117934562557684,1),
  (300872880,462927410807734,0), (315841680,294114184350859,1), (352556735,473175186116387,0), (353637900,433461829462534,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle77 : {o : Orbit // OrbitValid o} :=
  ⟨cycle77, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle77_ok : OrbitValid cycle77 := checkedCycle77.property

private def cycle78 : Orbit := (580103632733625, 160580071263484, [
  (19262795,282951856745312,0), (33679800,215828036285734,0), (71476020,355175681397409,1), (82131755,450537350646137,0),
  (132651455,201921508046012,0), (134896775,435804559973537,1), (143878055,211129502216387,1), (170821895,117207961678562,1),
  (185416475,187188717373412,0), (192349080,398760187137184,0), (224157780,257570943191434,0), (324074520,189431786330659,1),
  (343908180,67272397003684,1), (353637900,160580071263484,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle78 : {o : Orbit // OrbitValid o} :=
  ⟨cycle78, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle78_ok : OrbitValid cycle78 := checkedCycle78.property

private def cycle79 : Orbit := (580103632733625, 568762324567309, [
  (22970975,523255027928387,1), (33679800,43906656855934,0), (81205740,276561976227409,0), (110769120,247710261160234,0),
  (115029095,250698400485287,0), (132848100,13213342954684,1), (165548795,2082557885162,0), (174530075,357511132861637,1),
  (179999820,554643400172734,0), (212700515,272797586494187,0), (236276375,118103284431887,1), (252598500,403018429500559,0),
  (266444640,322151116159,1), (286796075,449591074565387,0), (313739915,355669534027562,1), (326089175,191767237794887,0),
  (328334495,425650289722412,1), (331558920,223155610039234,0), (334926900,344701133088184,1), (353637900,568762324567309,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle79 : {o : Orbit // OrbitValid o} :=
  ⟨cycle79, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle79_ok : OrbitValid cycle79 := checkedCycle79.property

private def cycle80 : Orbit := (580103632733625, 319260864609559, [
  (11600820,28902115103734,0), (16839900,346884847120684,1), (35456315,270177129655187,0), (59032175,115482827592887,0),
  (67359600,429756794654059,0), (148844975,189146780955887,1), (153430200,184210283444059,0), (160071575,198354775126262,0),
  (181870920,501579149182984,1), (261110975,281226722659637,0), (268315740,527361532860034,1), (302649395,257285937816662,0),
  (341942495,579565733779787,0), (353637900,319260864609559,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle80 : {o : Orbit // OrbitValid o} :=
  ⟨cycle80, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle80_ok : OrbitValid cycle80 := checkedCycle80.property

private def cycle81 : Orbit := (580103632733625, 406602146862784, [
  (1122660,60381566056684,0), (24637955,146535241135037,0), (33619235,501963816111512,1), (36673560,312066740046934,1),
  (71789675,417250269744062,0), (81954180,76955955563359,0), (117879300,19866391707034,1), (122309375,168634427143937,1),
  (125677355,229407188668412,0), (130602780,543494326862359,1), (145885235,13940125081637,1), (149313780,187451885607859,1),
  (168399000,102738339240409,0), (187423655,570102972972287,0), (250353180,353195780674609,1), (252598500,240858251796034,1),
  (277236455,63663293601662,1), (324388175,334378322210687,0), (353637900,406602146862784,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle81 : {o : Orbit // OrbitValid o} :=
  ⟨cycle81, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle81_ok : OrbitValid cycle81 := checkedCycle81.property

private def cycle82 : Orbit := (580103632733625, 338271308436934, [
  (19909175,402058899124637,0), (26569620,459202965207859,0), (31135775,411266893295012,0), (70428875,153443056524512,1),
  (84199500,476391220992559,1), (98045640,73694942608159,0), (108599315,68729510157062,1), (144448920,72467210052109,0),
  (149688000,390449942069059,0), (162486995,460990061815037,1), (179999820,324152384042359,0), (182694875,245522998228262,1),
  (202078800,89655465836809,1), (218918700,117279448347934,0), (221987975,567802794191387,1), (228648420,210587122607734,1),
  (263526395,543862009348412,1), (267567300,3714186913309,1), (274752995,553070003518787,0), (284407200,31338169424434,1),
  (319958100,283023343414684,1), (325272695,304454160918662,1), (348398820,20288576419984,0), (353637900,338271308436934,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle82 : {o : Orbit // OrbitValid o} :=
  ⟨cycle82, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle82_ok : OrbitValid cycle82 := checkedCycle82.property

private def cycle83 : Orbit := (1826252177124375, 772569599698367, [
  (7484400,94247362480742,1), (24331775,492725690461831,1), (26195400,1137820035123242,0), (33679800,459497797905617,1),
  (37422000,1033462767858992,0), (43042775,1014512026783081,1), (56133000,250783263377117,1), (61753775,1536298363104331,1),
  (63617400,1398713203283867,1), (80464775,231832522301206,1), (93555000,511676431537742,0), (99175775,753618858622456,1),
  (101039400,1659606371444492,0), (117886775,1275405194943706,0), (127234800,198604629744992,1), (130977000,772569599698367,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle83 : {o : Orbit // OrbitValid o} :=
  ⟨cycle83, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle83_ok : OrbitValid cycle83 := checkedCycle83.property

private def cycle84 : Orbit := (1826252177124375, 326060738775242, [
  (10723775,1387805808894331,1), (18711000,1369633411417742,1), (29434775,83339968091206,1), (37422000,586953906935867,1),
  (48145775,605126304412456,0), (52390800,1056561609624992,0), (66856775,1126912640733706,0), (71101800,273882105143117,1),
  (74844000,847847075096492,1), (82328400,169524837878867,1), (85567775,1648698977054956,1), (89812800,1317454777785617,0),
  (93555000,65167570614617,0), (104278775,344233136251831,1), (112266000,1108740243257117,1), (122989775,866019472573081,1),
  (130977000,326060738775242,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle84 : {o : Orbit // OrbitValid o} :=
  ⟨cycle84, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle84_ok : OrbitValid cycle84 := checkedCycle84.property

private def cycle85 : Orbit := (1826252177124375, 528381843886367, [
  (8342375,1046479173869956,0), (11226600,424024576622117,0), (18711000,1571954516528867,1), (37422000,789275012046992,1),
  (45764375,263799669388081,0), (48648600,684917744782742,1), (56133000,6595507565117,1), (64475375,785586005709331,1),
  (74844000,1050168180207617,0), (82328400,371845942989992,1), (101897375,2906501227456,1), (120608375,524692837548706,0),
  (123492600,1206704081103992,1), (130977000,528381843886367,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle85 : {o : Orbit // OrbitValid o} :=
  ⟨cycle85, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle85_ok : OrbitValid cycle85 := checkedCycle85.property

private def cycle86 : Orbit := (1826252177124375, 773807037650117, [
  (13445375,546348001704331,1), (18711000,1817379710292617,0), (32156375,1068134338025581,1), (56133000,252020701328867,0),
  (63617400,1399950641235617,0), (69578375,285454833543706,1), (86070600,1191236106707117,0), (88289375,807241169864956,0),
  (107000375,1329027506186206,1), (130977000,773807037650117,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle86 : {o : Orbit // OrbitValid o} :=
  ⟨cycle86, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle86_ok : OrbitValid cycle86 := checkedCycle86.property

private def cycle87 : Orbit := (1826252177124375, 803711788150742, [
  (7484400,125389550933117,0), (11226600,699354520886492,1), (18548375,851582696469331,1), (48648600,960247689047117,0),
  (74681375,590689528308706,1), (74844000,1325498124471992,1), (86070600,1221140857207742,1), (93392375,1112475864629956,0),
  (93555000,542818619990117,1), (104781600,438461352725867,1), (112103375,1634262200951206,1), (112266000,1586391292632617,0),
  (130814375,329796360148081,1), (130977000,803711788150742,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle87 : {o : Orbit // OrbitValid o} :=
  ⟨cycle87, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle87_ok : OrbitValid cycle87 := checkedCycle87.property

private def cycle88 : Orbit := (1826252177124375, 449185814974367, [
  (3742200,1023150784927742,1), (11226600,344828547710117,1), (22453200,240471280445867,1), (29937600,1388401220352617,0),
  (50186975,314328385751206,1), (67359600,1649294388513242,1), (68897975,836114722072456,0), (78586200,1544937121248992,1),
  (87608975,1357901058393706,0), (104781600,83935379549492,1), (106319975,53435217590581,0), (116008200,1805830289409617,1),
  (125030975,575221553911831,1), (130977000,449185814974367,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle88 : {o : Orbit // OrbitValid o} :=
  ⟨cycle88, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle88_ok : OrbitValid cycle88 := checkedCycle88.property

private def cycle89 : Orbit := (1826252177124375, 1245064657608242, [
  (7484400,566742420390617,0), (11226600,1140707390343992,1), (15146375,1461020887706206,0), (33857375,156555046903081,1),
  (44906400,827635588551242,1), (52568375,678341383224331,1), (56133000,723278321286992,1), (67359600,618921054022742,0),
  (71279375,1200127719545581,0), (89990375,1721914055866831,0), (123492600,97134717701492,1), (127412375,939234551384956,1),
  (130977000,1245064657608242,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle89 : {o : Orbit // OrbitValid o} :=
  ⟨cycle89, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle89_ok : OrbitValid cycle89 := checkedCycle89.property

private def cycle90 : Orbit := (1826252177124375, 1684148890820867, [
  (517775,1208377305890581,1), (7484400,1005826653603242,1), (19228775,1730163642211831,0), (33679800,1371077089028117,0),
  (44906400,1266719821763867,0), (52390800,588397584546242,0), (56133000,1162362554499617,0), (56650775,947484137729956,0),
  (63617400,484040317281992,0), (75361775,1469270474051206,1), (93555000,1423255722660242,0), (94072775,164804633248081,0),
  (112266000,640576218178367,1), (112783775,686590969569331,0), (130977000,1684148890820867,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle90 : {o : Orbit // OrbitValid o} :=
  ⟨cycle90, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle90_ok : OrbitValid cycle90 := checkedCycle90.property

private def cycle91 : Orbit := (1826252177124375, 1041712354203992, [
  (14968800,1511320056893117,1), (32836775,1084633510715581,1), (37422000,1302605522364617,1), (51547775,1606419847036831,0),
  (70258775,301954006233706,0), (93555000,780819186043367,1), (112266000,1824391858685867,1), (119750400,1146069621468242,0),
  (126391775,41060838073081,1), (130977000,1041712354203992,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle91 : {o : Orbit // OrbitValid o} :=
  ⟨cycle91, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle91_ok : OrbitValid cycle91 := checkedCycle91.property

private def cycle92 : Orbit := (1826252177124375, 1648469429878742, [
  (2558975,1711602072935581,1), (11226600,1544112162614492,0), (18711000,865789925396867,1), (21269975,407136232132456,1),
  (29937600,761432658132617,0), (39980975,928922568453706,1), (41164200,657075390868367,1), (78586200,917968559028992,1),
  (93555000,1387576261718117,1), (96113975,668029400293081,1), (104781600,1283218994453867,0), (114824975,1189815736614331,0),
  (123492600,500539489971992,0), (130977000,1648469429878742,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle92 : {o : Orbit // OrbitValid o} :=
  ⟨cycle92, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle92_ok : OrbitValid cycle92 := checkedCycle92.property

private def cycle93 : Orbit := (1826252177124375, 1024181983220867, [
  (7484400,345859746003242,0), (12424775,669060598586206,1), (14968800,1493789685909992,0), (26195400,1389432418645742,0),
  (37422000,1285075151381492,1), (44906400,606752914163867,0), (49846775,1712633271228706,0), (68557775,408167430425581,1),
  (74844000,1545968319542117,1), (87268775,929953766746831,0), (101039400,84966577842617,0), (105979775,1451740103068081,1),
  (124690775,147274262264956,0), (130977000,1024181983220867,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle93 : {o : Orbit // OrbitValid o} :=
  ⟨cycle93, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle93_ok : OrbitValid cycle93 := checkedCycle93.property


private def arc94_0 : List Point := [
  (1701000,1465753394001833,1), (7654500,1673812814320583,0), (20079275,258970669349269,1), (30965675,2694163636180894,1),
  (34537775,1745412679527394,1), (59705100,127524907907333,0), (80464775,806961574060519,1), (80967600,2618111420696708,1),
  (88622100,2056896914344208,1), (119587775,2240145225334894,0), (124173000,2827299093265583,1), (126894600,2781889973134208,0),
  (130133975,1300687185064144,0), (134896775,498087355908019,1), (137788475,744931963792894,1), (143904600,1646843946019208,0),
  (157860275,2740215738777394,0), (160744500,790500488174333,1), (166868100,972076309976708,1), (188130600,1823239512866708,1),
  (191710175,1616500761142144,0), (211441775,2633213751184894,0), (229642475,2020766887281019,1), (237296975,1969449607517269,1),
  (257368775,2577529043356144,1), (261954000,922554528417458,1), (269608500,1244106419703083,0), (280332275,1036372864919269,0),
  (283564175,622364947846519,1), (292912200,1651356955019708,1), (294790775,2270595904343644,0), (295641275,1942614188406769,1),
  (299383475,2492024507239144,0), (306180000,846731124511208,0), (310602600,1671471387607958,1), (321489000,2877039246228083,1),
  (330844500,789893900943083,0), (341568275,1886929480578019,1), (350576100,1627190519726708,1), (367423475,1601493793041019,1),
  (367763675,2832283548736519,0), (373539600,321875456799833,0), (390386975,1573651439126644,1), (401953775,38840163128644,1),
  (407729700,799708482344708,0), (411812100,1425196971720458,1), (415384200,1499588829760958,0), (418113275,1499866168317394,1)
]

set_option maxRecDepth 4096 in
private def checkedArc94_0 : {xs : List Point // Path 2900518163668125 (0,1352260923034958,0) xs} :=
  ⟨arc94_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc94_0_ok : Path 2900518163668125 (0,1352260923034958,0) arc94_0 := checkedArc94_0.property

private def arc94_1 : List Point := [
  (419466600,2629515260644208,1), (427121100,807205900522958,1), (428652000,568853513875583,1), (430353000,1060674440973083,1),
  (459617675,1585928764687144,1), (463189775,889396778787394,0), (466924500,537189660404333,1), (476280000,1350562478787458,1),
  (476620200,2180361679392833,0), (479349275,2098203813222394,1), (482233500,928074472221833,1), (491929200,2319027520456583,0),
  (496011600,43997846164208,0), (497890175,1581561336622144,1), (506054975,1358676924371644,0), (514552500,2579993479084958,1),
  (516771275,1791270674209894,0), (563201100,428392174607333,0), (563548775,1407604250444269,0), (570855600,749944065892958,0),
  (572556600,1241764992990458,1), (574087500,1633960033227458,0), (574945475,1149040377251644,1), (582599975,2737146407387269,1),
  (585661775,2464400524728019,0), (589396500,385421535145583,0), (597051000,706973426431208,1), (599092200,263060758857833,0),
  (609475775,1225810057238644,0), (643835975,2704936625407894,0), (658287000,252760907671208,1), (658634675,125570005452769,0),
  (662206775,690132873321769,1), (662709600,573063229260458,0), (663057275,1497136525776769,0), (666799475,2046546844609144,1),
  (681257975,2398003486395394,1), (682951500,2718113391640583,1), (683291700,1782379796969708,0), (698260500,1343465408181833,0),
  (710337600,598115281911083,0), (716638775,1390134538184269,1), (719530475,2267526572953519,0), (723442775,1162361032849894,1),
  (731600100,566512087162958,0), (736873200,123848989285958,1), (740955600,1379884905546083,0), (751842000,2585452764166208,0)
]

set_option maxRecDepth 4096 in
private def checkedArc94_1 : {xs : List Point // Path 2900518163668125 (418113275,1499866168317394,1) xs} :=
  ⟨arc94_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc94_1_ok : Path 2900518163668125 (418113275,1499866168317394,1) arc94_1 := checkedArc94_1.property

private def arc94_2 : List Point := [
  (757795500,523541447701208,1), (759836700,2097380546157833,0), (762565775,1334449830355519,0), (765457475,1707403923617269,1),
  (773452175,1751891031157144,1), (782800200,918174968607833,0), (784678775,499603823986144,1), (785181600,1304061501639833,1),
  (788413500,2566405925104958,1), (808492775,774327181019269,0), (842002475,942012155226019,0), (849997175,2373703601911519,1),
  (859005000,277267031813708,0), (871082100,288573817804208,0), (872620475,358414580040394,0), (880274975,1189863697914769,1),
  (884187275,336917128564894,0), (903578675,2771139555826519,1), (910885500,1910199858338708,1), (926201975,251412592447894,1),
  (934196675,1683104039133394,1), (945926100,994520037532958,0), (953580600,1442181414195458,0), (958513500,1178594998728083,0),
  (964467000,1134435448293083,0), (969237275,2218854013518019,1), (972979475,2768264332350394,0), (980123675,2257966758189019,1),
  (993554100,136805692545458,0), (996786000,2155807028271833,0), (997126200,2733387258123458,1), (1004780700,532749441871583,0),
  (1019749500,93835053083708,1), (1044931775,2159772417194269,0), (1057178975,2077664769572269,0), (1064833475,2152456975185394,0),
  (1067895275,366397268003644,0), (1072487975,713935356276019,0), (1073331000,831384467560583,1), (1080142475,2806479327919144,0),
  (1086946475,687063541931644,1), (1088640000,2861692589277458,0), (1102595675,301904913577144,1), (1106670600,1315526000310458,0),
  (1118414975,532141163070394,1), (1119258000,238506107736833,0), (1126912500,1316714911283708,0), (1129634100,1523524761906083,1)
]

set_option maxRecDepth 4096 in
private def checkedArc94_2 : {xs : List Point // Path 2900518163668125 (751842000,2585452764166208,0) xs} :=
  ⟨arc94_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc94_2_ok : Path 2900518163668125 (751842000,2585452764166208,0) arc94_2 := checkedArc94_2.property

private def arc94_3 : List Point := [
  (1131335100,2393674145134208,1), (1136785775,1165636603898644,0), (1140520500,1089669310626833,1), (1144943100,1662190602969833,0),
  (1145290775,912447093574894,0), (1149032975,1461857412407269,1), (1154298600,2475563421352958,0), (1157530500,2350703505672458,0),
  (1157870700,1919407852509083,0), (1163831675,1783008956120269,0), (1184916600,2879004588857333,0), (1194109475,2616920818153519,1),
  (1198872275,2192649445128019,0), (1201763975,1808946626128519,0), (1217923475,2513315719056019,1), (1233232475,771257849629144,0),
  (1234075500,521843003453708,0), (1240036475,2435126624947894,0), (1242070200,538208726952833,0), (1248031175,1092409393342144,0),
  (1249384500,912727815271208,1), (1259257775,2740640349839269,1), (1263850475,944317186704769,0), (1266912275,2815432555452394,1),
  (1278308975,1926321255375394,1), (1280002500,2072825895036833,1), (1283071775,1502049882349894,1), (1290726275,1450732602586144,1),
  (1292079600,2084132681027333,1), (1293610500,80247499103708,1), (1295651700,2662962480575333,0), (1305184775,2684955642010519,1),
  (1305687600,848211197355458,0), (1306035275,2356973926073644,0), (1325929500,2488823418228083,0), (1335802775,966372698433019,0),
  (1341238500,1618613376276833,1), (1354853975,2674243311506644,0), (1366420775,2778855345408019,1), (1367271275,811450319571769,0),
  (1374578100,337222113750458,1), (1379511000,73635698283083,0), (1408435475,1053927499391644,0), (1413198275,2395188921642394,0),
  (1416940475,44081076806644,0), (1418123700,1628427957678458,0), (1428159600,822552557473583,0), (1439393675,440024826132769,1)
]

set_option maxRecDepth 4096 in
private def checkedArc94_3 : {xs : List Point // Path 2900518163668125 (1129634100,1523524761906083,1) xs} :=
  ⟨arc94_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc94_3_ok : Path 2900518163668125 (1129634100,1523524761906083,1) arc94_3 := checkedArc94_3.property

private def arc94_4 : List Point := [
  (1446700500,2601891278133083,0), (1448401500,2210945807592458,0), (1455212975,670261075626019,1), (1456056000,514745932848083,0),
  (1462009500,218367411659333,0), (1466432100,1799764587017333,0), (1477666175,1066204824952144,0), (1485320675,1014887545188394,0),
  (1487014200,108562991058458,0), (1497050100,59344503114833,0), (1520361275,920090092688644,0), (1532941200,650669999626583,1),
  (1537023600,1023939518248583,1), (1538554500,2298900956123708,1), (1546556675,1865444160847144,1), (1552332600,1288714844689208,1),
  (1561518000,2885228173849958,0), (1573942775,1821963988111144,1), (1577684975,2371374306943519,0), (1584481500,2462679508561208,0),
  (1584488975,2521929257739769,1), (1588401275,1795092173766769,0), (1599797975,527652417559144,0), (1600138175,2767318056269644,0),
  (1611867600,1729885737977333,1), (1615957475,223145627471644,0), (1623101675,1478380848586519,1), (1626673775,2295162687209269,1),
  (1641982775,2823075554566144,0), (1647758700,303459468459083,1), (1657291775,1333236655893019,1), (1681105775,2742945381318019,1),
  (1699299000,1358812065132458,0), (1701000000,967866594591833,1), (1710873275,1604563124431144,0), (1741491275,642637093114894,1),
  (1747267200,952568464619708,1), (1749648600,1716783453782333,0), (1752880500,2600799421116833,1), (1762576200,2604548130205958,0),
  (1765305275,2052345818539894,1), (1768189500,1352260923034958,0)
]

set_option maxRecDepth 4096 in
private def checkedArc94_4 : {xs : List Point // Path 2900518163668125 (1439393675,440024826132769,1) xs} :=
  ⟨arc94_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc94_4_ok : Path 2900518163668125 (1439393675,440024826132769,1) arc94_4 := checkedArc94_4.property

private def cycle94 : Orbit := (2900518163668125, 1352260923034958, (arc94_0 ++ (arc94_1 ++ (arc94_2 ++ (arc94_3 ++ arc94_4)))))

set_option maxRecDepth 4096 in
private lemma cycle94_ok : OrbitValid cycle94 :=
  ⟨by decide, by decide, (joinPath arc94_0_ok (joinPath arc94_1_ok (joinPath arc94_2_ok (joinPath arc94_3_ok arc94_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc95_0 : List Point := [
  (16839900,1037676497531573,0), (18711000,1955406583178948,1), (80464775,1170687215996839,0), (89812800,2022931873761698,0),
  (252598500,650940742375823,0), (419126400,1114409782284698,1), (426610800,1884811961206073,0), (473395775,1815246807923089,1),
  (522036900,2280755710532198,1), (523908000,297967632511448,1), (776506500,2369766320845823,1)
]

set_option maxRecDepth 4096 in
private def checkedArc95_0 : {xs : List Point // Path 2900518163668125 (0,1479660217709573,0) xs} :=
  ⟨arc95_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc95_0_ok : Path 2900518163668125 (0,1479660217709573,0) arc95_0 := checkedArc95_0.property

private def arc95_1 : List Point := [
  (860706000,159847719955823,1), (924323400,2357488995285323,0), (1178793000,2446499605598948,0), (1259257775,203847828107464,1),
  (1261121400,2219369082729698,0), (1365903000,1402926932956448,1), (1448231400,1175796410087198,0), (1455723275,526127624070589,0),
  (1605403800,2851651349095448,0)
]

set_option maxRecDepth 4096 in
private def checkedArc95_1 : {xs : List Point // Path 2900518163668125 (776506500,2369766320845823,1) xs} :=
  ⟨arc95_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc95_1_ok : Path 2900518163668125 (776506500,2369766320845823,1) arc95_1 := checkedArc95_1.property

private def arc95_2 : List Point := [
  (1768189500,1479660217709573,0)
]

set_option maxRecDepth 4096 in
private def checkedArc95_2 : {xs : List Point // Path 2900518163668125 (1605403800,2851651349095448,0) xs} :=
  ⟨arc95_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc95_2_ok : Path 2900518163668125 (1605403800,2851651349095448,0) arc95_2 := checkedArc95_2.property

private def cycle95 : Orbit := (2900518163668125, 1479660217709573, (arc95_0 ++ (arc95_1 ++ arc95_2)))

set_option maxRecDepth 4096 in
private lemma cycle95_ok : OrbitValid cycle95 :=
  ⟨by decide, by decide, (joinPath arc95_0_ok (joinPath arc95_1_ok arc95_2_ok rfl) rfl), by decide +kernel⟩


private def arc96_0 : List Point := [
  (179122775,118501004670589,0), (233887500,193998581075198,1), (252598500,669744946544573,1), (402286500,1575197706631448,0),
  (407899800,1427869799905448,1), (486486000,2265797269409573,1), (505197000,2741543634878948,1), (589396500,531625033988948,1)
]

set_option maxRecDepth 4096 in
private def checkedArc96_0 : {xs : List Point // Path 2900518163668125 (0,1498464421878323,0) xs} :=
  ⟨arc96_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc96_0_ok : Path 2900518163668125 (0,1498464421878323,0) arc96_0 := checkedArc96_0.property

private def arc96_1 : List Point := [
  (907483500,2818276919632073,0), (964984775,1407620188523089,1), (991683000,608358318742073,1), (1075882500,1298957881520198,0),
  (1158210900,1071827358650948,0), (1161450275,1729899984486214,1), (1165695300,1842229537572323,0), (1418293800,1013510062238573,0)
]

set_option maxRecDepth 4096 in
private def checkedArc96_1 : {xs : List Point // Path 2900518163668125 (589396500,531625033988948,1) xs} :=
  ⟨arc96_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc96_1_ok : Path 2900518163668125 (589396500,531625033988948,1) arc96_1 := checkedArc96_1.property

private def arc96_2 : List Point := [
  (1554381275,2374459576412464,0), (1747607400,104987970761573,0), (1755091800,875390149682948,0), (1768189500,1498464421878323,1)
]

set_option maxRecDepth 4096 in
private def checkedArc96_2 : {xs : List Point // Path 2900518163668125 (1418293800,1013510062238573,0) xs} :=
  ⟨arc96_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc96_2_ok : Path 2900518163668125 (1418293800,1013510062238573,0) arc96_2 := checkedArc96_2.property

private def cycle96 : Orbit := (2900518163668125, 1498464421878323, (arc96_0 ++ (arc96_1 ++ arc96_2)))

set_option maxRecDepth 4096 in
private lemma cycle96_ok : OrbitValid cycle96 :=
  ⟨by decide, by decide, (joinPath arc96_0_ok (joinPath arc96_1_ok arc96_2_ok rfl) rfl), by decide +kernel⟩


private def arc97_0 : List Point := [
  (86070600,182776717297073,1), (149688000,2380417992626573,0), (252598500,646245757205948,0), (270296375,2443246568436214,0),
  (486486000,2242298080070948,1), (589396500,508125844650323,0), (591267600,1425855930297698,0), (663227375,187287996694339,0),
  (830768400,2874580346436698,1)
]

set_option maxRecDepth 4096 in
private def checkedArc97_0 : {xs : List Point // Path 2900518163668125 (0,1474965232539698,0) xs} :=
  ⟨arc97_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc97_0_ok : Path 2900518163668125 (0,1474965232539698,0) arc97_0 := checkedArc97_0.property

private def arc97_1 : List Point := [
  (1012265100,1978335580520198,0), (1075882500,1275458692181573,1), (1077753600,2193188777828948,1), (1449089375,1476407180546839,0),
  (1645554875,1798686976509964,1)
]

set_option maxRecDepth 4096 in
private def checkedArc97_1 : {xs : List Point // Path 2900518163668125 (830768400,2874580346436698,1) xs} :=
  ⟨arc97_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc97_1_ok : Path 2900518163668125 (830768400,2874580346436698,1) arc97_1 := checkedArc97_1.property

private def arc97_2 : List Point := [
  (1683990000,784365669761573,1), (1768189500,1474965232539698,0)
]

set_option maxRecDepth 4096 in
private def checkedArc97_2 : {xs : List Point // Path 2900518163668125 (1645554875,1798686976509964,1) xs} :=
  ⟨arc97_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc97_2_ok : Path 2900518163668125 (1645554875,1798686976509964,1) arc97_2 := checkedArc97_2.property

private def cycle97 : Orbit := (2900518163668125, 1474965232539698, (arc97_0 ++ (arc97_1 ++ arc97_2)))

set_option maxRecDepth 4096 in
private lemma cycle97_ok : OrbitValid cycle97 :=
  ⟨by decide, by decide, (joinPath arc97_0_ok (joinPath arc97_1_ok arc97_2_ok rfl) rfl), by decide +kernel⟩


private def arc98_0 : List Point := [
  (97644875,2806289026339339,0), (294110375,228050658634339,1), (608107500,2723503730621573,1), (687041375,872610250560589,1)
]

set_option maxRecDepth 4096 in
private def checkedArc98_0 : {xs : List Point // Path 2900518163668125 (0,314078589373448,0) xs} :=
  ⟨arc98_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc98_0_ok : Path 2900518163668125 (0,314078589373448,0) arc98_0 := checkedArc98_0.property

private def arc98_1 : List Point := [
  (928065600,126849374575823,0), (933678900,2880039631517948,1), (1010394000,2800237015374698,1)
]

set_option maxRecDepth 4096 in
private def checkedArc98_1 : {xs : List Point // Path 2900518163668125 (687041375,872610250560589,1) xs} :=
  ⟨arc98_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc98_1_ok : Path 2900518163668125 (687041375,872610250560589,1) arc98_1 := checkedArc98_1.property

private def arc98_2 : List Point := [
  (1768189500,314078589373448,1)
]

set_option maxRecDepth 4096 in
private def checkedArc98_2 : {xs : List Point // Path 2900518163668125 (1010394000,2800237015374698,1) xs} :=
  ⟨arc98_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc98_2_ok : Path 2900518163668125 (1010394000,2800237015374698,1) arc98_2 := checkedArc98_2.property

private def cycle98 : Orbit := (2900518163668125, 314078589373448, (arc98_0 ++ (arc98_1 ++ arc98_2)))

set_option maxRecDepth 4096 in
private lemma cycle98_ok : OrbitValid cycle98 :=
  ⟨by decide, by decide, (joinPath arc98_0_ok (joinPath arc98_1_ok arc98_2_ok rfl) rfl), by decide +kernel⟩


private def arc99_0 : List Point := [
  (233887500,2685592028668448,0), (338669100,1869149878895198,1), (392768375,1445835184091839,0), (570685500,2547472116112823,0),
  (785699375,2090394776018089,0)
]

set_option maxRecDepth 4096 in
private def checkedArc99_0 : {xs : List Point // Path 2900518163668125 (0,1089539705803448,0) xs} :=
  ⟨arc99_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc99_0_ok : Path 2900518163668125 (0,1089539705803448,0) arc99_0 := checkedArc99_0.property

private def arc99_1 : List Point := [
  (1264863600,764190578450198,0), (1414551600,1669643338537073,1), (1504364400,2212914994589198,0), (1515591000,1918259181137198,1),
  (1571561375,478995796202464,1), (1601661600,626070665894573,0)
]

set_option maxRecDepth 4096 in
private def checkedArc99_1 : {xs : List Point // Path 2900518163668125 (785699375,2090394776018089,0) xs} :=
  ⟨arc99_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc99_1_ok : Path 2900518163668125 (785699375,2090394776018089,0) arc99_1 := checkedArc99_1.property

private def arc99_2 : List Point := [
  (1768026875,801275592165589,1), (1768189500,1089539705803448,1)
]

set_option maxRecDepth 4096 in
private def checkedArc99_2 : {xs : List Point // Path 2900518163668125 (1601661600,626070665894573,0) xs} :=
  ⟨arc99_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc99_2_ok : Path 2900518163668125 (1601661600,626070665894573,0) arc99_2 := checkedArc99_2.property

private def cycle99 : Orbit := (2900518163668125, 1089539705803448, (arc99_0 ++ (arc99_1 ++ arc99_2)))

set_option maxRecDepth 4096 in
private lemma cycle99_ok : OrbitValid cycle99 :=
  ⟨by decide, by decide, (joinPath arc99_0_ok (joinPath arc99_1_ok arc99_2_ok rfl) rfl), by decide +kernel⟩


private def arc100_0 : List Point := [
  (13097700,2071143426901448,1), (265696200,1242423951567698,1), (480539975,249705822789964,0), (497712600,1920746188785323,0),
  (583783200,628557673542698,1), (677005475,571985618753089,1), (750311100,1092026713451573,0), (752182200,2009756799098948,1)
]

set_option maxRecDepth 4096 in
private def checkedArc100_0 : {xs : List Point // Path 2900518163668125 (0,1448069154706073,0) xs} :=
  ⟨arc100_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc100_0_ok : Path 2900518163668125 (0,1448069154706073,0) arc100_0 := checkedArc100_0.property

private def arc100_1 : List Point := [
  (920581200,490437760987073,1), (1069936475,1216545210679339,1), (1358418600,600933691031573,0), (1462867475,1861104802605589,1)
]

set_option maxRecDepth 4096 in
private def checkedArc100_1 : {xs : List Point // Path 2900518163668125 (752182200,2009756799098948,1) xs} :=
  ⟨arc100_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc100_1_ok : Path 2900518163668125 (752182200,2009756799098948,1) arc100_1 := checkedArc100_1.property

private def arc100_2 : List Point := [
  (1695216600,462813778475948,1), (1768189500,1448069154706073,0)
]

set_option maxRecDepth 4096 in
private def checkedArc100_2 : {xs : List Point // Path 2900518163668125 (1462867475,1861104802605589,1) xs} :=
  ⟨arc100_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc100_2_ok : Path 2900518163668125 (1462867475,1861104802605589,1) arc100_2 := checkedArc100_2.property

private def cycle100 : Orbit := (2900518163668125, 1448069154706073, (arc100_0 ++ (arc100_1 ++ arc100_2)))

set_option maxRecDepth 4096 in
private lemma cycle100_ok : OrbitValid cycle100 :=
  ⟨by decide, by decide, (joinPath arc100_0_ok (joinPath arc100_1_ok arc100_2_ok rfl) rfl), by decide +kernel⟩


private def arc101_0 : List Point := [
  (84199500,1494921952447823,0), (342588875,1694232655288714,1), (525779100,540359890118948,0), (539054375,2016512451251839,0),
  (849479400,2679683869036073,1)
]

set_option maxRecDepth 4096 in
private def checkedArc101_0 : {xs : List Point // Path 2900518163668125 (0,804322389669698,0) xs} :=
  ⟨arc101_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc101_0_ok : Path 2900518163668125 (0,804322389669698,0) arc101_0 := checkedArc101_0.property

private def arc101_1 : List Point := [
  (931985375,2661072043178089,0), (1012265100,1307692737650198,0), (1030976100,1783439103119573,0), (1102077900,1850964393702323,1),
  (1324916375,405113471436214,1)
]

set_option maxRecDepth 4096 in
private def checkedArc101_1 : {xs : List Point // Path 2900518163668125 (849479400,2679683869036073,1) xs} :=
  ⟨arc101_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc101_1_ok : Path 2900518163668125 (849479400,2679683869036073,1) arc101_1 := checkedArc101_1.property

private def arc101_2 : List Point := [
  (1768189500,804322389669698,0)
]

set_option maxRecDepth 4096 in
private def checkedArc101_2 : {xs : List Point // Path 2900518163668125 (1324916375,405113471436214,1) xs} :=
  ⟨arc101_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc101_2_ok : Path 2900518163668125 (1324916375,405113471436214,1) arc101_2 := checkedArc101_2.property

private def cycle101 : Orbit := (2900518163668125, 804322389669698, (arc101_0 ++ (arc101_1 ++ arc101_2)))

set_option maxRecDepth 4096 in
private lemma cycle101_ok : OrbitValid cycle101 :=
  ⟨by decide, by decide, (joinPath arc101_0_ok (joinPath arc101_1_ok arc101_2_ok rfl) rfl), by decide +kernel⟩


private def arc102_0 : List Point := [
  (84199500,1085196541227698,0), (155301300,1152721831810448,0), (233887500,1990649301314573,1), (337315775,1858557136234339,0),
  (576298800,1705201482032948,0), (730246775,2503116728160589,1), (739084500,333210350647073,0)
]

set_option maxRecDepth 4096 in
private def checkedArc102_0 : {xs : List Point // Path 2900518163668125 (0,394596978449573,0) xs} :=
  ⟨arc102_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc102_0_ok : Path 2900518163668125 (0,394596978449573,0) arc102_0 := checkedArc102_0.property

private def arc102_1 : List Point := [
  (1261121400,1134305843469698,1), (1495008900,2730358166334698,1), (1515591000,1223316453783323,1), (1516108775,891717748344964,1)
]

set_option maxRecDepth 4096 in
private def checkedArc102_1 : {xs : List Point // Path 2900518163668125 (739084500,333210350647073,0) xs} :=
  ⟨arc102_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc102_1_ok : Path 2900518163668125 (739084500,333210350647073,0) arc102_1 := checkedArc102_1.property

private def arc102_2 : List Point := [
  (1712574275,1213997544308089,0), (1766318400,2377385056470323,0), (1768189500,394596978449573,1)
]

set_option maxRecDepth 4096 in
private def checkedArc102_2 : {xs : List Point // Path 2900518163668125 (1516108775,891717748344964,1) xs} :=
  ⟨arc102_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc102_2_ok : Path 2900518163668125 (1516108775,891717748344964,1) arc102_2 := checkedArc102_2.property

private def cycle102 : Orbit := (2900518163668125, 394596978449573, (arc102_0 ++ (arc102_1 ++ arc102_2)))

set_option maxRecDepth 4096 in
private lemma cycle102_ok : OrbitValid cycle102 :=
  ⟨by decide, by decide, (joinPath arc102_0_ok (joinPath arc102_1_ok arc102_2_ok rfl) rfl), by decide +kernel⟩


private def arc103_0 : List Point := [
  (101039400,636419044059698,0), (168399000,1769002327015823,0), (258211800,2312273983067948,0), (378990275,1327368697828714,0),
  (575455775,1649648493791839,0)
]

set_option maxRecDepth 4096 in
private def checkedArc103_0 : {xs : List Point // Path 2900518163668125 (0,387803201459573,0) xs} :=
  ⟨arc103_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc103_0_ok : Path 2900518163668125 (0,387803201459573,0) arc103_0 := checkedArc103_0.property

private def arc103_1 : List Point := [
  (926194500,2183362064682698,1), (968386775,2294208085718089,0), (1345320900,1818111629257823,0), (1361317775,38249513976214,0),
  (1365903000,311069916706448,1)
]

set_option maxRecDepth 4096 in
private def checkedArc103_1 : {xs : List Point // Path 2900518163668125 (575455775,1649648493791839,0) xs} :=
  ⟨arc103_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc103_1_ok : Path 2900518163668125 (575455775,1649648493791839,0) arc103_1 := checkedArc103_1.property

private def arc103_2 : List Point := [
  (1768189500,387803201459573,0)
]

set_option maxRecDepth 4096 in
private def checkedArc103_2 : {xs : List Point // Path 2900518163668125 (1365903000,311069916706448,1) xs} :=
  ⟨arc103_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc103_2_ok : Path 2900518163668125 (1365903000,311069916706448,1) arc103_2 := checkedArc103_2.property

private def cycle103 : Orbit := (2900518163668125, 387803201459573, (arc103_0 ++ (arc103_1 ++ arc103_2)))

set_option maxRecDepth 4096 in
private lemma cycle103_ok : OrbitValid cycle103 :=
  ⟨by decide, by decide, (joinPath arc103_0_ok (joinPath arc103_1_ok arc103_2_ok rfl) rfl), by decide +kernel⟩


private def arc104_0 : List Point := [
  (245801975,2480187730819339,0), (263825100,2247454071536573,0), (415384200,1170118753602698,0), (420997500,1022790846876698,0),
  (432224100,728135033424698,1), (602494200,126546080960198,0), (684822600,2799933721759073,1)
]

set_option maxRecDepth 4096 in
private def checkedArc104_0 : {xs : List Point // Path 2900518163668125 (0,470311196654198,0) xs} :=
  ⟨arc104_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_0_ok : Path 2900518163668125 (0,470311196654198,0) arc104_0 := checkedArc104_0.property

private def arc104_1 : List Point := [
  (1031663975,868788751003714,1), (1171308600,666748405622198,0), (1178793000,1437150584543573,0), (1228129475,1191068546966839,0),
  (1515591000,1299030671987948,1)
]

set_option maxRecDepth 4096 in
private def checkedArc104_1 : {xs : List Point // Path 2900518163668125 (684822600,2799933721759073,1) xs} :=
  ⟨arc104_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_1_ok : Path 2900518163668125 (684822600,2799933721759073,1) arc104_1 := checkedArc104_1.property

private def arc104_2 : List Point := [
  (1621060475,1835628138893089,0), (1768189500,470311196654198,0)
]

set_option maxRecDepth 4096 in
private def checkedArc104_2 : {xs : List Point // Path 2900518163668125 (1515591000,1299030671987948,1) xs} :=
  ⟨arc104_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc104_2_ok : Path 2900518163668125 (1515591000,1299030671987948,1) arc104_2 := checkedArc104_2.property

private def cycle104 : Orbit := (2900518163668125, 470311196654198, (arc104_0 ++ (arc104_1 ++ arc104_2)))

set_option maxRecDepth 4096 in
private lemma cycle104_ok : OrbitValid cycle104 :=
  ⟨by decide, by decide, (joinPath arc104_0_ok (joinPath arc104_1_ok arc104_2_ok rfl) rfl), by decide +kernel⟩


private def arc105_0 : List Point := [
  (400415400,2192618585831573,1), (419126400,2668364951300948,1), (452133275,926111244356839,0), (505197000,1376176436058323,0),
  (570685500,1591029633367073,0), (648598775,1248391040319964,1)
]

set_option maxRecDepth 4096 in
private def checkedArc105_0 : {xs : List Point // Path 2900518163668125 (0,133097223057698,0) xs} :=
  ⟨arc105_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_0_ok : Path 2900518163668125 (0,133097223057698,0) arc105_0 := checkedArc105_0.property

private def arc105_1 : List Point := [
  (905612400,535179635164073,0), (1041529775,1892950632246214,0), (1094593500,409337048168948,1), (1160082000,624190245477698,0),
  (1431391500,271217135613323,0), (1434460775,2537510224172464,0), (1496880000,486070332922073,0)
]

set_option maxRecDepth 4096 in
private def checkedArc105_1 : {xs : List Point // Path 2900518163668125 (648598775,1248391040319964,1) xs} :=
  ⟨arc105_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_1_ok : Path 2900518163668125 (648598775,1248391040319964,1) arc105_1 := checkedArc105_1.property

private def arc105_2 : List Point := [
  (1502493300,338742426196073,0), (1579208400,258939810052823,0), (1683990000,2343015823947698,0), (1766318400,2115885301078448,1),
  (1768189500,133097223057698,1)
]

set_option maxRecDepth 4096 in
private def checkedArc105_2 : {xs : List Point // Path 2900518163668125 (1496880000,486070332922073,0) xs} :=
  ⟨arc105_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc105_2_ok : Path 2900518163668125 (1496880000,486070332922073,0) arc105_2 := checkedArc105_2.property

private def cycle105 : Orbit := (2900518163668125, 133097223057698, (arc105_0 ++ (arc105_1 ++ arc105_2)))

set_option maxRecDepth 4096 in
private lemma cycle105_ok : OrbitValid cycle105 :=
  ⟨by decide, by decide, (joinPath arc105_0_ok (joinPath arc105_1_ok arc105_2_ok rfl) rfl), by decide +kernel⟩


private def arc106_0 : List Point := [
  (1878575,387032194590121,0), (2993760,56112589868222,1), (5465880,2115924305730122,1), (5892935,3150272388779596,0),
  (6664055,3118250244450421,1), (6913535,606718678957471,1), (8618400,1624551444400772,0), (10137960,710098547368097,0),
  (10568880,990474488613497,0), (13721400,3214659212399522,0), (13808255,1749643869814921,0), (14084280,1863555710125997,1),
  (16098935,1868905389742471,1), (16261560,1617759284976722,1), (16983455,331471230556546,1), (18824400,659968561011647,0),
  (19160735,1098600264778096,0), (19342175,2091534226572871,0), (20865600,581391251075522,1), (23107055,791798148607546,1),
  (24014255,1325821371340546,1), (24857280,1297977819623372,1), (25352375,1198791490938121,0), (25446960,1621471598831972,0),
  (26304935,158766140423971,1), (26535600,569566843981022,0), (26898480,361856009124497,1), (27352080,2567657904671747,0),
  (28527575,1495707852805246,0), (29960280,1887617003632247,1), (31570560,814043335315097,1), (33475680,188064723456497,1),
  (33517175,573885325304371,0), (33630575,68941894437496,0), (35154000,460122331804022,0), (36374855,2027379943429921,0),
  (37599575,690204492768871,0), (37762200,1352246348462897,1), (39323255,1904942332759546,0), (39640775,319591826219746,1),
  (40619880,2414215598654747,0), (41277600,2225327569975397,1), (41681975,1521144077368996,0), (42815975,2903293522920871,1),
  (44539655,1545397861223296,1), (44743775,2608852036957246,1), (45560255,1574477653089421,1), (46289880,1401922607570372,1)
]

set_option maxRecDepth 4096 in
private def checkedArc106_0 : {xs : List Point // Path 3287253918823875 (0,1162299622869272,0) xs} :=
  ⟨arc106_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_0_ok : Path 3287253918823875 (0,1162299622869272,0) arc106_0 := checkedArc106_0.property

private def arc106_1 : List Point := [
  (46580855,2318177862091171,1), (46784975,1952391203553871,1), (47401200,2275443807021272,1), (47737535,2055758520456721,1),
  (47968200,1245207965636522,0), (48331080,2609662048478372,0), (49442400,3054410997647897,1), (49778735,1399297687053346,1),
  (51483600,117352019169272,1), (51982560,1028738819943722,1), (55063175,2394706524751621,0), (56586600,1993307954022272,1),
  (59194800,2027887470118397,1), (64248575,369639316712746,1), (67900055,2576252421583921,1), (68330975,771806651031496,1),
  (69854400,553548897161147,1), (70054655,1557772240740796,0), (70190735,2838438024938596,1), (70961855,948402796056796,0),
  (71075255,2730244700023921,0), (71442000,413030943084647,1), (72916200,792993140824772,0), (73415160,1704379941599222,0),
  (76314335,2584144525853971,0), (76382375,2652781084244371,0), (76495775,2433685820231746,0), (76907880,1509579709372622,1),
  (78019200,953860074552272,0), (78536975,1634300903401246,1), (80396735,2414615526464221,0), (80464775,1482783500864746,1),
  (82668600,1195710447566522,0), (83526575,712478375900371,1), (84547175,1884950835183496,1), (85163400,2465390532614897,0),
  (85730400,720534274094522,1), (86701775,1152318821194621,1), (88312055,1585683341208046,1), (89155080,3181977101162747,0),
  (89446055,3110756870187046,0), (90175680,2785378237626872,0), (92394455,2845395176089546,1), (97814975,1834215879161746,1),
  (101039400,1631907325558397,0), (101897375,1807610963199121,1), (103534200,2901587410606772,1), (103938575,2294542797212746,1)
]

set_option maxRecDepth 4096 in
private def checkedArc106_1 : {xs : List Point // Path 3287253918823875 (46289880,1401922607570372,1) xs} :=
  ⟨arc106_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_1_ok : Path 3287253918823875 (46289880,1401922607570372,1) arc106_1 := checkedArc106_1.property

private def arc106_2 : List Point := [
  (104891135,1254517446698596,1), (104959175,3038243006214496,1), (105662255,936647135515171,1), (106074360,1304687483183972,1),
  (106958880,1218231818288372,1), (107113775,2591459159079871,1), (107163000,824479062041522,0), (107816855,1776180039224671,1),
  (108724055,166342010550796,1), (111699000,14644669174022,1), (112628880,1063483327766747,1), (113218560,243584439558347,0),
  (113827055,1169285470444171,1), (114076535,1945007823775096,0), (115123680,2333163412815122,0), (115327800,2654031073703897,0),
  (119410200,3068572787540147,0), (121402175,711790910371621,1), (121905000,1050998953764647,0), (122105255,2183297125350421,1),
  (122472000,2164624363786772,0), (123329975,417349424407996,1), (127344335,2037196951180471,1), (127506960,2552024938547972,0),
  (128364935,2495048993327971,0), (129249455,957614834142046,0), (130432680,2101143796861997,1), (130568760,3220241432492972,0),
  (131608175,2717677830158371,0), (132020280,2675246259921122,0), (132197855,2121493974315796,0), (132609960,1283651038004222,0),
  (133698600,2947303868268647,1), (135172800,897556647747647,1), (135509135,2412759369536596,1), (138570935,784909744009471,1),
  (140185080,1646316603040997,0), (140680175,2198022636976246,1), (141205680,2678958573776372,0), (141496655,1306572336535546,0),
  (143904600,410556067181147,1), (144558455,2965976629832296,0), (144762575,2028493637586496,1), (144875975,2238170623855246,1),
  (144925200,442729453926647,0), (145896575,695085498022996,1), (146486255,384749809034671,0), (146762280,900828983664497,1)
]

set_option maxRecDepth 4096 in
private def checkedArc106_2 : {xs : List Point // Path 3287253918823875 (103938575,2294542797212746,1) xs} :=
  ⟨arc106_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_2_ok : Path 3287253918823875 (103938575,2294542797212746,1) arc106_2 := checkedArc106_2.property

private def arc106_3 : List Point := [
  (149978975,1383100999195996,1), (150028200,2604533555633897,1), (150980760,1148151582287597,1), (150999575,1698028957916371,0),
  (153021960,1498346522632847,1), (153947975,2147287680954496,0), (156083760,1023170349160847,0), (156805655,2171541464808796,1),
  (157172400,2258050929143897,0), (158555880,2654209814741372,1), (160166160,1151863896142847,0), (162275400,2990614196579897,1),
  (163658880,957063663916247,0), (163749600,1369639226340272,1), (164267375,1790218085321746,0), (165133080,1194101778229247,0),
  (167832000,640788272759522,1), (167918855,2853438522775921,1), (168194880,3005710939591247,1), (168852600,3245595161193272,0),
  (169873200,3277768547938772,1), (170893800,1023156599850272,1), (171230135,1429614916871221,1), (171411575,564535794113371,1),
  (172432175,2165780503677871,0), (173021855,3284685648960796,1), (173135255,2350969967812546,1), (173433960,2713510591251347,0),
  (176563800,153787692193022,1), (177380280,3009423253446497,1), (178238255,2496368927143171,1), (178555775,1768562921166121,1),
  (179421480,501136525249247,1), (183708000,1665318150255647,0), (184070880,1457607315399122,0), (185545080,122480512013747,1),
  (186202800,2934998235304022,1), (187586280,2759460787192997,0), (187722360,162532253718722,0), (188761775,3059829423817246,1),
  (189351455,176860233140671,0), (190689575,2765387937853621,1), (191305800,1523700251333147,1), (191392655,1950108817998421,0),
  (192893400,2097802714392272,0), (196495655,809191026484921,0), (196926575,2434923258183496,1), (197338680,17848258537997,1)
]

set_option maxRecDepth 4096 in
private def checkedArc106_3 : {xs : List Point // Path 3287253918823875 (146762280,900828983664497,1) xs} :=
  ⟨arc106_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_3_ok : Path 3287253918823875 (146762280,900828983664497,1) arc106_3 := checkedArc106_3.property

private def arc106_4 : List Point := [
  (198359280,478793895564872,0), (199988375,1807542216646246,0), (200037600,1036699670766647,1), (201598655,2383830820086796,1),
  (204909935,960007214182096,1), (205091375,94928091424246,1), (205503480,418159435929122,1), (207722255,2844157738137796,1),
  (207998280,1687839520977497,1), (209060375,2288355607453996,1), (210697200,2563766849779022,0), (211060080,2070207848068247,0),
  (212080680,2531153485095122,0), (213142775,260813523511621,1), (213759000,3089059260296897,0), (214326000,57886250932397,1),
  (214979855,3257393267469421,1), (215278560,745365528992972,1), (216204575,2920686400798246,1), (217338575,443885593817746,0),
  (217928255,1562790739100671,0), (218359175,758813552538121,0), (220082855,2402323642810171,0), (220218935,3111293093299471,1),
  (220381560,2907169630700222,1), (220903200,1599183966389897,0), (221420975,2561141929261996,1), (222490800,2602058679730397,0),
  (224301335,654978759075721,1), (224369375,2295780235164496,0), (224463960,2178318677119472,0), (227956680,1983518444892872,0),
  (228977280,1301071414502747,1), (229430880,219619391226122,0), (230451480,3253198529941247,0), (230606375,1965315555494371,0),
  (231309455,1150036435639171,0), (232216655,2827452325789171,0), (233513280,348312938208122,1), (234171000,2303286160935647,1),
  (234507335,2517941595435346,1), (235758600,1162299622869272,0)
]

set_option maxRecDepth 4096 in
private def checkedArc106_4 : {xs : List Point // Path 3287253918823875 (197338680,17848258537997,1) xs} :=
  ⟨arc106_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc106_4_ok : Path 3287253918823875 (197338680,17848258537997,1) arc106_4 := checkedArc106_4.property

private def cycle106 : Orbit := (3287253918823875, 1162299622869272, (arc106_0 ++ (arc106_1 ++ (arc106_2 ++ (arc106_3 ++ arc106_4)))))

set_option maxRecDepth 4096 in
private lemma cycle106_ok : OrbitValid cycle106 :=
  ⟨by decide, by decide, (joinPath arc106_0_ok (joinPath arc106_1_ok (joinPath arc106_2_ok (joinPath arc106_3_ok arc106_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc107_0 : List Point := [
  (25174800,1941115452281758,1), (33679800,2872604802756133,0), (80464775,2714184286949669,0), (110224800,2020914335580508,1),
  (130977000,2037746664642133,0), (144762575,3772622079602294,0), (184728600,1816403917170133,1), (208882800,1908989659303633,1),
  (230655600,2096969175845758,0), (238140000,2032749319067758,1), (239500800,1106558741361133,1), (273358175,942125546276294,1),
  (324550800,3165306472112383,1), (370477800,3775696538696758,0), (398034000,3779123289947758,1), (401953775,2729176323672794,0),
  (437157000,3743269318525258,0), (466251575,1973577672827294,1), (467775000,2940838400582758,0), (506217600,3120711112082008,1),
  (566433000,2334176512442758,0), (590247000,885501556493383,0), (594847175,792205179045044,0), (659307600,1582242581685133,0),
  (676657800,1688233901629258,0), (719523000,1290445193909008,0), (723442775,2084518744578419,0), (728028000,2551759352292133,1),
  (780759000,1169794993613383,1), (787740575,3472781345139794,1)
]

set_option maxRecDepth 4096 in
private def checkedArc107_0 : {xs : List Point // Path 3792985290950625 (0,3161594158257133,0) xs} :=
  ⟨arc107_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_0_ok : Path 3792985290950625 (0,3161594158257133,0) arc107_0 := checkedArc107_0.property

private def arc107_1 : List Point := [
  (865809000,3558367532273383,0), (867169800,2302352146658008,0), (875674800,3233841497132383,1), (881118000,2992239669347758,1),
  (882478800,3715173131184883,0), (887922000,3638483707354633,1), (897787800,2489395652441758,1), (916336175,3445795679038169,1),
  (950178600,2039856654995758,0), (972972000,2398983359018383,0), (980796600,907600929144508,1), (989641800,2061051746066758,0),
  (1020259800,2907744867668008,1), (1042032600,1611512748620758,0), (1044931775,3253897608982169,1), (1109229575,3487773381862919,1),
  (1133886600,1018256438291383,0), (1178793000,632937297623383,1), (1195122600,732693834041383,1), (1203967800,3205443882598633,0),
  (1217916000,102346114337758,1), (1225740600,2074124167505758,1), (1233225000,2009904310727758,0), (1237825175,3130962907852544,0),
  (1265203800,2260231662531133,0), (1285956000,627939952049008,1), (1294461000,2878728534158383,1), (1326439800,2964143482007383,0),
  (1341748800,1078716387446758,0), (1365562800,2268639894767383,0), (1366420775,2279415221979044,1), (1371006000,3016512490709008,0),
  (1423737000,2129285343893383,0), (1430718575,2843115802768544,1), (1432242000,1246738250869633,0), (1484973000,2338459951506508,0),
  (1559314175,1496830905031919,0), (1607445000,2591896762778383,0), (1615950000,1214612457891508,1)
]

set_option maxRecDepth 4096 in
private def checkedArc107_1 : {xs : List Point // Path 3792985290950625 (787740575,3472781345139794,1) xs} :=
  ⟨arc107_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_1_ok : Path 3792985290950625 (787740575,3472781345139794,1) arc107_1 := checkedArc107_1.property

private def arc107_2 : List Point := [
  (1687909775,2459319662656544,0), (1692495000,527834394670258,1), (1702360800,3171731630708008,1), (1723113000,3353476363724008,1),
  (1745226000,3598504942759633,0), (1748287800,3617209293338008,0), (1752207575,219509376221669,0), (1821771000,3241551687447133,1),
  (1880803175,3490771789207544,0), (1922130000,2755222707820258,0), (1937439000,704883209305258,1), (1984726800,1543469525863633,1),
  (2005479000,570827431199008,0), (2006499600,1401624234497008,0), (2008540800,94794569914258,1), (2009398775,2309399295425294,0),
  (2020788000,994173991999633,1), (2073696575,3038012280169169,0), (2098353600,3117141579528883,1), (2131012800,3646479460273633,1),
  (2151765000,3663311789335258,1), (2161630800,700187290924258,0), (2173878000,2918865944644633,1), (2202292175,1196990170569419,1),
  (2205516600,3441969041863258,0), (2250423000,3056649901195258,1), (2275597800,1176521579402383,0), (2330887775,1170004504467794,1),
  (2342277000,1473919167139633,0), (2345338800,997886305854883,1), (2395185575,3217916720846669,0), (2419842600,2277587523033883,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_2 : {xs : List Point // Path 3792985290950625 (1615950000,1214612457891508,1) xs} :=
  ⟨arc107_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_2_ok : Path 3792985290950625 (1615950000,1214612457891508,1) arc107_2 := checkedArc107_2.property

private def arc107_3 : List Point := [
  (2523781175,1211982207292544,0), (2542314600,552075486853258,0), (2627704800,3657346703824258,1), (2652376775,855171733282169,0),
  (2663766000,3602788381823383,0), (2666827800,158332249359883,0), (2682136800,1900978041795508,1), (2687580000,3143587849600258,1),
  (2716674575,3067996353615419,0), (2741331600,448559042812633,1), (2794743000,2478940888208383,0), (2810052000,1253163409465258,1),
  (2811412800,2305921679211133,1), (2816856000,745020619791508,0), (2845270175,567324628198169,1), (2865844800,1868852248817383,1),
  (2886597000,1390947366015883,1), (2893401000,1377541788205258,1), (2918575800,321975486184258,1), (2933884800,745322046984883,0),
  (2942389800,1182074185596133,1), (2973865775,3014025021412169,1), (3038163575,1928601562657919,1), (3095479800,3436590946149883,1),
  (3124056600,3446252480927008,0), (3131541000,3382032624149008,0), (3154674600,2643821562984508,0), (3162159000,2579601706206508,0),
  (3163519800,2807797956180508,1), (3166759175,1736703492601919,1), (3185292600,2665952664813883,0), (3194137800,356242998694258,0),
  (3214890000,702900135664633,0), (3223395000,2294039101956508,0), (3240064800,2450844700868008,0), (3248569800,413910780163633,0),
  (3260817000,1972939818066508,1), (3263878800,1991644168644883,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_3 : {xs : List Point // Path 3792985290950625 (2419842600,2277587523033883,0) xs} :=
  ⟨arc107_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_3_ok : Path 3792985290950625 (2419842600,2277587523033883,0) arc107_3 := checkedArc107_3.property

private def arc107_4 : List Point := [
  (3295354775,1214980614637169,0), (3359652575,1613768791472294,0), (3413907000,929208499532758,0), (3429216000,527993040561508,0),
  (3437721000,1129657583127133,0), (3439081800,203467005420508,0), (3468339000,492139069139008,1), (3488248175,762221105598794,0),
  (3491472600,3546913298925133,1), (3522090600,3569044400754508,1), (3536379000,3161594158257133,0)
]

set_option maxRecDepth 4096 in
private def checkedArc107_4 : {xs : List Point // Path 3792985290950625 (3263878800,1991644168644883,0) xs} :=
  ⟨arc107_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc107_4_ok : Path 3792985290950625 (3263878800,1991644168644883,0) arc107_4 := checkedArc107_4.property

private def cycle107 : Orbit := (3792985290950625, 3161594158257133, (arc107_0 ++ (arc107_1 ++ (arc107_2 ++ (arc107_3 ++ arc107_4)))))

set_option maxRecDepth 4096 in
private lemma cycle107_ok : OrbitValid cycle107 :=
  ⟨by decide, by decide, (joinPath arc107_0_ok (joinPath arc107_1_ok (joinPath arc107_2_ok (joinPath arc107_3_ok arc107_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle108 : Orbit := (5478756531373125, 5332819982952754, [
  (1878575,925306183200272,0), (3742200,2567352400450129,1), (35558375,2177593390371272,1), (44906400,5019748181160004,1),
  (74844000,4811033646631504,1), (80464775,2021057489474897,0), (114144575,3273344696645897,1), (130977000,1680315628704004,1),
  (134719200,4393604577574504,1), (136597775,455698480511147,1), (170277575,1707985687682147,1), (172141200,4132711409413879,0),
  (213305400,1106350658750629,1), (224532000,3767460973989004,0), (248863775,2803736993956772,0), (260090375,1394913885889397,0),
  (299376000,3245674637667754,1), (303118200,480207055165129,1), (304996775,1238377984993022,1), (338676575,2490665192164022,1),
  (340540200,219313887004504,0), (355509000,114956619740254,0), (359251200,2828245568610754,0), (392931000,5332819982952754,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle108 : {o : Orbit // OrbitValid o} :=
  ⟨cycle108, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle108_ok : OrbitValid cycle108 := checkedCycle108.property

private def cycle109 : Orbit := (5478756531373125, 6680798962129, [
  (10723775,3233746682189897,1), (21950375,1824923574122522,1), (26195400,2563433846936254,0), (37422000,5224544162174629,0),
  (56133000,2354719312407754,0), (66856775,1668387673226147,0), (93555000,2093826144247129,0), (122989775,103028664262397,1),
  (138461400,1780754342454379,0), (149688000,4441864657692754,1), (153430200,1676397075190129,1), (156669575,1355315871433397,0),
  (179122775,4016426186671772,1), (190349375,2607603078604397,0), (224532000,3920078321371504,1), (250727400,998074837972504,0),
  (291388775,885708168744272,1), (302615375,4955641592050022,1), (347521775,4799105691153647,0), (374220000,2876505648729004,1),
  (392931000,6680798962129,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle109 : {o : Orbit // OrbitValid o} :=
  ⟨cycle109, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle109_ok : OrbitValid cycle109 := checkedCycle109.property

private def cycle110 : Orbit := (5478756531373125, 3666609780921379, [
  (22453200,3510073880025004,0), (45764375,2976359588225897,0), (56133000,535891762993879,1), (108523800,170641327569004,0),
  (124350575,4072110894500522,1), (145945800,5388504690781504,1), (158030375,5324398101671522,0), (164656800,2518679841014629,0),
  (205821000,4971075621724504,1), (214163375,3759039092707772,1), (224532000,2101250771957629,1), (236616575,941392876573022,1),
  (247843175,5011326299878772,1), (270296375,2193680083744022,1), (276922800,1736000336532754,1), (292749575,4854790398982397,0),
  (326429375,628321074780272,1), (374220000,1057678099315129,0), (392931000,3666609780921379,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle110 : {o : Orbit // OrbitValid o} :=
  ⟨cycle110, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle110_ok : OrbitValid cycle110 := checkedCycle110.property

private def cycle111 : Orbit := (5478756531373125, 541047754459504, [
  (41164200,2993443535169379,1), (74844000,19261418138254,1), (92031575,2086022981941772,1), (112266000,5237124781350754,0),
  (181844375,1772951180149022,0), (294110375,4120989693594647,0), (333055800,958476823516504,0), (350243375,2555630684630897,1),
  (383923175,3807917891801897,0), (392931000,541047754459504,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle111 : {o : Orbit // OrbitValid o} :=
  ⟨cycle111, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle111_ok : OrbitValid cycle111 := checkedCycle111.property

private def cycle112 : Orbit := (5478756531373125, 3552146770384504, [
  (22290575,916644117538022,0), (33517175,4986577540843772,0), (78423575,4830041639947397,0), (108523800,56178317032129,1),
  (112103375,603572315745272,1), (149688000,2508574097742004,1), (168399000,5117505779348254,0), (190689575,1699323622019897,0),
  (224369375,2951610829190897,1), (246822575,133964613056147,1), (276922800,1621537325995879,1), (314344800,1360644157835254,1),
  (318087000,4073933106705754,1), (333055800,3969575839441504,1), (336635375,5299649342636522,1), (359251200,1047572356042504,1),
  (392768375,3734290333672772,1), (392931000,3552146770384504,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle112 : {o : Orbit // OrbitValid o} :=
  ⟨cycle112, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle112_ok : OrbitValid cycle112 := checkedCycle112.property

private def cycle113 : Orbit := (5478756531373125, 4323689333300629, [
  (14968800,4219332066036379,1), (20249375,2262357890066147,1), (67359600,3854081630611504,1), (87608975,4766932304408147,0),
  (89812800,3697545729715129,0), (166195175,383927079309647,1), (179625600,3071402126129629,1), (183367800,305934543627004,0),
  (188648375,3045037394548022,1), (198336600,201577276362754,0), (222328175,4297324601719022,1), (244781375,1479678385584272,1),
  (258211800,5262904738678879,1), (291891600,2288722621647754,1), (300914375,5393075907993647,1), (334594175,1166606583791522,0),
  (366735600,1766936285326504,1), (390727175,5080004106200897,1), (392931000,4323689333300629,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle113 : {o : Orbit // OrbitValid o} :=
  ⟨cycle113, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle113_ok : OrbitValid cycle113 := checkedCycle113.property

private def cycle114 : Orbit := (5478756531373125, 312121733385754, [
  (177575,2172643638564272,0), (56310575,607284629600522,1), (97297200,5112556027541254,1), (112443575,4520682152009897,0),
  (146123375,294212827807772,1), (179803175,1546500034978772,1), (202256375,4207610350217147,1), (276922800,3860268820370254,1),
  (295633800,990443970603379,1), (321829200,3547197018577504,0), (336798000,3442839751313254,0), (348202175,2329179539460647,1),
  (351766800,3338482484049004,1), (392931000,312121733385754,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle114 : {o : Orbit // OrbitValid o} :=
  ⟨cycle114, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle114_ok : OrbitValid cycle114 := checkedCycle114.property

private def cycle115 : Orbit := (5478756531373125, 1992768711520879, [
  (517775,570161491048022,1), (26195400,4549521759495004,0), (34197575,1822448698219022,0), (56650775,4483559013457397,0),
  (146463575,4170487211664647,0), (149688000,949196038878379,1), (168399000,3558127720484629,1), (168916775,1352840995529897,0),
  (172141200,792660137982004,0), (180143375,5422774418835647,0), (205821000,3297234552324004,1), (228274200,3140698651427629,1),
  (292409375,2292056400908147,0), (306860400,5332201263976879,1), (321829200,5227843996712629,1), (336798000,5123486729448379,0),
  (337315775,2135520500011772,1), (370995575,3387807707182772,0), (392931000,1992768711520879,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle115 : {o : Orbit // OrbitValid o} :=
  ⟨cycle115, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle115_ok : OrbitValid cycle115 := checkedCycle115.property

private def cycle116 : Orbit := (5478756531373125, 3371480829429004, [
  (14125775,3236840277069272,0), (116008200,5302090273817629,0), (168399000,4936839838392754,0), (182524775,4019519781551147,1),
  (246985200,1649585919568879,0), (249884375,1045337664520022,0), (280665000,4154160333910879,1), (294790775,888801763623647,1),
  (325571400,3841088532118129,0), (328470575,2141088970794647,0), (350923775,4802199286033022,1), (355509000,3632373997589629,0),
  (392931000,3371480829429004,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle116 : {o : Orbit // OrbitValid o} :=
  ⟨cycle116, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle116_ok : OrbitValid cycle116 := checkedCycle116.property

private def cycle117 : Orbit := (5478756531373125, 2022054743045629, [
  (10043375,2219047561754897,1), (11226600,4683165058284004,1), (33679800,4526629157387629,1), (77402975,4723621976096897,1),
  (99856175,1905975759962147,0), (112266000,1239375238563754,1), (127234800,1135017971299504,1), (133535975,3158262967133147,1),
  (145945800,3743949652905754,0), (168399000,3587413752009379,0), (212122175,4254014273407772,0), (234575375,1436368057273022,0),
  (245801975,27544949205647,0), (314344800,5309308661869504,0), (324388175,1123296255480272,0), (366735600,4944058226444629,0),
  (380521175,5036693777889647,1), (392931000,2022054743045629,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle117 : {o : Orbit // OrbitValid o} :=
  ⟨cycle117, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle117_ok : OrbitValid cycle117 := checkedCycle117.property

private def cycle118 : Orbit := (5478756531373125, 2466088728065254, [
  (31135775,4273194561659897,1), (56133000,4814127241510879,1), (64815575,46725237457772,0), (93555000,4553234073350254,0),
  (120948575,3960122759867147,1), (177081575,2394763750903397,1), (194594400,1109444253630004,0), (199534775,5055874066141772,0),
  (224532000,900729719101504,1), (228274200,3614018667972004,0), (255667775,3490515057178022,1), (265696200,3353125499811379,0),
  (289347575,4742802264349022,0), (318087000,2987875064386504,0), (321829200,222407481883879,1), (323027375,516332940146897,0),
  (340540200,2831339163490129,1), (392931000,2466088728065254,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle118 : {o : Orbit // OrbitValid o} :=
  ⟨cycle118, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle118_ok : OrbitValid cycle118 := checkedCycle118.property


private def arc119_0 : List Point := [
  (6981575,8594076569971,1), (11268095,9361026372101296,0), (16711295,8033667929190796,0), (25719120,7580061563719247,0),
  (28414175,6037391777495971,1), (32904815,2155301435265871,1), (35218175,1805560222169596,1), (44267495,7638306503606671,0),
  (50527175,109032790320346,1), (51438240,6691333626772397,1), (59576495,6799323572320171,0), (62638295,2086541133080296,1),
  (64297800,3674336156610722,1), (68217575,82840353674971,1), (69442295,6001382333100046,1), (71959775,135018987307096,0),
  (72504095,8148955898362171,1), (80464775,526461859377346,1), (90016920,8359647473321747,0), (90874895,7313685280930921,1),
  (91079015,510746397390121,0), (93392375,8307677939639971,1), (94140815,4373408963777746,0), (114688895,6008600721151921,0),
  (115736040,610563531872897,0), (123329975,8725107008696971,0), (123874295,9021143414687296,0), (124010375,4914623075941471,0),
  (124554695,7783292983620046,1), (128595600,9599189069589722,0), (136801895,6940597738478296,0), (145306895,9047129611674046,1),
  (154314720,3565194129266372,1), (163133375,7915822588252471,0), (180033840,532604940912647,1), (181504175,1935284967444721,0),
  (185790695,6999994760162296,0), (188172095,8670329755366171,0), (188308175,704859164087971,1), (188852495,572123319796921,1),
  (192118415,1919569505457496,0), (192893400,8663685978066722,1), (194976095,150775697226046,0), (196813175,8385430290941596,0),
  (199874975,4101420101983096,0), (200555375,8437608924573721,0), (210489215,5372021390839996,1), (212802575,2878418926336846,1)
]

set_option maxRecDepth 4096 in
private def checkedArc119_0 : {xs : List Point // Path 9861761756471625 (0,5038611498415097,0) xs} :=
  ⟨arc119_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc119_0_ok : Path 9861761756471625 (0,5038611498415097,0) arc119_0 := checkedArc119_0.property

private def arc119_1 : List Point := [
  (218612520,6917413540557122,1), (219674615,8384564084375371,0), (228111575,324346993924846,1), (243284495,2734339900821421,0),
  (244169015,5841629093529121,0), (244331640,25874099671022,0), (247230815,9275519409635371,1), (257191200,2582915883167222,1),
  (258593495,1037812468972171,1), (264172775,9324645696319846,1), (268663415,5442555354089746,1), (273358175,331565381976721,1),
  (274787015,8880157984051246,0), (282910320,8983316201003747,0), (283768295,1115977299591046,1), (283972415,8033750425054246,0),
  (285605375,2061503638523221,1), (286830095,8408817868229671,1), (289891895,1980946427864296,0), (307582295,7957565495158171,1),
  (308629440,1663004509836272,0), (311528615,6780844498907371,0), (316223375,3813715778201221,1), (319965575,3865894411833346,0),
  (320714015,9793387192442746,0), (321489000,2504957292206972,1), (326089175,7732269292076221,0), (329150975,1733170101992221,1),
  (329695295,2029206507982546,0), (338200295,1991877129771421,1), (347208120,7619040859199372,1), (354189695,9348033273607921,1),
  (360313295,1208785145972296,0), (369702815,6851378462157121,1), (372016175,6501637249060846,0), (372927240,2442590419438772,0),
  (384263375,3515080752512221,1), (385786800,1998226450965347,1), (387189095,3337590902299546,0), (401953775,6919066318117846,1),
  (402498095,783518969887546,1), (411505920,3682132015706747,0), (414200975,3932509821569221,0), (414881375,5696065142471596,1),
  (436313975,1863101086925971,1), (437225040,7509898831855022,1), (438695375,5248525083255346,0), (450084600,3635356861130597,0)
]

set_option maxRecDepth 4096 in
private def checkedArc119_1 : {xs : List Point // Path 9861761756471625 (212802575,2878418926336846,1) xs} :=
  ⟨arc119_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc119_1_ok : Path 9861761756471625 (212802575,2878418926336846,1) arc119_1 := checkedArc119_1.property

private def arc119_2 : List Point := [
  (454004375,4409542151968846,1), (454684775,5744325222589846,1), (460127975,3559422279116596,1), (460672295,3855458685106921,1),
  (461352695,2617608254039671,0), (466251575,2280530155982971,1), (473055575,7910460357128221,0), (475803720,2746628924183747,0),
  (479179175,3201390231743596,0), (500475695,8191441268038921,1), (501360215,2294513204837746,0), (501522840,1000356486674147,1),
  (514382400,4414942770733097,0), (516465095,6543380155966546,1), (518982575,5393511563268721,0), (522044375,6683540627968096,1),
  (524970095,3504645025785796,0), (525854615,1466667215116996,0), (530549375,6646211249756971,1), (537353375,3271924194993346,1),
  (540101520,6527620585755872,0), (541163615,4915406786644246,1), (543340895,1383057657510421,1), (547287215,206336661259621,1),
  (549600575,7574495953228096,0), (564909575,5020424020816096,1), (565820640,3066259147120772,1), (578680200,9482251183149347,0),
  (586342175,6332726968646971,0), (588723575,6287972962725346,0), (598589375,5490031723505221,1), (604399320,6449661994795622,1),
  (604576895,3601165186022296,1), (607094375,7596563596700971,1), (608523215,5854622192022496,0), (630118440,1701983805316397,1),
  (635875295,4973071395195796,1), (638256695,4070772888711421,0), (638392775,4680747303060721,1), (641318495,6218346453973546,0),
  (642978000,2972708837968472,0), (654246095,6281662029171421,1), (656763575,8561971438724596,1), (659144975,2514405928863721,1),
  (659689295,5383075836542296,0), (668697120,5942931153553997,1), (672821015,1216086029887621,1), (678196175,8587957635711346,1)
]

set_option maxRecDepth 4096 in
private def checkedArc119_2 : {xs : List Point // Path 9861761756471625 (450084600,3635356861130597,0) xs} :=
  ⟨arc119_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc119_2_ok : Path 9861761756471625 (450084600,3635356861130597,0) arc119_2 := checkedArc119_2.property

private def arc119_3 : List Point := [
  (691191815,5097310165551496,1), (694416240,7626836718295397,0), (695886575,6846676197940471,0), (700173095,7194891237562921,1),
  (702010175,5567784074806846,1), (707275800,5038611498415097,0)
]

set_option maxRecDepth 4096 in
private def checkedArc119_3 : {xs : List Point // Path 9861761756471625 (678196175,8587957635711346,1) xs} :=
  ⟨arc119_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc119_3_ok : Path 9861761756471625 (678196175,8587957635711346,1) arc119_3 := checkedArc119_3.property

private def cycle119 : Orbit := (9861761756471625, 5038611498415097, (arc119_0 ++ (arc119_1 ++ (arc119_2 ++ arc119_3))))

set_option maxRecDepth 4096 in
private lemma cycle119_ok : OrbitValid cycle119 :=
  ⟨by decide, by decide, (joinPath arc119_0_ok (joinPath arc119_1_ok (joinPath arc119_2_ok arc119_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc120_0 : List Point := [
  (3061800,16407314198033312,0), (5280575,11166365006793091,1), (13041000,6458588052174812,0), (13267800,6427377117169562,0),
  (15535800,3971406515710187,0), (18144000,2183239928878562,1), (25741800,10427739028965812,0), (28981175,14418833169862216,1),
  (29434775,13564725996943216,1), (38556000,13666664121118562,0), (39073775,5419634412313216,1), (44176775,12247198311093841,1),
  (46104575,5044140740509966,1), (48826175,4207220205809716,1), (49846775,7287821986691341,1), (59485775,8432795824824466,1),
  (64071000,11584674767299187,0), (64588775,4541053466570716,0), (69238175,2932659115507216,0), (74503800,15865935094142687,1),
  (74794775,330670835741341,0), (80464775,9663702854051341,1), (80967600,4257117189458687,1), (84483000,5917208948284187,1),
  (86977800,3430027411819562,0), (91173600,9284208868443062,1), (107389800,1335663678482687,1), (111585600,15050669723598062,0),
  (127801800,7102124533637687,0), (131494775,4333438876888216,0), (132678000,714126093939812,1), (132904800,2826776410341437,1),
  (142203600,6549470995075562,1), (145719000,9638803588172312,1), (146236775,8018254110988216,1), (146350175,14950931489114716,1),
  (151906775,13063563626484466,0), (162615600,3740486844603062,1), (166648775,8172933854956966,1), (171234000,9700675485759812,1),
  (172821600,12340680609265562,1), (178782575,12481142830527466,1), (181440000,11154665079066062,1), (181666800,11123454144060812,0),
  (186769800,2560383517950812,1), (188811000,2279485102903562,0), (214503575,7392179253955591,1), (217678775,4271910712065091,1)
]

set_option maxRecDepth 4096 in
private def checkedArc120_0 : {xs : List Point // Path 16436269594119375 (0,392392226484812,0) xs} :=
  ⟨arc120_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc120_0_ok : Path 16436269594119375 (0,392392226484812,0) arc120_0 := checkedArc120_0.property

private def arc120_1 : List Point := [
  (222328175,9809720532357841,1), (227998175,14855030047854091,0), (239841000,15266396406519812,1), (243307175,8896766310177841,0),
  (247779000,2740087007166062,0), (248005800,6281978157838937,0), (252882000,10613285975175437,1), (260253000,6740448918962312,0),
  (263719175,6907584802739716,1), (268255175,1939615159227841,1), (273520800,6343850055426437,0), (285945575,15079762529202466,0),
  (289120775,7671771484498216,1), (293770175,6063377133434716,1), (295974000,395485821364187,1), (324324000,5784184368471062,0),
  (324550800,15043038856228937,0), (324841775,16160595833503216,0), (331872575,7209657156072466,0), (340717775,14851661466763216,1),
  (347230800,488018681533937,0), (350470175,12210006425988466,0), (370882175,1645379912922841,0), (375580800,5162096811505187,0),
  (375871775,10115711439204466,0), (376438775,16194281644411966,0), (380683800,172128271073312,0), (390727175,12157759045803466,1),
  (392931000,11349905289231062,1), (395830175,11124498356092216,1), (401500175,1877399528875966,0), (401953775,2452533190228216,0),
  (428652000,11436525945853562,0), (433074600,13686394381793687,1), (433932575,15843880464408091,1), (442324175,3615999851084716,0),
  (444187800,10727817732265187,0), (452983775,16417020475726966,1), (454344575,991531448528716,1), (457066175,2298472165235341,0),
  (463692600,5899816070406812,0), (473395775,15142459385424466,0), (474579000,6545552441561687,0), (482743800,3992717947101437,0),
  (494991000,6595049959631687,0), (499413600,13132640898385562,0), (502929000,9790389737261687,1), (502993175,13723118054767216,1)
]

set_option maxRecDepth 4096 in
private def checkedArc120_1 : {xs : List Point // Path 16436269594119375 (217678775,4271910712065091,1) xs} :=
  ⟨arc120_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc120_1_ok : Path 16436269594119375 (217678775,4271910712065091,1) arc120_1 := checkedArc120_1.property

private def arc120_2 : List Point := [
  (508258800,14059275684587687,0), (535815000,3835563327229187,0), (538650000,4160047056799187,1), (543753000,11318625607672937,0),
  (549487175,497656212674716,0), (554476775,8967987738956341,1), (561507575,15738698238509341,0), (561556800,8868567209760812,0),
  (564229175,13472536869537841,1), (565249775,1546109890571341,1), (569268000,9236636253853562,0), (570855600,1157335120324937,0),
  (579700800,13517896580697062,0), (581742000,13236998165649812,0), (581919575,14464137148206841,0), (585208175,2554896807459091,0),
  (590764775,4955251447642591,1), (592125575,4536791180292466,1), (595009800,7123435965028937,1), (600403775,13246429457131966,0),
  (607257000,9725767977559187,1), (610609775,9750667243438216,1), (611679600,16263358916313062,1), (612537575,11123054678481841,0),
  (615826175,7789259343361591,1), (616279775,13366735924663216,0), (622792800,3300096426885812,0), (631588775,4549990518444466,1),
  (643155575,3494249705943091,0), (646330775,11807907838222591,1), (650916000,7290765074726687,1), (656650175,12386341334112841,1),
  (658513800,11962162089135812,1), (661122000,15176338422253562,1), (661639775,4420403266275091,1), (663616800,12689156885788937,0),
  (667309775,15897296535991966,0), (668493000,2013435943277312,1), (671959175,8571938847843466,0), (673596000,2740430739930437,1),
  (677062175,4680196489589716,0), (678018600,9992642095819937,1), (678876575,4122249466456216,0), (681534000,12367354271781062,0),
  (681598175,5429190183162841,0), (682051775,13150528015871341,0), (697069800,2368580635429562,1), (719700575,14436294794292466,0)
]

set_option maxRecDepth 4096 in
private def checkedArc120_2 : {xs : List Point // Path 16436269594119375 (502993175,13723118054767216,1) xs} :=
  ⟨arc120_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc120_2_ok : Path 16436269594119375 (502993175,13723118054767216,1) arc120_2 := checkedArc120_2.property

private def arc120_3 : List Point := [
  (723442775,243706446354466,1), (724626000,3578794952241062,0), (740161800,11445531744280187,1), (743401175,1252493363242216,1),
  (750141000,1496805598421687,1), (750367800,3609455914823312,1), (752976000,392048493720437,0), (753607175,4902935320904716,0),
  (760524575,6884829693738091,0), (763182000,10421483092654187,0), (763408800,11819512991920187,1), (765676800,7934301556189562,0),
  (769369775,5236768581665716,0), (774019175,3628374230602216,1), (779008775,12098705756883841,0), (779575775,1026385950836341,1),
  (780759000,5144153961204812,1), (805593600,1011936160994312,0), (806451575,1158585572014966,0), (814729775,14155946351668216,1),
  (815799600,8897509508521187,1), (826005600,8207637850420562,0), (829521000,3436145855025437,1), (830605775,7130048647843216,1),
  (832015800,948964318560812,0), (849997175,7777228696608466,1), (860656775,11288183898487591,0), (865242000,3522766511647937,1),
  (870409175,71083852085341,0), (872839800,8908783943192687,0), (881182175,15517059352040341,1), (887922000,1116293428258562,0),
  (901480775,3736718797933216,1), (906130175,8559908201090341,0), (906697175,8921515069212841,1), (911233175,14672851682735341,0),
  (916789775,12070863402969466,0), (921892775,10322982296122591,0), (926704800,15788595222158312,1), (928065600,12028227526448687,1),
  (931581000,15117560119545437,1), (934026575,5341125848929966,0), (934075800,12630378583080812,1), (938271600,11338355868348062,0),
  (938952000,525416806297937,0), (941787000,6566863872952937,1), (944281800,4079682336488312,1), (953077775,1626543357435091,1)
]

set_option maxRecDepth 4096 in
private def checkedArc120_3 : {xs : List Point // Path 16436269594119375 (719700575,14436294794292466,0) xs} :=
  ⟨arc120_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc120_3_ok : Path 16436269594119375 (719700575,14436294794292466,0) arc120_3 := checkedArc120_3.property

private def arc120_4 : List Point := [
  (964467000,9877354126648562,0), (974850575,3506624085460591,1), (978025775,11105661800604466,1), (982611000,14526683497584812,1),
  (1000365575,1913422722582466,1), (1003087175,1076502187882216,1), (1004610600,10784602384939937,1), (1013860175,9376273516480966,0),
  (1018849775,1410335448643216,0), (1019919600,13680207192034937,1), (1028538000,13923432496106687,0), (1038970800,2483043645966437,1),
  (1043911175,3529722927226591,1), (1044931775,13041908462328841,0), (1054279800,2520166784518937,0), (1060240775,4939783473245716,0),
  (1071630000,1561771090888562,1), (1074465000,6888597740407937,0), (1074982775,2193014953125091,0), (1079568000,3327870034247312,0),
  (1082013575,15395309206898716,0), (1085188775,14418901916415091,1), (1086939000,10888959652204187,1), (1090858775,7315664340605716,1),
  (1095961775,11999366987979466,0), (1110186000,11262940899844187,0), (1110250175,13679807726455966,0), (1110817175,8324451257493466,1),
  (1111773600,8900603103400562,1), (1115806775,358513189655716,0), (1116373775,5722462977727591,1), (1137969000,7439601361701062,1),
  (1140868175,6051002753917216,0), (1141030800,12735217076215187,0), (1143072000,12454318661167937,1), (1146424775,13453700314050091,1),
  (1151074175,3984481374494716,1), (1153504800,299309393892062,0), (1158607800,2455545024816437,0), (1162803600,1163522310083687,0),
  (1163710800,9614123575690187,0), (1178793000,392392226484812,1)
]

set_option maxRecDepth 4096 in
private def checkedArc120_4 : {xs : List Point // Path 16436269594119375 (953077775,1626543357435091,1) xs} :=
  ⟨arc120_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc120_4_ok : Path 16436269594119375 (953077775,1626543357435091,1) arc120_4 := checkedArc120_4.property

private def cycle120 : Orbit := (16436269594119375, 392392226484812, (arc120_0 ++ (arc120_1 ++ (arc120_2 ++ (arc120_3 ++ arc120_4)))))

set_option maxRecDepth 4096 in
private lemma cycle120_ok : OrbitValid cycle120 :=
  ⟨by decide, by decide, (joinPath arc120_0_ok (joinPath arc120_1_ok (joinPath arc120_2_ok (joinPath arc120_3_ok arc120_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc121_0 : List Point := [
  (3239375,38823866067849818,0), (67196975,13839168863382818,1), (71959775,5911935104813693,0), (80464775,31417593686967443,1),
  (179122775,38719508800585568,0), (217565375,12252979648897943,1), (248183375,49190502508635443,0), (270296375,47759199277777943,0),
  (294110375,44568671758849193,1), (392768375,30431974358398568,0), (454684775,23851691810309318,1), (478498775,22805025542787443,1),
  (480539975,40846252160326568,1), (539054375,39928279439786693,0), (557084975,21709274236512818,1), (569672375,31844716019979818,1),
  (577156775,12956050645150568,1), (618320975,7686008648305943,0), (622403375,41624600631977318,1), (646897775,41589333650352443,0),
  (730246775,408429814405568,0), (799987775,48336464082269318,0), (832646975,6841457246236568,0)
]

set_option maxRecDepth 4096 in
private def checkedArc121_0 : {xs : List Point // Path 49308808782358125 (0,1,0) xs} :=
  ⟨arc121_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc121_0_ok : Path 49308808782358125 (0,1,0) arc121_0 := checkedArc121_0.property

private def arc121_1 : List Point := [
  (867347375,26264902055880443,1), (929263775,6821451999349943,0), (939809975,13922695925125943,0), (968386775,17811963407476193,1),
  (998324375,40874919472875443,0), (1031663975,15398340682587818,0), (1142909375,45698865088114193,1), (1152094775,48633449190689318,0),
  (1169444975,44410073461366568,0), (1182032375,22387596473730443,1), (1188836375,13206838070038568,1), (1197341375,21561606640937318,0),
  (1261298975,41597995716014693,0), (1320493775,18108948515896193,1), (1326617375,42218570848817318,1), (1357235375,31991146177603568,1),
  (1357915775,22283239206466193,1), (1366420775,22062562771737443,1), (1419151775,8259973618259318,1), (1434460775,13865567539686818,1),
  (1449089375,31322929683658568,1), (1449769775,10895716455486818,0), (1465078775,37939922890983068,1), (1479707375,33958672520886068,0),
  (1534139375,9821414073709193,1), (1567478975,35797505317186568,0), (1596055775,3241131525619943,0)
]

set_option maxRecDepth 4096 in
private def checkedArc121_1 : {xs : List Point // Path 49308808782358125 (832646975,6841457246236568,0) xs} :=
  ⟨arc121_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc121_1_ok : Path 49308808782358125 (832646975,6841457246236568,0) arc121_1 := checkedArc121_1.property

private def arc121_2 : List Point := [
  (1687909775,429053780268068,1), (1694713775,10543046639238068,0), (1771258775,2125374972458693,1), (1785887375,19582737116430443,1),
  (1810381775,13115886380584943,1), (1825010375,34860971027370443,0), (1831814375,49262686389154193,0), (1847123375,20566500288071693,1),
  (1871617775,29106678312074318,1), (1888967975,12020135074310318,1), (1917544775,13765541305253693,1), (1947482375,36828497370652943,0),
  (1962791375,14563895023791068,0), (2062129775,42171960685968068,1), (2085943775,32549849412818693,1), (2107376375,25819424393250443,1),
  (2108056775,39693991187588693,0), (2122685375,7842544549202318,1), (2168612375,37522493821926068,1), (2215219775,16761172346781818,1),
  (2223044375,30536125386004193,0), (2239033775,4995199822225568,1), (2254342775,2025348738025568,1), (2299589375,2823702456562943,1),
  (2330887775,32197179596569943,1), (2378855975,17746379196033443,1), (2413556375,9299627737387943,0), (2414236775,40325084542981193,1),
  (2438050775,47853863281086818,1)
]

set_option maxRecDepth 4096 in
private def checkedArc121_2 : {xs : List Point // Path 49308808782358125 (1596055775,3241131525619943,0) xs} :=
  ⟨arc121_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc121_2_ok : Path 49308808782358125 (1596055775,3241131525619943,0) arc121_2 := checkedArc121_2.property

private def arc121_3 : List Point := [
  (2486018975,22683756623515943,1), (2514595775,846689088983693,0), (2567326775,49216076226304943,0), (2605769375,16317963320396693,0),
  (2612573375,32863539933587318,1), (2643871775,21503653296863693,1), (2700344975,36846233981294693,0), (2704427375,34339184691049193,1),
  (2720416775,23805287887118693,1), (2728921775,6433721441134943,1), (2746271975,19361235723067193,0), (2751034775,28584891975753068,1),
  (2776889975,13421533554667193,1), (2804786375,9867817996899818,0), (2811590375,39276562118531693,0), (2820095375,30480440678175443,1),
  (2836084775,39241295136906818,1), (2927258375,48280985614099193,0), (2965360775,32028063076497443,1), (2973865775,44670554150209943,1),
  (3052451975,43574802843935318,0), (3057214775,12065095319890568,1), (3081028775,299122795334318,1), (3083069975,7621043155839068,0),
  (3128996975,11574657411680318,0), (3149068775,28547768837200568,1), (3179686775,18320344165986818,0), (3190232975,23277726840355943,0),
  (3210304775,31675393260248693,0), (3264056375,36540793046871068,0), (3279365375,42146386968298568,1), (3286849775,23257721593469318,0)
]

set_option maxRecDepth 4096 in
private def checkedArc121_3 : {xs : List Point // Path 49308808782358125 (2438050775,47853863281086818,1) xs} :=
  ⟨arc121_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc121_3_ok : Path 49308808782358125 (2438050775,47853863281086818,1) arc121_3 := checkedArc121_3.property

private def arc121_4 : List Point := [
  (3295354775,14461600153113068,1), (3389249975,31834610276707193,0), (3417826775,37867739010464318,1), (3463073375,8652035209305443,0),
  (3485866775,16807576269972443,0), (3531793775,7898023017372443,0), (3536379000,1,0)
]

set_option maxRecDepth 4096 in
private def checkedArc121_4 : {xs : List Point // Path 49308808782358125 (3286849775,23257721593469318,0) xs} :=
  ⟨arc121_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc121_4_ok : Path 49308808782358125 (3286849775,23257721593469318,0) arc121_4 := checkedArc121_4.property

private def cycle121 : Orbit := (49308808782358125, 1, (arc121_0 ++ (arc121_1 ++ (arc121_2 ++ (arc121_3 ++ arc121_4)))))

set_option maxRecDepth 4096 in
private lemma cycle121_ok : OrbitValid cycle121 :=
  ⟨by decide, by decide, (joinPath arc121_0_ok (joinPath arc121_1_ok (joinPath arc121_2_ok (joinPath arc121_3_ok arc121_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20, cycle21, cycle22, cycle23, cycle24, cycle25, cycle26, cycle27, cycle28, cycle29, cycle30, cycle31, cycle32, cycle33, cycle34, cycle35, cycle36, cycle37, cycle38, cycle39, cycle40, cycle41, cycle42, cycle43, cycle44, cycle45, cycle46, cycle47, cycle48, cycle49, cycle50, cycle51, cycle52, cycle53, cycle54, cycle55, cycle56, cycle57, cycle58, cycle59, cycle60, cycle61, cycle62, cycle63, cycle64, cycle65, cycle66, cycle67, cycle68, cycle69, cycle70, cycle71, cycle72, cycle73, cycle74, cycle75, cycle76, cycle77, cycle78, cycle79, cycle80, cycle81, cycle82, cycle83, cycle84, cycle85, cycle86, cycle87, cycle88, cycle89, cycle90, cycle91, cycle92, cycle93, cycle94, cycle95, cycle96, cycle97, cycle98, cycle99, cycle100, cycle101, cycle102, cycle103, cycle104, cycle105, cycle106, cycle107, cycle108, cycle109, cycle110, cycle111, cycle112, cycle113, cycle114, cycle115, cycle116, cycle117, cycle118, cycle119, cycle120, cycle121]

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
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def lifts : List ℕ := [24834, 55284, 83424, 90774, 121224, 140334, 147684, 148314, 166374, 175824, 178134, 225384, 290064, 298884, 308124, 318414, 355584, 364824, 366924, 421734, 442734, 452184, 546684, 563274, 565374, 583014, 591834, 601074, 650424, 650634, 669324, 686124, 695784, 734214, 744924, 745134, 752484, 792384, 839634, 847614, 849084, 857064, 865674, 867774, 875334, 903474, 915234, 942114, 943584, 950934, 951564, 971934, 981384, 990834, 1007424, 1017084, 1046064, 1054884, 1075884, 1092474, 1112214, 1113684, 1158624, 1168074, 1263414, 1282314, 1283574, 1291134, 1338384, 1348464, 1359174, 1378284, 1444224, 1452414, 1461024, 1480764, 1499034, 1500924, 1510374, 1510584, 1529484, 1538724, 1538934, 1548174, 1564974, 1575264, 1584084, 1612434, 1614534, 1642674, 1650234, 1661574, 1669134, 1697274, 1727934, 1735284, 1746624, 1775184, 1782534, 1801224, 1810884, 1858764, 1867584, 1895724, 1897824, 1907484, 1924914, 1926174, 1933734, 1961874, 2009334, 2057214, 2076114, 2103624, 2105934, 2160324, 2181534]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [24834, 55284, 83424, 90774, 121224, 140334, 147684, 148314, 166374, 175824, 178134, 225384, 290064]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows23 cycles batch0 [
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,0,1), (83,0,10), (108,0,6), (47,0,18), (72,0,5), (58,0,3), (95,0,3), (13,0,2), (24,0,20), (46,0,89), (94,0,7), (71,0,53), (70,0,57), (69,0,105), (120,0,22), (106,0,80), (119,0,18), (107,0,3), (121,0,4), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,0,4), (84,0,5), (109,0,13), (48,0,10), (73,0,11), (59,0,1), (96,0,1), (14,0,14), (25,0,12), (46,137,122), (94,181,203), (71,36,141), (70,186,70), (69,113,93), (120,210,21), (106,84,29), (119,56,93), (107,31,45), (121,0,5), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,0,5), (85,0,1), (110,0,14), (49,0,7), (74,0,17), (60,0,4), (97,0,4), (15,0,18), (26,0,9), (46,70,158), (94,42,78), (71,87,37), (70,229,179), (69,203,61), (120,109,170), (106,101,136), (119,19,81), (107,13,23), (121,0,8), (0,0,0)],
  [(0,0,0), (0,8,6), (1,4,11), (5,0,1), (38,0,2), (86,0,3), (111,0,6), (50,0,3), (75,0,8), (61,0,2), (98,0,2), (16,0,3), (27,0,1), (46,182,61), (94,217,15), (71,112,81), (70,47,6), (69,177,63), (120,27,79), (106,30,87), (119,79,136), (107,55,67), (121,0,9), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,0,5), (87,0,13), (112,0,17), (51,0,6), (76,0,1), (62,0,3), (99,0,3), (17,0,15), (28,0,4), (46,94,93), (94,155,211), (71,144,179), (70,226,14), (69,54,53), (120,1,78), (106,111,36), (119,128,67), (107,89,102), (121,0,10), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,5,1), (83,7,14), (108,5,10), (47,1,24), (72,24,4), (58,16,1), (95,2,8), (13,8,21), (24,10,5), (46,186,32), (94,64,122), (71,8,68), (70,173,5), (69,176,14), (120,130,222), (106,95,86), (119,0,98), (107,129,3), (121,0,11), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,5,4), (84,2,14), (109,20,6), (48,7,9), (73,8,20), (59,4,9), (96,12,17), (14,11,15), (25,17,19), (46,59,162), (94,231,54), (71,39,111), (70,223,78), (69,157,22), (120,46,133), (106,26,33), (119,56,5), (107,21,45), (121,0,12), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,0,2), (88,0,9), (113,0,4), (52,0,3), (77,0,6), (63,0,3), (100,0,3), (18,0,5), (29,0,2), (46,75,181), (94,30,101), (71,71,147), (70,73,154), (69,179,55), (120,23,103), (106,210,221), (119,108,61), (107,39,64), (121,0,13), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,0,4), (89,0,3), (114,0,5), (53,0,9), (78,0,9), (64,0,4), (101,0,4), (19,0,8), (30,0,9), (46,225,159), (94,198,24), (71,23,135), (70,39,162), (69,116,56), (120,32,135), (106,48,109), (119,142,106), (107,59,78), (121,0,14), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,3,5), (85,3,8), (110,18,7), (49,9,4), (74,6,21), (60,6,9), (97,11,14), (15,8,19), (26,15,12), (46,231,199), (94,104,182), (71,91,5), (70,36,187), (69,12,228), (120,174,57), (106,54,143), (119,19,141), (107,1,23), (121,0,16), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,2,5), (85,6,11), (110,4,16), (49,6,3), (74,11,3), (60,12,3), (97,1,8), (15,17,10), (26,19,17), (46,205,190), (94,179,14), (71,67,220), (70,170,91), (69,25,9), (120,24,131), (106,106,212), (119,109,85), (107,65,85), (121,0,17), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,0,2), (90,0,10), (115,0,17), (54,0,7), (79,0,1), (65,0,6), (102,0,6), (20,0,10), (31,0,3), (46,5,167), (94,196,48), (71,212,226), (70,164,182), (69,11,180), (120,53,195), (106,115,140), (119,96,103), (107,79,105), (121,0,21), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,0,2), (90,6,10), (115,2,10), (54,4,3), (79,3,15), (65,9,1), (102,5,11), (20,15,13), (31,10,9), (46,149,106), (94,87,219), (71,32,180), (70,54,213), (69,140,95), (120,108,67), (106,8,6), (119,69,118), (107,101,141), (121,0,26), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows23_sound cycles_valid certificate0

private def batch1 : List ℕ := [298884, 308124, 318414, 355584, 364824, 366924, 421734, 442734, 452184, 546684, 563274, 565374, 583014]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows23 cycles batch1 [
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,0,3), (91,0,4), (116,0,4), (55,0,4), (80,0,10), (66,0,7), (103,0,7), (21,0,6), (32,0,3), (46,138,126), (94,197,81), (71,63,9), (70,214,149), (69,17,1), (120,51,9), (106,61,83), (119,42,97), (107,26,70), (121,0,27), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,4,3), (91,8,5), (116,2,10), (55,7,12), (80,1,12), (66,2,10), (103,8,5), (21,5,12), (32,11,1), (46,63,80), (94,9,137), (71,207,160), (70,22,219), (69,74,97), (120,123,84), (106,76,127), (119,104,11), (107,114,12), (121,0,28), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,0,4), (92,0,12), (117,0,13), (56,0,10), (81,0,18), (67,0,8), (104,0,8), (22,0,2), (33,0,13), (46,168,230), (94,45,192), (71,21,2), (70,50,30), (69,92,149), (120,82,60), (106,14,97), (119,146,70), (107,83,124), (121,0,29), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,7,4), (84,13,7), (109,4,1), (48,18,11), (73,13,21), (59,4,17), (96,4,17), (14,4,10), (25,14,10), (46,174,136), (94,115,31), (71,46,100), (70,209,28), (69,147,119), (120,227,223), (106,70,46), (119,56,149), (107,143,45), (121,0,31), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,6,4), (84,10,11), (109,11,12), (48,4,5), (73,15,25), (59,7,3), (96,18,14), (14,16,19), (25,4,8), (46,97,100), (94,177,91), (71,188,38), (70,13,109), (69,193,198), (120,69,70), (106,88,91), (119,117,68), (107,81,131), (121,0,33), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,0,4), (92,11,12), (117,14,15), (56,2,3), (81,12,17), (67,9,3), (104,5,13), (22,1,6), (33,5,6), (46,228,10), (94,151,71), (71,233,83), (70,208,51), (69,126,135), (120,75,76), (106,163,175), (119,90,37), (107,139,38), (121,0,34), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,5,2), (90,7,14), (115,11,1), (54,5,17), (79,19,14), (65,2,13), (102,7,4), (20,14,9), (31,2,11), (46,206,193), (94,193,130), (71,98,70), (70,198,163), (69,170,163), (120,81,122), (106,85,37), (119,96,88), (107,56,105), (121,0,41), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,0,3), (93,0,13), (118,0,11), (57,0,4), (82,0,1), (68,0,12), (105,0,12), (23,0,17), (34,0,4), (46,116,185), (94,226,184), (71,60,75), (70,147,155), (69,141,213), (120,154,201), (106,164,184), (119,124,127), (107,146,61), (121,0,43), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,2,1), (83,5,8), (108,22,15), (47,7,15), (72,19,25), (58,16,13), (95,11,8), (13,8,12), (24,21,5), (46,118,232), (94,129,90), (71,132,168), (70,146,174), (69,44,154), (120,64,118), (106,166,219), (119,0,9), (107,90,3), (121,0,46), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,1,3), (93,5,12), (118,9,1), (57,16,17), (82,14,15), (68,0,1), (105,11,12), (23,10,15), (34,12,14), (46,171,178), (94,170,171), (71,185,186), (70,135,140), (69,16,19), (120,127,18), (106,187,75), (119,124,51), (107,127,61), (121,0,53), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,3,4), (92,5,4), (117,7,17), (56,5,8), (81,10,14), (67,11,13), (104,9,11), (22,13,3), (33,7,2), (46,197,37), (94,148,158), (71,120,154), (70,230,34), (69,49,122), (120,104,8), (106,126,68), (119,90,24), (107,104,38), (121,0,56), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,2,1), (83,9,8), (108,18,11), (47,9,22), (72,11,17), (58,0,2), (95,1,3), (13,4,18), (24,25,14), (46,99,175), (94,125,131), (71,163,210), (70,183,221), (69,207,51), (120,115,19), (106,204,152), (119,62,148), (107,14,93), (121,0,57), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,4,3), (91,1,5), (116,9,6), (55,9,10), (80,11,3), (66,3,4), (103,3,4), (21,2,4), (32,7,8), (46,73,222), (94,102,114), (71,17,90), (70,17,112), (69,197,114), (120,221,125), (106,72,73), (119,10,114), (107,20,100), (121,0,60), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows23_sound cycles_valid certificate1

private def batch2 : List ℕ := [591834, 601074, 650424, 650634, 669324, 686124, 695784, 734214, 744924, 745134, 752484, 792384, 839634]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows23 cycles batch2 [
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,1,2), (88,12,7), (113,3,2), (52,5,10), (77,12,19), (63,7,8), (100,9,10), (18,17,14), (29,16,6), (46,64,15), (94,209,227), (71,49,140), (70,180,42), (69,84,21), (120,161,68), (106,117,150), (119,137,95), (107,98,27), (121,0,61), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,0,2), (88,10,9), (113,8,6), (52,11,4), (77,13,3), (63,11,13), (100,4,6), (18,9,1), (29,12,3), (46,224,196), (94,20,40), (71,191,73), (70,228,121), (69,131,115), (120,233,152), (106,133,196), (119,49,8), (107,37,116), (121,0,62), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,3,2), (90,2,3), (115,12,18), (54,10,6), (79,9,7), (65,2,7), (102,13,4), (20,16,8), (31,8,7), (46,139,78), (94,19,63), (71,134,125), (70,171,160), (69,42,216), (120,44,219), (106,226,209), (119,4,2), (107,107,54), (121,0,66), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,9,10), (118,2,8), (57,12,8), (82,5,4), (68,0,3), (105,9,12), (23,20,9), (34,24,21), (46,229,163), (94,109,157), (71,72,62), (70,125,118), (69,130,69), (120,99,61), (106,207,194), (119,124,122), (107,112,61), (121,0,67), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,3,1), (83,13,6), (108,9,20), (47,4,10), (72,1,3), (58,0,6), (95,18,3), (13,11,15), (24,12,22), (46,150,161), (94,69,123), (71,56,86), (70,169,204), (69,90,101), (120,92,62), (106,231,45), (119,62,77), (107,2,93), (121,0,69), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,5,4), (89,7,6), (114,11,7), (53,8,5), (78,2,6), (64,0,3), (101,1,4), (19,7,4), (30,7,4), (46,34,109), (94,144,213), (71,155,231), (70,220,52), (69,199,36), (120,150,121), (106,154,21), (119,142,12), (107,133,78), (121,0,71), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,3,2), (88,3,5), (113,14,9), (52,17,1), (77,4,11), (63,7,12), (100,5,10), (18,6,12), (29,10,11), (46,121,4), (94,147,220), (71,169,28), (70,166,15), (69,187,71), (120,134,106), (106,141,43), (119,137,14), (107,82,27), (121,0,73), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,2,4), (92,3,6), (117,6,8), (56,13,1), (81,13,5), (67,0,4), (104,4,8), (22,5,14), (33,16,1), (46,154,183), (94,60,139), (71,41,211), (70,4,178), (69,64,94), (120,232,2), (106,100,119), (119,146,53), (107,24,124), (121,0,76), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,4,5), (87,9,3), (112,7,9), (51,5,14), (76,11,8), (62,0,7), (99,9,3), (17,0,8), (28,13,4), (46,192,31), (94,50,134), (71,187,138), (70,159,127), (69,13,89), (120,97,105), (106,12,66), (119,128,40), (107,4,102), (121,0,77), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,5,2), (90,7,14), (115,16,1), (54,13,2), (79,2,16), (65,0,5), (102,1,6), (20,12,3), (31,6,15), (46,44,112), (94,142,233), (71,115,80), (70,116,72), (69,108,169), (120,172,182), (106,232,59), (119,96,7), (107,10,105), (121,0,78), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,0,1), (83,0,10), (108,0,6), (47,0,18), (72,9,5), (58,0,10), (95,14,3), (13,9,10), (24,11,1), (46,146,16), (94,74,166), (71,143,124), (70,158,141), (69,87,172), (120,77,90), (106,153,1), (119,0,71), (107,48,3), (121,0,79), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,3,4), (89,11,9), (114,9,4), (53,2,13), (78,13,4), (64,5,1), (101,3,10), (19,6,9), (30,2,11), (46,65,82), (94,165,28), (71,33,88), (70,115,165), (69,96,110), (120,203,16), (106,7,214), (119,86,28), (107,28,140), (121,0,82), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,1,5), (87,2,11), (112,11,10), (51,8,9), (76,5,17), (62,11,5), (99,11,5), (17,11,1), (28,8,9), (46,95,57), (94,186,67), (71,165,93), (70,107,24), (69,81,39), (120,3,73), (106,16,142), (119,74,48), (107,51,16), (121,0,88), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows23_sound cycles_valid certificate2

private def batch3 : List ℕ := [847614, 849084, 857064, 865674, 867774, 875334, 903474, 915234, 942114, 943584, 950934, 951564, 971934]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows23 cycles batch3 [
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,0,4), (84,6,5), (109,3,2), (48,1,6), (73,12,9), (59,11,2), (96,19,10), (14,5,1), (25,24,6), (46,218,209), (94,153,41), (71,7,182), (70,227,172), (69,85,77), (120,119,197), (106,124,52), (119,25,6), (107,103,76), (121,0,90), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,6,2), (90,11,12), (115,7,8), (54,9,15), (79,12,8), (65,0,10), (102,10,6), (20,0,1), (31,14,3), (46,102,103), (94,88,224), (71,15,195), (70,103,43), (69,218,221), (120,151,228), (106,19,176), (119,96,83), (107,144,105), (121,0,91), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,3,4), (89,5,9), (114,10,12), (53,4,11), (78,3,1), (64,2,6), (101,9,2), (19,3,10), (30,10,3), (46,226,27), (94,57,200), (71,78,44), (70,225,197), (69,223,10), (120,41,114), (106,128,79), (119,54,41), (107,52,18), (121,0,92), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,0,1), (83,3,10), (108,21,1), (47,6,25), (72,29,26), (58,5,18), (95,6,19), (13,5,13), (24,15,8), (46,129,191), (94,66,215), (71,183,164), (70,203,189), (69,6,78), (120,132,220), (106,192,170), (119,62,57), (107,121,93), (121,0,93), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,4,3), (93,1,8), (118,10,13), (57,7,2), (82,11,10), (68,4,13), (105,17,8), (23,22,16), (34,16,9), (46,30,101), (94,46,195), (71,227,215), (70,150,143), (69,168,4), (120,143,229), (106,41,20), (119,33,31), (107,25,147), (121,0,94), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,5,4), (84,2,14), (109,20,6), (48,7,9), (73,18,20), (59,4,15), (96,6,17), (14,21,23), (25,23,1), (46,215,83), (94,70,221), (71,194,199), (70,148,153), (69,232,107), (120,110,208), (106,178,186), (119,56,58), (107,74,45), (121,0,96), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,3,5), (85,3,8), (110,18,7), (49,9,4), (74,14,21), (60,6,15), (97,5,14), (15,16,4), (26,21,18), (46,144,125), (94,185,100), (71,19,79), (70,199,25), (69,99,73), (120,25,128), (106,199,63), (119,19,38), (107,50,23), (121,0,97), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,1,2), (88,12,7), (113,10,2), (52,12,16), (77,16,2), (63,5,1), (100,2,12), (18,16,7), (29,5,9), (46,132,152), (94,161,83), (71,65,149), (70,97,184), (69,5,28), (120,10,126), (106,35,168), (119,137,16), (107,57,27), (121,0,98), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,5,4), (92,9,1), (117,10,4), (56,6,4), (81,16,8), (67,0,10), (104,12,8), (22,0,11), (33,15,13), (46,38,156), (94,190,117), (71,54,203), (70,217,138), (69,58,175), (120,188,87), (106,147,132), (119,146,47), (107,149,124), (121,0,100), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,2,5), (87,4,8), (112,4,1), (51,4,3), (76,15,9), (62,11,10), (99,6,5), (17,2,13), (28,2,1), (46,145,47), (94,120,58), (71,57,209), (70,95,1), (69,186,91), (120,212,116), (106,42,34), (119,74,121), (107,34,16), (121,0,101), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,1,3), (93,5,12), (118,4,1), (57,6,11), (82,20,12), (68,4,17), (105,13,8), (23,21,5), (34,15,19), (46,29,184), (94,51,228), (71,89,25), (70,144,76), (69,167,98), (120,117,37), (106,195,211), (119,124,26), (107,77,61), (121,0,102), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,1,4), (84,12,3), (109,16,14), (48,17,21), (73,5,23), (59,11,5), (96,16,10), (14,12,22), (25,11,15), (46,40,198), (94,94,29), (71,123,58), (70,215,152), (69,188,123), (120,94,13), (106,149,167), (119,25,82), (107,94,76), (121,0,103), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,6,1), (83,11,12), (108,17,19), (47,20,12), (72,22,20), (58,16,12), (95,12,8), (13,25,3), (24,2,24), (46,166,172), (94,86,32), (71,47,30), (70,93,62), (69,133,139), (120,190,102), (106,51,125), (119,0,72), (107,19,3), (121,0,105), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows23_sound cycles_valid certificate3

private def batch4 : List ℕ := [981384, 990834, 1007424, 1017084, 1046064, 1054884, 1075884, 1092474, 1112214, 1113684, 1158624, 1168074, 1263414]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows23 cycles batch4 [
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,0,4), (92,8,12), (117,16,1), (56,15,14), (81,4,3), (67,7,2), (104,6,1), (22,8,7), (33,11,10), (46,170,211), (94,1,188), (71,118,116), (70,90,87), (69,32,88), (120,95,35), (106,55,159), (119,30,105), (107,109,97), (121,0,106), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,2,4), (84,9,1), (109,5,8), (48,8,12), (73,14,17), (59,0,14), (96,7,1), (14,0,20), (25,7,12), (46,179,28), (94,138,99), (71,202,219), (70,89,110), (69,171,18), (120,17,181), (106,57,191), (119,56,135), (107,62,45), (121,0,108), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,4,5), (85,7,5), (110,9,17), (49,2,18), (74,4,9), (60,6,2), (97,2,14), (15,1,3), (26,10,6), (46,200,114), (94,119,85), (71,131,192), (70,190,2), (69,204,120), (120,230,175), (106,224,188), (119,19,113), (107,32,23), (121,0,109), (0,0,0)],
  [(0,0,0), (0,8,6), (1,4,11), (5,0,1), (38,3,2), (86,7,9), (111,7,3), (50,8,7), (75,4,9), (61,6,5), (98,5,4), (16,2,1), (27,4,3), (46,58,12), (94,121,92), (71,139,223), (70,139,211), (69,192,142), (120,209,168), (106,208,202), (119,13,115), (107,134,123), (121,0,112), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,0,4), (92,0,12), (117,0,13), (56,0,10), (81,7,18), (67,0,12), (104,10,8), (22,5,9), (33,4,1), (46,87,143), (94,127,108), (71,172,76), (70,212,117), (69,166,227), (120,166,139), (106,172,25), (119,146,120), (107,132,124), (121,0,113), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,9,10), (118,14,8), (57,19,18), (82,9,3), (68,4,2), (105,10,8), (23,3,2), (34,2,1), (46,77,173), (94,2,223), (71,214,127), (70,133,48), (69,41,137), (120,93,74), (106,220,96), (119,124,99), (107,66,61), (121,0,114), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,0,1), (83,0,10), (108,8,6), (47,11,2), (72,13,10), (58,16,14), (95,10,8), (13,8,26), (24,17,5), (46,223,157), (94,26,22), (71,167,133), (70,77,37), (69,8,184), (120,167,159), (106,65,18), (119,0,139), (107,5,3), (121,0,116), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,6,4), (84,10,11), (109,11,12), (48,4,5), (73,24,25), (59,7,8), (96,13,14), (14,24,2), (25,13,16), (46,20,26), (94,12,13), (71,103,105), (70,176,181), (69,37,43), (120,147,148), (106,9,11), (119,117,119), (107,130,131), (121,0,1), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,3,5), (87,1,5), (112,16,2), (51,1,10), (76,13,16), (62,6,8), (99,8,10), (17,6,14), (28,3,11), (46,127,201), (94,204,216), (71,232,42), (70,202,7), (69,190,33), (120,28,42), (106,183,17), (119,35,55), (107,44,46), (121,0,2), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,3,5), (85,13,8), (110,8,12), (49,15,8), (74,2,8), (60,12,13), (97,7,8), (15,17,13), (26,4,17), (46,13,90), (94,135,149), (71,6,52), (70,74,123), (69,102,178), (120,55,66), (106,77,145), (119,109,125), (107,80,85), (121,0,3), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,4,2), (90,5,1), (115,15,5), (54,12,11), (79,4,17), (65,8,11), (102,9,12), (20,11,4), (31,1,16), (46,50,74), (94,82,112), (71,162,77), (70,168,83), (69,72,100), (120,7,52), (106,22,5), (119,4,52), (107,43,54), (121,0,6), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,11,10), (118,12,5), (57,1,5), (82,2,19), (68,6,11), (105,1,6), (23,23,7), (34,3,5), (46,54,117), (94,230,23), (71,14,170), (70,167,104), (69,206,29), (120,156,200), (106,27,39), (119,33,89), (107,136,147), (121,0,7), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,5,4), (84,8,14), (109,9,18), (48,20,13), (73,1,16), (59,11,16), (96,5,10), (14,12,17), (25,22,15), (46,203,169), (94,163,4), (71,29,153), (70,188,92), (69,62,15), (120,38,144), (106,217,67), (119,25,143), (107,49,76), (121,0,15), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows23_sound cycles_valid certificate4

private def batch5 : List ℕ := [1282314, 1283574, 1291134, 1338384, 1348464, 1359174, 1378284, 1444224, 1452414, 1461024, 1480764, 1499034, 1500924]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows23 cycles batch5 [
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,4,5), (85,10,5), (110,1,13), (49,12,17), (74,1,16), (60,7,11), (97,9,13), (15,20,14), (26,7,11), (46,214,22), (94,222,62), (71,176,109), (70,185,129), (69,104,132), (120,89,213), (106,223,131), (119,84,64), (107,88,110), (121,0,18), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,0,3), (93,4,13), (118,17,6), (57,3,13), (82,23,17), (68,4,10), (105,2,8), (23,6,1), (34,11,20), (46,19,51), (94,61,141), (71,18,193), (70,114,45), (69,151,185), (120,54,173), (106,123,47), (119,33,15), (107,117,147), (121,0,19), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,1,4), (84,4,3), (109,7,19), (48,3,16), (73,4,26), (59,4,12), (96,9,17), (14,4,13), (25,21,10), (46,202,42), (94,79,176), (71,216,173), (70,113,63), (69,212,46), (120,31,160), (106,38,206), (119,56,44), (107,15,45), (121,0,20), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,2,3), (91,7,9), (116,7,8), (55,2,13), (80,5,8), (66,0,5), (103,2,7), (21,1,7), (32,12,9), (46,3,17), (94,105,214), (71,114,181), (70,102,156), (69,195,219), (120,63,217), (106,53,134), (119,42,65), (107,36,70), (121,0,22), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,3,1), (83,15,6), (108,13,16), (47,26,3), (72,28,8), (58,9,17), (95,7,15), (13,16,24), (24,6,7), (46,25,72), (94,47,164), (71,3,82), (70,175,18), (69,129,181), (120,184,111), (106,2,121), (119,123,145), (107,148,30), (121,0,23), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,4,3), (91,8,5), (116,5,10), (55,11,5), (80,9,13), (66,0,6), (103,1,7), (21,8,10), (32,4,10), (46,52,148), (94,39,159), (71,137,22), (70,99,205), (69,86,173), (120,59,225), (106,144,69), (119,104,133), (107,122,12), (121,0,24), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,9,10), (118,2,8), (57,12,8), (82,13,4), (68,0,8), (105,4,12), (23,0,19), (34,6,4), (46,142,84), (94,194,77), (71,230,136), (70,41,194), (69,208,148), (120,185,142), (106,130,114), (119,124,22), (107,17,61), (121,0,25), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,4,2), (88,4,13), (113,13,11), (52,13,7), (77,17,1), (63,7,4), (100,13,10), (18,3,4), (29,7,17), (46,104,56), (94,173,84), (71,110,171), (70,94,145), (69,152,112), (120,204,198), (106,160,122), (119,49,138), (107,72,116), (121,0,30), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,4,1), (83,4,2), (108,4,3), (47,17,16), (72,16,23), (58,9,20), (95,4,15), (13,1,19), (24,19,18), (46,71,60), (94,232,154), (71,113,196), (70,161,232), (69,2,229), (120,165,163), (106,24,13), (119,123,73), (107,128,30), (121,0,32), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,2,5), (87,6,8), (112,13,15), (51,16,2), (76,12,3), (62,4,12), (99,4,12), (17,7,12), (28,5,6), (46,212,9), (94,8,169), (71,225,84), (70,142,224), (69,27,59), (120,29,36), (106,90,105), (119,128,87), (107,58,102), (121,0,35), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,2,4), (89,1,10), (114,3,6), (53,6,3), (78,12,8), (64,2,10), (101,5,2), (19,3,5), (30,8,3), (46,85,187), (94,201,124), (71,104,16), (70,157,58), (69,182,50), (120,138,153), (106,31,110), (119,54,21), (107,111,18), (121,0,36), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,3,4), (84,15,16), (109,10,17), (48,14,19), (73,10,3), (59,4,19), (96,2,17), (14,21,9), (25,20,1), (46,81,24), (94,212,146), (71,224,156), (70,86,12), (69,200,136), (120,215,15), (106,81,222), (119,56,34), (107,138,45), (121,0,37), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,4,1), (83,1,2), (108,23,7), (47,21,27), (72,30,18), (58,0,15), (95,9,3), (13,4,23), (24,4,14), (46,131,69), (94,95,33), (71,96,43), (70,85,16), (69,38,222), (120,155,180), (106,174,89), (119,62,43), (107,33,93), (121,0,38), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows23_sound cycles_valid certificate5

private def batch6 : List ℕ := [1510374, 1510584, 1529484, 1538724, 1538934, 1548174, 1564974, 1575264, 1584084, 1612434, 1614534, 1642674, 1650234]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows23 cycles batch6 [
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,2,4), (92,13,6), (117,3,11), (56,16,7), (81,6,2), (67,9,6), (104,2,13), (22,12,4), (33,12,3), (46,134,115), (94,6,189), (71,175,130), (70,84,40), (69,174,159), (120,65,96), (106,177,116), (119,90,80), (107,125,38), (121,0,39), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,0,4), (84,0,5), (109,0,13), (48,0,10), (73,19,11), (59,0,13), (96,8,1), (14,18,7), (25,18,3), (46,221,195), (94,96,38), (71,102,69), (70,23,222), (69,26,7), (120,140,171), (106,158,102), (119,56,46), (107,135,45), (121,0,40), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,1,5), (85,2,12), (110,15,5), (49,13,14), (74,12,13), (60,12,10), (97,10,8), (15,2,5), (26,1,2), (46,1,48), (94,152,106), (71,27,34), (70,20,27), (69,75,128), (120,196,12), (106,161,169), (119,109,111), (107,22,85), (121,0,42), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,0,5), (85,0,1), (110,0,14), (49,0,7), (74,15,17), (60,0,14), (97,6,4), (15,15,12), (26,16,20), (46,147,11), (94,208,160), (71,161,189), (70,80,106), (69,127,214), (120,45,88), (106,180,215), (119,19,29), (107,108,23), (121,0,44), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,0,2), (88,8,9), (113,17,12), (52,19,6), (77,8,10), (63,5,2), (100,1,12), (18,16,15), (29,1,9), (46,7,86), (94,56,17), (71,95,119), (70,19,46), (69,210,66), (120,100,164), (106,165,198), (119,137,144), (107,113,27), (121,0,45), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,5,2), (88,6,11), (113,5,18), (52,9,18), (77,9,14), (63,7,6), (100,11,10), (18,8,2), (29,13,8), (46,153,46), (94,110,72), (71,13,51), (70,79,124), (69,24,155), (120,183,14), (106,182,15), (119,49,63), (107,60,116), (121,0,47), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,3,5), (87,12,5), (112,6,5), (51,11,12), (76,7,10), (62,4,2), (99,1,12), (17,9,10), (28,10,12), (46,39,227), (94,191,156), (71,106,197), (70,130,210), (69,144,103), (120,5,71), (106,107,230), (119,128,3), (107,42,102), (121,0,48), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,0,4), (84,6,5), (109,3,2), (48,1,6), (73,22,9), (59,11,6), (96,15,10), (14,12,8), (25,9,15), (46,135,133), (94,229,207), (71,152,31), (70,151,11), (69,160,156), (120,199,47), (106,58,197), (119,25,59), (107,7,76), (121,0,49), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,2,1), (83,5,8), (108,14,15), (47,19,8), (72,7,21), (58,0,19), (95,5,3), (13,0,14), (24,3,20), (46,130,155), (94,97,73), (71,201,85), (70,75,196), (69,31,67), (120,136,216), (106,93,50), (119,0,36), (107,86,3), (121,0,50), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,1,4), (89,2,12), (114,8,1), (53,7,12), (78,11,7), (64,9,8), (101,7,6), (19,2,1), (30,1,6), (46,140,49), (94,59,44), (71,190,129), (70,71,9), (69,220,124), (120,98,206), (106,103,139), (119,86,140), (107,68,140), (121,0,51), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,1,4), (84,4,3), (109,15,19), (48,15,2), (73,7,2), (59,0,18), (96,3,1), (14,0,6), (25,2,12), (46,43,188), (94,37,25), (71,1,184), (70,10,206), (69,143,60), (120,107,214), (106,181,228), (119,56,116), (107,118,45), (121,0,52), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,1,5), (85,4,12), (110,11,2), (49,16,19), (74,5,7), (60,0,1), (97,3,4), (15,0,9), (26,5,9), (46,204,233), (94,145,150), (71,55,64), (70,67,81), (69,233,20), (120,20,141), (106,201,104), (119,19,101), (107,99,23), (121,0,54), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,4,3), (91,6,5), (116,3,1), (55,6,8), (80,2,4), (66,0,1), (103,6,7), (21,1,3), (32,2,9), (46,165,213), (94,174,180), (71,24,48), (70,66,98), (69,65,121), (120,224,113), (106,112,40), (119,42,126), (107,142,70), (121,0,55), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows23_sound cycles_valid certificate6

private def batch7 : List ℕ := [1661574, 1669134, 1697274, 1727934, 1735284, 1746624, 1775184, 1782534, 1801224, 1810884, 1858764, 1867584, 1895724]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate7 : checkRows23 cycles batch7 [
  [(0,0,0), (0,8,6), (1,4,11), (5,0,1), (38,5,2), (86,4,6), (111,2,8), (50,1,4), (75,5,7), (61,6,7), (98,3,4), (16,7,8), (27,8,5), (46,217,76), (94,205,218), (71,206,26), (70,64,122), (69,40,138), (120,72,205), (106,205,171), (119,79,17), (107,137,67), (121,0,58), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,3,2), (90,13,3), (115,6,4), (54,16,14), (79,6,11), (65,2,3), (102,3,4), (20,14,6), (31,13,11), (46,177,62), (94,225,5), (71,166,12), (70,61,136), (69,109,230), (120,56,192), (106,113,98), (119,96,45), (107,29,105), (121,0,59), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,2,1), (83,9,8), (108,12,11), (47,23,13), (72,27,14), (58,5,8), (95,16,19), (13,22,20), (24,9,26), (46,110,107), (94,93,116), (71,229,117), (70,119,3), (69,196,194), (120,191,101), (106,135,213), (119,62,27), (107,11,93), (121,0,63), (0,0,0)],
  [(0,0,0), (0,4,6), (1,2,21), (8,0,1), (41,6,4), (89,8,4), (114,13,2), (53,10,1), (78,10,5), (64,5,7), (101,8,10), (19,6,11), (30,5,11), (46,105,219), (94,126,172), (71,198,146), (70,233,201), (69,161,35), (120,6,177), (106,203,148), (119,86,75), (107,53,140), (121,0,64), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,4,2), (88,1,13), (113,7,15), (52,2,15), (77,7,5), (63,7,9), (100,8,10), (18,10,13), (29,4,15), (46,207,119), (94,55,103), (71,228,205), (70,56,29), (69,134,45), (120,146,86), (106,129,92), (119,137,130), (107,92,27), (121,0,65), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,2,5), (85,9,11), (110,3,10), (49,10,11), (74,19,20), (60,0,5), (97,15,4), (15,6,7), (26,13,14), (46,33,216), (94,89,132), (71,177,178), (70,53,55), (69,118,70), (120,226,178), (106,227,229), (119,19,20), (107,84,23), (121,0,68), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,3,5), (87,7,5), (112,14,8), (51,17,15), (76,14,2), (62,11,1), (99,2,5), (17,11,3), (28,15,9), (46,128,189), (94,143,210), (71,97,159), (70,231,59), (69,145,209), (120,43,11), (106,218,78), (119,74,92), (107,73,16), (121,0,70), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,9,10), (118,14,8), (57,19,18), (82,18,3), (68,4,7), (105,5,8), (23,14,12), (34,8,7), (46,8,96), (94,75,133), (71,128,213), (70,49,132), (69,125,217), (120,176,157), (106,137,23), (119,124,147), (107,106,61), (121,0,72), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,3,1), (83,13,6), (108,2,20), (47,14,5), (72,15,2), (58,5,11), (95,13,19), (13,5,17), (24,23,8), (46,160,91), (94,35,107), (71,108,4), (70,108,216), (69,80,3), (120,169,158), (106,157,99), (119,62,100), (107,145,93), (121,0,74), (0,0,0)],
  [(0,0,0), (0,10,6), (1,16,17), (3,0,1), (36,7,4), (84,13,7), (109,4,1), (48,18,11), (73,6,21), (59,4,10), (96,11,17), (14,21,3), (25,5,1), (46,21,220), (94,36,113), (71,122,35), (70,44,191), (69,68,30), (120,149,145), (106,146,118), (119,56,102), (107,95,45), (121,0,75), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,6,3), (93,3,2), (118,7,16), (57,9,14), (82,6,7), (68,9,16), (105,14,3), (23,4,11), (34,22,23), (46,55,208), (94,98,199), (71,66,74), (70,126,131), (69,82,231), (120,162,186), (106,108,4), (119,94,23), (107,126,87), (121,0,80), (0,0,0)],
  [(0,0,0), (0,7,6), (1,20,19), (6,0,1), (39,0,5), (87,10,13), (112,12,3), (51,7,13), (76,4,6), (62,0,9), (99,7,3), (17,5,4), (28,7,14), (46,45,6), (94,206,65), (71,99,126), (70,38,68), (69,189,146), (120,91,124), (106,156,82), (119,74,1), (107,63,16), (121,0,81), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,11,10), (118,12,5), (57,1,5), (82,8,19), (68,6,15), (105,15,6), (23,8,18), (34,13,17), (46,210,41), (94,68,187), (71,158,20), (70,96,177), (69,52,117), (120,231,50), (106,179,190), (119,33,134), (107,35,147), (121,0,83), (0,0,0)]
] = true := by decide +kernel

private theorem rows7 : EvenRows batch7 :=
  checkRows23_sound cycles_valid certificate7

private def batch8 : List ℕ := [1897824, 1907484, 1924914, 1926174, 1933734, 1961874, 2009334, 2057214, 2076114, 2103624, 2105934, 2160324, 2181534]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate8 : checkRows23 cycles batch8 [
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,1,2), (90,9,8), (115,9,3), (54,19,1), (79,18,5), (65,2,12), (102,8,4), (20,16,5), (31,4,7), (46,111,180), (94,49,167), (71,208,61), (70,35,134), (69,211,47), (120,4,58), (106,28,49), (119,4,110), (107,91,54), (121,0,84), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,2,1), (83,5,8), (108,22,15), (47,7,15), (72,12,25), (58,16,7), (95,17,8), (13,25,6), (24,13,24), (46,194,68), (94,52,178), (71,218,92), (70,218,100), (69,201,76), (120,218,48), (106,10,62), (119,0,112), (107,40,3), (121,0,85), (0,0,0)],
  [(0,0,0), (0,8,6), (1,4,11), (5,0,1), (38,1,2), (86,5,1), (111,1,9), (50,2,9), (75,1,6), (61,1,4), (98,6,1), (16,6,4), (27,7,6), (46,92,36), (94,175,53), (71,121,40), (70,120,26), (69,111,48), (120,26,83), (106,120,233), (119,132,107), (107,41,6), (121,0,86), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,1,4), (92,2,10), (117,9,5), (56,12,9), (81,15,9), (67,9,1), (104,7,13), (22,1,15), (33,9,6), (46,124,66), (94,16,136), (71,200,107), (70,33,192), (69,158,106), (120,207,49), (106,32,138), (119,90,66), (107,75,38), (121,0,87), (0,0,0)],
  [(0,0,0), (0,9,6), (1,10,3), (4,0,1), (37,1,5), (85,2,12), (110,6,5), (49,1,5), (74,18,10), (60,0,8), (97,12,4), (15,11,21), (26,3,8), (46,79,53), (94,34,168), (71,157,94), (70,32,207), (69,225,191), (120,189,30), (106,173,74), (119,109,91), (107,115,85), (121,0,89), (0,0,0)],
  [(0,0,0), (0,8,6), (1,4,11), (5,0,1), (38,4,2), (86,2,8), (111,4,5), (50,6,5), (75,3,2), (61,0,3), (98,7,2), (16,0,5), (27,2,1), (46,18,98), (94,140,43), (71,221,217), (70,88,82), (69,83,162), (120,85,179), (106,193,185), (119,79,78), (107,96,67), (121,0,95), (0,0,0)],
  [(0,0,0), (0,5,6), (1,8,13), (11,0,1), (44,5,4), (92,7,1), (117,2,12), (56,11,17), (81,1,11), (67,9,5), (104,3,13), (22,16,10), (33,8,14), (46,123,151), (94,18,183), (71,59,150), (70,21,128), (69,153,183), (120,193,80), (106,189,94), (119,30,60), (107,119,97), (121,0,99), (0,0,0)],
  [(0,0,0), (0,1,6), (1,6,1), (9,0,1), (42,3,2), (90,4,3), (115,14,13), (54,8,18), (79,13,10), (65,9,4), (102,2,11), (20,7,2), (31,12,5), (46,164,141), (94,76,21), (71,10,204), (70,105,65), (69,164,150), (120,202,120), (106,151,216), (119,69,131), (107,9,141), (121,0,104), (0,0,0)],
  [(0,0,0), (0,0,6), (1,0,9), (2,0,1), (35,3,1), (83,15,6), (108,13,16), (47,26,3), (72,6,8), (58,9,4), (95,20,15), (13,1,7), (24,16,18), (46,176,2), (94,128,80), (71,145,151), (70,101,111), (69,205,23), (120,33,194), (106,155,56), (119,123,50), (107,47,30), (121,0,107), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,5,3), (93,6,7), (118,15,3), (57,15,10), (82,16,22), (68,6,5), (105,7,6), (23,23,13), (34,10,5), (46,88,23), (94,202,162), (71,174,11), (70,69,137), (69,34,202), (120,187,137), (106,225,200), (119,33,129), (107,8,147), (121,0,110), (0,0,0)],
  [(0,0,0), (0,6,6), (1,14,5), (12,0,1), (45,2,3), (93,9,10), (118,2,8), (57,12,8), (82,21,4), (68,0,14), (105,16,12), (23,10,24), (34,18,14), (46,67,14), (94,27,3), (71,142,222), (70,200,31), (69,57,226), (120,34,211), (106,60,44), (119,124,76), (107,69,61), (121,0,111), (0,0,0)],
  [(0,0,0), (0,3,6), (1,18,7), (7,0,1), (40,1,2), (88,2,7), (113,1,16), (52,8,14), (77,18,15), (63,11,10), (100,7,6), (18,9,11), (29,14,3), (46,120,35), (94,118,111), (71,148,101), (70,60,8), (69,165,79), (120,129,112), (106,3,162), (119,49,32), (107,120,116), (121,0,115), (0,0,0)],
  [(0,0,0), (0,2,6), (1,12,15), (10,0,1), (43,1,3), (91,3,2), (116,12,11), (55,3,1), (80,7,6), (66,9,8), (103,10,9), (21,11,9), (32,6,5), (46,113,108), (94,11,10), (71,50,45), (70,195,193), (69,224,215), (120,40,39), (106,71,64), (119,42,39), (107,71,70), (121,0,117), (0,0,0)]
] = true := by decide +kernel

private theorem rows8 : EvenRows batch8 :=
  checkRows23_sound cycles_valid certificate8

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows (append_rows rows0 rows1) (append_rows rows2 rows3)) (append_rows (append_rows rows4 rows5) (append_rows rows6 (append_rows rows7 rows8))))

end PascalColumnTwentyThree

open PascalColumnTwentyThree

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := allRows
