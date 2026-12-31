import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389527

/-!
# Even digit weight in column 22 for 107 residues of 3240 r + 545

Write the falling factorial in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 22! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 2247 nonzero starting fractions
lie on 21 cycles. The kernel checks all 3368 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece carries its validity proof. I adapted
the division verifier from PR 386609. The cycle tables and references
below are specific to these 107 residues.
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
  | r :: rs, ws :: wss => checkRow22 orbs (3240 * r + 545 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 3240 * r + 545 - 90 + 90 = 3240 * r + 545 by omega] at h1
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

private def cycle2 : Orbit := (10082827755, 125977916, [
  (6935,557812378,0), (7560,1042598621,1), (14495,9724019428,1), (15120,1959219326,0),
  (22055,8807398723,1), (22680,2875840031,0), (29615,7890778018,1), (30240,3792460736,0),
  (37175,6974157313,0), (37800,4709081441,0), (44735,6057536608,1), (45360,5625702146,0),
  (52295,5140915903,1), (52920,6542322851,1), (59855,4224295198,0), (60480,7458943556,0),
  (67415,3307674493,1), (68040,8375564261,1), (74975,2391053788,1), (75600,9292184966,1),
  (82535,1474433083,0), (83160,125977916,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property


private def arc3_0 : List Point := [
  (22680,360195853634,0), (45360,222702747884,0), (68040,85209642134,1), (90720,1006413450659,1),
  (113400,868920344909,1), (120335,887150888887,0), (136080,731427239159,0), (181440,456441027659,1),
  (226800,181454816159,0), (272160,965165518934,1), (279095,790905714862,0), (294840,827672413184,0),
  (340200,552686201684,0), (362880,415193095934,1), (385560,277699990184,0), (408240,140206884434,0),
  (430920,2713778684,1), (437855,694660540837,0), (453600,923917587209,0), (498960,648931375709,0),
  (521640,511438269959,0), (544320,373945164209,1), (567000,236452058459,1), (596615,598415366812,0),
  (612360,1020162761234,0), (635040,882669655484,1), (703080,470190338234,1), (725760,332697232484,0),
  (755375,502170192787,1), (793800,978914829509,0), (816480,841421723759,1), (839160,703928618009,1),
  (861840,566435512259,1), (914135,405925018762,1), (929880,153956195009,1), (952560,16463089259,1),
  (975240,937666897784,1), (997920,800173792034,0), (1020600,662680686284,0), (1043280,525187580534,0),
  (1065960,387694474784,1), (1072895,309679844737,0), (1088640,250201369034,0), (1111320,112708263284,1),
  (1156680,896418966059,1), (1179360,758925860309,0), (1224720,483939648809,0), (1231655,213434670712,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_0 : {xs : List Point // Path 1058696914275 (0,497688959384,0) xs} :=
  ⟨arc3_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_0_ok : Path 1058696914275 (0,497688959384,0) arc3_0 := checkedArc3_0.property

private def arc3_1 : List Point := [
  (1247400,346446543059,1), (1270080,208953437309,0), (1292760,71460331559,0), (1315440,992664140084,1),
  (1338120,855171034334,1), (1360800,717677928584,0), (1383480,580184822834,0), (1390415,117189496687,0),
  (1428840,305198611334,1), (1451520,167705505584,1), (1496880,951416208359,1), (1519560,813923102609,0),
  (1549175,20944322662,0), (1564920,538936891109,1), (1587600,401443785359,0), (1610280,263950679609,1),
  (1655640,1047661382384,0), (1678320,910168276634,0), (1707935,983396062912,1), (1723680,635182065134,0),
  (1746360,497688959384,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_1 : {xs : List Point // Path 1058696914275 (1231655,213434670712,1) xs} :=
  ⟨arc3_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_1_ok : Path 1058696914275 (1231655,213434670712,1) arc3_1 := checkedArc3_1.property

private def cycle3 : Orbit := (1058696914275, 497688959384, (arc3_0 ++ arc3_1))

set_option maxRecDepth 4096 in
private lemma cycle3_ok : OrbitValid cycle3 :=
  ⟨by decide, by decide, (joinPath arc3_0_ok arc3_1_ok rfl), by decide +kernel⟩


private def arc4_0 : List Point := [
  (18900,487836646534,0), (1890000,261999554284,1), (1900715,231849307112,0), (4452215,959753984612,1),
  (5491715,298210987112,0), (6153215,367164920237,1), (6804000,605213868034,0), (7362815,185292440987,1),
  (7673400,151880641534,0), (8183700,776198884159,0), (8523900,833124762784,0), (8553515,309409520612,0),
  (9544500,1003902398659,1), (9744215,433526600237,0), (9914315,913197118487,0), (11056500,777857926159,1),
  (11907000,381243198034,1), (12776400,1005768820909,1), (13656515,687360026237,0), (14458500,269257863034,1),
  (15309000,950501984284,0), (15678815,282242707862,1), (16178400,497168757784,0), (16839900,667739013409,1),
  (17690400,271124285284,0), (19080815,174923428487,1), (20120315,591239280362,0), (20241900,159138950284,1),
  (22671815,241285108487,1), (23492700,104286874159,0), (24494400,331783008409,0), (25053215,489519267737,0),
  (25344900,1013027129659,0), (25874100,502768024534,0), (27604715,139565095862,1), (27745200,276930932284,0),
  (28255500,901249174909,0), (28436315,688189547237,0), (29475815,26646549737,0), (29967215,693788813987,0),
  (30126600,675412082659,1), (30987815,338235375362,0), (32508000,1073893233034,1), (32848200,52960262284,1),
  (33539315,1066140052862,0), (33849900,280456396534,1), (34379100,848056140784,0), (35399700,1018833776659,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_0 : {xs : List Point // Path 1077858849375 (0,544555144909,0) xs} :=
  ⟨arc4_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_0_ok : Path 1077858849375 (0,544555144909,0) arc4_0 := checkedArc4_0.property

private def arc4_1 : List Point := [
  (36771215,479150255237,0), (36930600,736070805784,1), (37781100,339456077659,1), (38631600,1020700198909,0),
  (40362215,545511935237,1), (41183100,908714863909,0), (41193815,16277537237,0), (42063215,1030781720237,0),
  (43745315,744182214737,1), (44784815,82639217237,1), (46145615,686426815112,1), (46966500,798595951159,1),
  (47817000,401981223034,1), (50198400,800462373409,0), (50398115,821742428237,1), (51219000,971240009284,0),
  (54450900,973106431534,0), (54990815,838540228487,0), (56181515,962657308112,0), (57852900,464506368409,0),
  (58733015,612703136237,0), (62105400,637150426534,0), (63617400,411105954034,0), (64346315,273947497862,1),
  (64638000,581883589909,0), (65707115,877735095737,0), (65858315,585536323487,1), (66357900,809794484659,0),
  (68258615,527780923862,1), (68890500,754527648034,0), (68939015,290745298112,1), (71271900,75149949034,0),
  (71490515,1018649975612,0), (72681215,64908205862,1), (74042015,668695803737,1), (74193215,376497031487,0),
  (75062615,313142365112,1), (75203100,134149630159,1), (76374900,929038128409,1), (77395500,21956914909,1),
  (78464615,205823085737,0), (78775200,192941931034,1), (78926400,817052793409,0), (79655315,329940165362,1),
  (81167315,641528990987,1), (81837000,705274838659,1), (82206815,1057844842862,0), (85098515,589372858112,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_1 : {xs : List Point // Path 1077858849375 (35399700,1018833776659,0) xs} :=
  ⟨arc4_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_1_ok : Path 1077858849375 (35399700,1018833776659,0) arc4_1 := checkedArc4_1.property

private def arc4_2 : List Point := [
  (85438715,470855045237,1), (86089500,877918896784,1), (86429700,934844775409,0), (86799515,1074642643112,1),
  (87820115,719089204487,0), (88811100,255467076409,1), (89491500,369318833659,1), (91362600,143481741409,1),
  (92412815,735887004737,1), (93744000,541962891784,1), (93754715,567805312112,0), (94794215,984121163987,0),
  (97146000,33362828659,1), (99046715,41577927737,0), (102959015,295411353737,0), (105000215,662163325862,1),
  (107381615,910397485112,1), (108542700,323591488534,0), (108882900,380517367159,1), (109544400,551087622784,1),
  (111434400,268532032159,0), (111974315,927195285362,1), (113796900,723731680909,0), (115346700,384250211659,0),
  (115686900,441176090284,0), (115716515,701358193112,1), (117198900,215131617784,0), (119070000,1067153374909,0),
  (120139115,238485475112,0), (120290315,1024145552237,0), (122301900,1069019797159,1), (124702200,332923599784,0),
  (125242115,616435980737,0), (126073715,87201582737,1), (126243815,566872100987,1), (127113215,503517434612,1),
  (127283315,983187952862,1), (128795315,216917929112,0), (129834815,633233780987,1), (130485600,222804687034,0),
  (131176715,465152088362,1), (132356700,1074826444159,1), (132896615,644432314487,1), (133037100,110819352034,1),
  (133358400,224463729034,0), (134087315,768549394112,1), (135599315,2279370362,0), (136269000,112685774284,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_2 : {xs : List Point // Path 1077858849375 (85098515,589372858112,1) xs} :=
  ⟨arc4_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_2_ok : Path 1077858849375 (85098515,589372858112,1) arc4_2 := checkedArc4_2.property

private def arc4_3 : List Point := [
  (137289600,283463410159,0), (137999615,1022382820112,0), (138150815,730184047862,0), (140011200,738870439159,0),
  (140521500,285329832409,0), (142392600,59492740159,0), (142422215,559510102112,1), (143934215,871098927737,1),
  (144973715,209555930237,1), (145794600,628751526409,1), (145805315,758180381612,0), (148035515,220754463737,1),
  (148176000,1027232676784,1), (148356815,408226209737,0), (149226215,344871543362,0), (150557400,347854977784,0),
  (150738215,656460368987,1), (150757115,350470810112,0), (150908315,58272037862,0), (152428500,122017885534,1),
  (153940500,973832262409,1), (153959400,917113764034,0), (154839515,6115904987,0), (155160815,193587650987,0),
  (157361400,408513700909,1), (157712315,921492328487,1), (158193000,68617471159,0), (159062400,693143094034,1),
  (160744500,1034490985534,0), (160793015,626701303112,0), (160944215,334502530862,1), (161595000,637876257409,1),
  (161983715,750818382737,1), (162153815,152630051612,1), (162464400,184543030909,0), (164535215,400864210862,1),
  (164997000,129276194284,1), (166047215,712453036487,1), (166376700,300261210409,0), (167378400,527757344659,0),
  (167767115,891733262612,1), (168928200,188275875409,0), (170318615,541779090737,1), (170629200,472905268534,0),
  (170780400,19157281534,1), (172870115,191824918862,0), (173021315,977484995987,1), (175032900,191801339659,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_3 : {xs : List Point // Path 1077858849375 (136269000,112685774284,1) xs} :=
  ⟨arc4_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_3_ok : Path 1077858849375 (136269000,112685774284,1) arc4_3 := checkedArc4_3.property

private def arc4_4 : List Point := [
  (175883400,873045460909,0), (176102015,682693970612,0), (176733900,476430732784,0), (177292715,806811050237,0),
  (178653515,332739798737,0), (178804715,40541026487,0), (179814600,932045142034,0), (181715315,343938332237,0),
  (183057215,175856639612,1), (184096715,592172491487,0), (185938200,878852107909,1), (186818315,721888837862,0),
  (188319600,199474408909,1), (189000000,313326166159,1), (189850500,994570287409,0), (189880115,733087371362,0),
  (190701000,597955559284,0), (191721600,768733195159,1), (192601715,862803717737,0), (194953500,770599617409,1),
  (194983115,33179027612,1), (196465500,544555144909,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_4 : {xs : List Point // Path 1077858849375 (175032900,191801339659,0) xs} :=
  ⟨arc4_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_4_ok : Path 1077858849375 (175032900,191801339659,0) arc4_4 := checkedArc4_4.property

private def cycle4 : Orbit := (1077858849375, 544555144909, (arc4_0 ++ (arc4_1 ++ (arc4_2 ++ (arc4_3 ++ arc4_4)))))

set_option maxRecDepth 4096 in
private lemma cycle4_ok : OrbitValid cycle4 :=
  ⟨by decide, by decide, (joinPath arc4_0_ok (joinPath arc4_1_ok (joinPath arc4_2_ok (joinPath arc4_3_ok arc4_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc5_0 : List Point := [
  (161915,507101553019,0), (1323000,127446799133,1), (3563915,306461161144,1), (3734015,565893853894,1),
  (4074215,6900390019,1), (5575500,262762412258,0), (6153215,542978336269,0), (7986515,584558076394,0),
  (9487800,732167608133,0), (9525600,934570732133,1), (9555215,342337944394,0), (11529000,883347810383,1),
  (11558615,643350377269,0), (12617015,700691016394,1), (12927600,827251452758,1), (13910400,700438429883,0),
  (16019015,500050624519,0), (16321415,362453828644,1), (16359215,1018916010019,0), (18503100,501664460258,0),
  (19213115,461374207894,1), (20233715,940111515019,1), (20271515,518714847019,0), (22245300,60255598133,0),
  (22283100,262658722133,1), (23814000,914973298508,1), (23975915,180477659269,1), (24146015,439910352019,1),
  (24834600,990563399633,0), (26667900,28526419883,0), (27386100,640609227758,1), (30618000,700334739758,0),
  (31770900,406476925508,1), (31970615,517366875394,0), (32518715,874268285644,1), (33029015,574707514519,0),
  (33642000,724701919133,0), (33812100,557657127758,1), (35040600,668605561508,1), (35920715,673627893769,1),
  (36363600,207702955883,1), (37592100,318651389633,0), (39425400,434473259258,0), (39795215,594823398769,0),
  (40616100,343018569008,0), (40645715,814128013144,0), (40683515,392731345144,0), (43197215,394183006894,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_0 : {xs : List Point // Path 1077858849375 (0,588349404758,0) xs} :=
  ⟨arc5_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_0_ok : Path 1077858849375 (0,588349404758,0) arc5_0 := checkedArc5_0.property

private def arc5_1 : List Point := [
  (44528400,812423764883,0), (48951000,780694586633,1), (50511515,771200301394,1), (51502500,430740414758,1),
  (51740015,10114783894,0), (52080215,528980169394,0), (54564300,657510718133,0), (55444415,749736445519,1),
  (55755000,566056027883,0), (55992515,28779006394,1), (57285900,140511754883,1), (58846415,549096053644,1),
  (59705100,160005498383,0), (61368300,442872159383,1), (62248415,348455661769,0), (62758715,48894890644,1),
  (63098915,567760276144,0), (63269015,827192968894,0), (63609215,268199505019,1), (67011215,67559113144,1),
  (67321800,1063457557508,1), (68040000,597681516008,1), (68512500,972002867258,0), (68542115,246735649144,1),
  (68682600,804958075883,1), (71064000,622048695383,1), (74295900,681774207383,0), (75014100,215998165883,1),
  (76366715,324192172519,1), (76847400,331820035508,1), (77897615,503368708519,0), (79398900,1059724713008,1),
  (82630800,41591375633,0), (83821500,1027995534758,0), (85182300,769496053133,1), (85722215,580825231894,0),
  (86232515,281264460769,1), (86572715,800129846269,1), (87601500,788989796633,0), (87801215,39044328769,1),
  (88244100,996266356508,1), (90625500,813356976008,1), (90655115,559361376019,1), (92053715,57708551269,0),
  (93347100,296358012758,1), (95417915,278464827394,0), (95455715,934927008769,0), (95966015,635366237644,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_1 : {xs : List Point // Path 1077858849375 (43197215,394183006894,1) xs} :=
  ⟨arc5_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_1_ok : Path 1077858849375 (43197215,394183006894,1) arc5_1 := checkedArc5_1.property

private def arc5_2 : List Point := [
  (96408900,523128316133,1), (98819915,77824435519,1), (99130500,6129352883,1), (99368015,434725845769,0),
  (101511900,901078821758,1), (102221915,955042893019,1), (102732215,655482121894,0), (107362715,771615061894,0),
  (107665115,634018266019,0), (108486000,519395471633,0), (110046515,1032499416394,1), (110357100,837620465258,0),
  (111547800,746165775008,1), (112125515,490718513269,0), (112738500,654711084758,1), (112908600,487666293383,1),
  (113618615,13432867894,0), (114137100,598614727133,0), (114469115,232737482269,1), (114677015,70773507019,1),
  (115017215,589638892519,0), (116650800,46257431258,0), (117530915,591090554269,1), (118041215,291529783144,0),
  (118079015,947991964519,0), (118891715,510834397519,0), (118929515,89437729519,1), (119920500,308386067258,0),
  (120090600,141341275883,1), (121443215,90889391269,1), (121953515,869187469519,0), (122642100,869245953383,0),
  (123114600,165708455258,0), (125023500,686336572883,1), (125355515,668547077644,0), (125666100,893613132758,0),
  (128047500,710703752258,0), (129446100,654607394633,0), (130599000,360749580383,1), (131997600,304653222758,1),
  (132470100,678974574008,1), (133690415,446442829894,1), (134578715,244350776269,0), (135089015,1022648854519,1),
  (136582115,545363209144,1), (137781000,14424562883,1), (138453215,165546281269,1), (139652100,332649556508,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_2 : {xs : List Point // Path 1077858849375 (95966015,635366237644,1) xs} :=
  ⟨arc5_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_2_ok : Path 1077858849375 (95966015,635366237644,1) arc5_2 := checkedArc5_2.property

private def arc5_3 : List Point := [
  (141344915,264466660519,1), (141855215,1042764738769,0), (142203600,1060554234008,0), (143356500,766696419758,0),
  (144585000,877644853508,0), (144755100,710600062133,0), (144917015,323258961394,1), (145057500,174107355383,1),
  (145257215,842124346894,0), (147779100,734967241508,0), (149007600,845915675258,1), (149139900,476467759883,1),
  (149339615,601355876644,1), (150190115,820660491019,0), (150398015,658696515769,1), (151559100,495961503383,1),
  (153251915,101154713644,0), (153392400,611783373008,1), (154612715,20898556894,1), (154650515,677360738269,1),
  (154791000,555687015383,0), (157844615,638684321644,0), (157985100,413009403383,0), (159175800,321554713133,1),
  (159894000,933637521008,1), (160906415,997037393644,0), (161076515,178611237019,1), (161727300,1049459390633,0),
  (161927015,397915851394,1), (164478515,1055829694519,1), (165329015,197275459519,0), (165669215,716140845019,0),
  (166868100,551954170883,0), (167340600,926275522133,0), (168701400,667776040508,1), (168731015,1074493917019,1),
  (170299715,832273785019,1), (170810015,532713013894,0), (171252900,317821868633,0), (171933300,727501552508,0),
  (172303115,55427368519,0), (172651500,261725511008,0), (172851215,412328778769,1), (173663915,1053030061144,1),
  (173701715,631633393144,1), (174484800,377547380633,0), (175675500,286092690383,0), (176904000,397041124133,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_3 : {xs : List Point // Path 1077858849375 (139652100,332649556508,0) xs} :=
  ⟨arc5_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_3_ok : Path 1077858849375 (139652100,332649556508,0) arc5_3 := checkedArc5_3.property

private def arc5_4 : List Point := [
  (177036300,27593208758,0), (177614015,131432230144,1), (177916415,1071694283644,0), (178056900,103183309883,1),
  (180638015,911181970144,1), (181458900,1073722879883,1), (181488515,52627735144,1), (182649600,982268189633,1),
  (184890515,929846192644,1), (185201100,632314017758,0), (188092800,1026129112508,1), (188433000,692039529758,1),
  (189793800,433540048133,0), (190371515,187424897644,0), (190814400,509130149258,0), (192213000,453033791633,0),
  (192715115,1007302716019,0), (193565615,148748481019,1), (193773515,1064643355144,1), (194764500,103079619758,0),
  (195407100,310356179633,1), (196465500,588349404758,0)
]

set_option maxRecDepth 4096 in
private def checkedArc5_4 : {xs : List Point // Path 1077858849375 (176904000,397041124133,0) xs} :=
  ⟨arc5_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_4_ok : Path 1077858849375 (176904000,397041124133,0) arc5_4 := checkedArc5_4.property

private def cycle5 : Orbit := (1077858849375, 588349404758, (arc5_0 ++ (arc5_1 ++ (arc5_2 ++ (arc5_3 ++ arc5_4)))))

set_option maxRecDepth 4096 in
private lemma cycle5_ok : OrbitValid cycle5 :=
  ⟨by decide, by decide, (joinPath arc5_0_ok (joinPath arc5_1_ok (joinPath arc5_2_ok (joinPath arc5_3_ok arc5_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc6_0 : List Point := [
  (1701000,740653791949,1), (2070815,789544962707,0), (3091415,713954861582,1), (4252500,852639126949,1),
  (5103000,889967571949,0), (6153215,487184558207,1), (7654500,1001952906949,1), (9215015,260414254832,0),
  (9355500,1076609796949,1), (11256215,109234052582,1), (12757500,148064727574,1), (13297415,1035912699707,0),
  (14318015,960322598582,1), (14458500,222721617574,1), (15309000,260050062574,0), (15848915,308008022207,1),
  (16359215,809142396332,0), (17010000,334706952574,0), (17379815,733552295207,0), (20951915,1007916365957,0),
  (22113000,558677622574,1), (24013715,781146062582,1), (24524015,204421587332,1), (26054915,629965860332,0),
  (27216000,782648292574,0), (28066500,819976737574,1), (29116715,403195556957,0), (31157915,252015354707,1),
  (32319000,1006618962574,0), (34219715,25245051332,0), (35240315,1027513799582,0), (36260915,951923698457,1),
  (38272500,190059228199,1), (39322715,725153395082,1), (41363915,573973192832,0), (43915415,923927364707,1),
  (45076500,488686788199,0), (46977215,697157061332,0), (47628000,600672123199,0), (49018415,545976859082,1),
  (49528715,1047111233207,1), (50179500,712657458199,0), (52080215,319206555707,1), (53581500,861971238199,0),
  (54121415,168026353457,0), (57183215,1019114899457,0), (60245015,792344596082,0), (61236000,120068393824,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_0 : {xs : List Point // Path 1077858849375 (0,665996901949,0) xs} :=
  ⟨arc6_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_0_ok : Path 1077858849375 (0,665996901949,0) arc6_0 := checkedArc6_0.property

private def arc6_1 : List Point := [
  (61775915,140030019707,0), (62937000,194725283824,0), (66878915,839938363457,0), (68890500,456024398824,0),
  (70591500,530681288824,1), (70961315,537577958957,1), (71442000,568009733824,0), (71981915,461987857832,0),
  (73002515,386397756707,0), (75043715,235217554457,0), (75694500,754651958824,1), (76545000,791980403824,1),
  (77084915,84037352207,1), (78105515,8447251082,0), (79096500,903965738824,0), (80797500,978622628824,0),
  (82187915,783945695957,1), (83208515,708355594832,0), (83349000,12749114449,1), (84199500,50077559449,0),
  (85249715,557175392582,0), (88452000,236719784449,1), (91003500,348705119449,0), (91854000,386033564449,1),
  (92904215,529179058832,1), (93555000,460690454449,1), (93924815,453588957707,0), (94945415,377998856582,1),
  (96106500,572675789449,0), (98658000,684661124449,1), (100048415,48350957,0), (102060000,833974904449,1),
  (103110215,851136896957,0), (103761000,908631794449,0), (105151415,699956694707,0), (107163000,1057945574449,0),
  (108213215,473186391332,0), (109714500,92072060074,1), (111415500,166728950074,1), (111785315,747550462082,1),
  (112805915,671960360957,1), (113967000,278714285074,1), (116518500,390699620074,0), (117908915,294009855332,0),
  (118929515,218419754207,0), (119070000,502684955074,1), (120970715,67239551957,1), (121621500,614670290074,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_1 : {xs : List Point // Path 1077858849375 (61236000,120068393824,1) xs} :=
  ⟨arc6_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_1_ok : Path 1077858849375 (61236000,120068393824,1) arc6_1 := checkedArc6_1.property

private def arc6_2 : List Point := [
  (121991315,1069508300207,1), (123011915,993918199082,0), (125023500,763984070074,0), (126073715,767147895707,1),
  (126724500,838640960074,1), (129135515,540377592332,1), (129276000,950626295074,0), (129645815,1041511966457,1),
  (130126500,987954740074,1), (130666415,965921865332,0), (131176715,389197390082,0), (132678000,22081225699,0),
  (134238515,162427086707,1), (134379000,96738115699,0), (136790015,512381258582,1), (136930500,208723450699,1),
  (137300315,1013515632707,1), (137781000,246051895699,1), (138831215,361201056332,1), (139482000,320708785699,1),
  (139851815,285610955207,1), (140332500,358037230699,1), (140872415,210020854082,0), (141893015,134430752957,0),
  (142033500,432694120699,1), (144585000,544679455699,1), (144954815,985519298957,0), (147136500,656664790699,1),
  (147987000,693993235699,0), (149037215,683158894457,1), (154650515,806342762957,0), (155160815,229618287707,0),
  (156691715,655162560707,0), (157342500,26747281324,0), (159894000,138732616324,1), (160744500,176061061324,1),
  (161794715,277212055082,0), (162445500,250717951324,1), (162815315,201621953957,1), (163296000,288046396324,1),
  (163835915,126031852832,1), (164856515,50441751707,1), (164997000,362703286324,1), (166897715,977120398832,1),
  (167548500,474688621324,1), (168938915,825940196582,0), (170100000,586673956324,0), (170950500,624002401324,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_2 : {xs : List Point // Path 1077858849375 (121621500,614670290074,0) xs} :=
  ⟨arc6_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_2_ok : Path 1077858849375 (121621500,614670290074,0) arc6_2 := checkedArc6_2.property

private def arc6_3 : List Point := [
  (172651500,698659291324,1), (173502000,735987736324,0), (174041915,447989690957,1), (175062515,372399589832,0),
  (175203000,810644626324,0), (177614015,722353761707,1), (178605000,959958406324,1), (180306000,1034615296324,1),
  (180675815,495583458332,0), (181696415,419993357207,0), (182857500,68741781949,0), (184758215,193223053832,0),
  (186259500,218055561949,1), (186799415,42042851582,0), (188811000,330040896949,1), (189861215,893131397582,0),
  (190512000,404697786949,1), (190881815,817541296457,1), (192923015,666361094207,0), (193063500,516683121949,1),
  (194453915,14046517832,1), (194964215,515180891957,1), (196465500,665996901949,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_3 : {xs : List Point // Path 1077858849375 (170950500,624002401324,1) xs} :=
  ⟨arc6_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_3_ok : Path 1077858849375 (170950500,624002401324,1) arc6_3 := checkedArc6_3.property

private def cycle6 : Orbit := (1077858849375, 665996901949, (arc6_0 ++ (arc6_1 ++ (arc6_2 ++ arc6_3))))

set_option maxRecDepth 4096 in
private lemma cycle6_ok : OrbitValid cycle6 :=
  ⟨by decide, by decide, (joinPath arc6_0_ok (joinPath arc6_1_ok (joinPath arc6_2_ok arc6_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc7_0 : List Point := [
  (2581115,302820541052,0), (4168715,1938117502427,1), (6153215,1557056293052,0), (7740815,3192353254427,1),
  (18457115,487907414177,1), (19618200,2946116346364,1), (22169700,2974112680114,0), (25601315,2996378918177,1),
  (27783000,448843375864,0), (28293300,1101157952239,1), (30334500,476839709614,1), (33396300,1157150619739,0),
  (35721000,1613801930239,0), (36317615,291933077927,0), (38272500,1641798263989,0), (39889715,1546168829927,1),
  (41561100,1893454197364,0), (54318600,2033435866114,1), (56162615,2948474080427,0), (57750215,1350194493677,1),
  (59734715,969133284302,0), (61322315,2604430245677,1), (65545200,216473805739,0), (68607000,896784715864,1),
  (71158500,924781049614,0), (71668800,1577095625989,0), (72038615,3133560953552,0), (75610715,1154220157427,0),
  (76771800,1633088293489,1), (77595215,773158948052,1), (79182815,2408455909427,0), (79833600,2313399203614,0),
  (91883615,2556525407927,1), (93471215,958245821177,1), (94122000,1176748053364,1), (95455715,577184611802,0),
  (97043315,2212481573177,1), (100615415,233140777052,1), (104101200,1717388365114,1), (106369200,664415145739,1),
  (106652700,1745384698864,0), (107163000,2397699275239,1), (109744115,2360551071677,1), (114903815,2016507236927,0),
  (118475915,37166440802,0), (120147300,2109025967239,0), (123209100,2789336877364,1), (140049000,1680682060864,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_0 : {xs : List Point // Path 3233576548125 (0,1221853257739,0) xs} :=
  ⟨arc7_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_0_ok : Path 3233576548125 (0,1221853257739,0) arc7_0 := checkedArc7_0.property

private def arc7_1 : List Point := [
  (143480615,2349663608552,1), (144925200,2165329705114,1), (148724100,3069300214864,0), (150538500,2873636948989,1),
  (154196915,2878794316427,0), (155641500,2929629616489,1), (160971300,2556967307239,0), (163325615,1772628062927,1),
  (163522800,2584963640989,1), (166897715,3026863814927,0), (168485315,1428584228177,0), (169136100,59694336739,1),
  (172057415,2682819980177,0), (175259700,1420316156989,1), (177811200,1448312490739,1), (179201615,1957714936052,1),
  (182773715,3211950688052,0), (183424500,2156619734614,1), (184758215,2830889478677,0), (186345815,1232609891927,0),
  (189037800,2864926978489,1), (190852200,2669263712614,0), (199017000,171990742114,0), (199046615,1380679390427,1),
  (200634215,3015976351802,0), (204206315,1036635555677,0), (207408600,479639342989,1), (214922615,1565766263552,0),
  (216907115,1184705054177,0), (218635200,1896253830739,1), (218918700,2977223383864,0), (221470200,3005219717614,1),
  (229351500,2660553742114,1), (229861800,79291770364,1), (232783115,1369791927302,1), (236779200,3173197720114,0),
  (240578100,843591681739,1), (250643615,1173817591052,0), (254215715,2428053343052,1), (256200215,2046992133677,0),
  (257787815,448712546927,1), (261359915,1702948298927,1), (264562200,2400187838239,1), (264845700,247580843239,0),
  (265356000,899895419614,1), (267113700,2428184171989,0), (267624000,3080498748364,1), (270488615,596782045427,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_1 : {xs : List Point // Path 3233576548125 (140049000,1680682060864,1) xs} :=
  ⟨arc7_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_1_ok : Path 3233576548125 (140049000,1680682060864,1) arc7_1 := checkedArc7_1.property

private def arc7_2 : List Point := [
  (272076215,2232079006802,0), (272727000,3136491415864,0), (274060715,1851017797427,1), (275788800,583225777864,1),
  (279220415,1506973962677,1), (283953600,1319529355489,0), (286364615,781868918552,1), (288349115,400807709177,1),
  (290077200,2680151175739,1), (293508815,56763874427,0), (295690500,154881871489,0), (301303800,863189115364,0),
  (305669700,695522183239,1), (306209615,204833372927,0), (309468600,1599492692989,0), (309781715,1459069124927,0),
  (311369315,3094366086302,1), (314941415,1115025290177,0), (321715800,1087159785364,0), (322085615,389920246052,1),
  (322226100,1739474361739,1), (324070115,8859036677,0), (325657715,1644155998052,1), (336004200,3184085183239,0),
  (338555700,3212081516989,1), (339066000,630819545239,1), (339946115,193945909802,1), (341930615,3046461248552,1),
  (344679300,1339126789114,1), (346493700,1143463523239,0), (351596700,1199456190739,0), (357210000,1907763434614,1),
  (357806615,3231548121677,1), (357947100,2131423034239,0), (359791115,2850486912302,0), (361378715,1252207325552,0),
  (368153100,2243408369239,0), (368522915,527102281427,0), (374560200,1451423194489,1), (379239215,1056232989302,0),
  (379379700,426446308864,0), (382811315,2310468741302,0), (384993000,1134753552739,0), (386383415,331127945177,0),
  (390606300,1843060796614,0), (392420700,1647397530739,0), (393157800,1871057130364,1), (395512115,2458538239802,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_2 : {xs : List Point // Path 3233576548125 (270488615,596782045427,0) xs} :=
  ⟨arc7_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_2_ok : Path 3233576548125 (270488615,596782045427,0) arc7_2 := checkedArc7_2.property

private def arc7_3 : List Point := [
  (404243915,135153608927,0), (411388115,2643625112927,1), (415611000,1470709557739,0), (416944715,283223107427,1),
  (417935700,1927360868239,0), (418532315,1918520068802,1), (418672800,2151020467864,0), (420487200,1955357201989,0),
  (422104415,3172755820802,0), (422755200,902383982614,0), (423549000,2635668112114,1), (425306700,930380316364,1),
  (428368500,1610691226489,0), (429248615,2447650776677,0), (431430300,2291002136614,1), (432820715,468309980552,1),
  (436392815,1722545732552,1), (437043600,2999309380489,1), (447109115,2251676440427,1), (450681215,272335644302,1),
  (453373200,1238339987614,0), (453883500,1890654563989,0), (456435000,1918650897739,1), (458986500,1946647231489,1),
  (466924500,3111605785864,1), (469476000,3139602119614,0), (472113815,1330597060052,0), (475685915,2584832812052,0),
  (482830115,1859727767927,1), (482970600,269666839864,1), (484814615,1478666558552,1), (489377700,2711258213239,1),
  (489974315,1134622723802,1), (493546415,2388858475802,0), (506247215,2536927974302,1), (520535615,1086717886052,1),
  (522123215,2722014847427,1), (528897600,773600847364,1), (529267415,1996909803302,1), (532753200,3187195886989,0),
  (535304700,3215192220739,1), (538396115,890743549802,1), (539983715,2526040511177,0), (540124200,2190215335114,1),
  (540918000,689922916489,1), (541968215,2144979301802,1), (543186000,2870526245239,1), (546247800,317260607239,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_3 : {xs : List Point // Path 3233576548125 (395512115,2458538239802,0) xs} :=
  ⟨arc7_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_3_ok : Path 3233576548125 (395512115,2458538239802,0) arc7_3 := checkedArc7_3.property

private def arc7_4 : List Point := [
  (553165200,177590008864,0), (553675500,829904585239,1), (557844215,2330066174927,1), (559828715,1949004965552,0),
  (576355500,902035864,1), (581231700,485549680114,1), (583499700,2666153008864,0), (584293500,1165860590239,1),
  (589396500,1221853257739,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_4 : {xs : List Point // Path 3233576548125 (546247800,317260607239,1) xs} :=
  ⟨arc7_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_4_ok : Path 3233576548125 (546247800,317260607239,1) arc7_4 := checkedArc7_4.property

private def cycle7 : Orbit := (3233576548125, 1221853257739, (arc7_0 ++ (arc7_1 ++ (arc7_2 ++ (arc7_3 ++ arc7_4)))))

set_option maxRecDepth 4096 in
private lemma cycle7_ok : OrbitValid cycle7 :=
  ⟨by decide, by decide, (joinPath arc7_0_ok (joinPath arc7_1_ok (joinPath arc7_2_ok (joinPath arc7_3_ok arc7_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc8_0 : List Point := [
  (6153215,2204475132248,1), (7144200,932978301361,0), (10178915,2501858410748,0), (11256215,258729936623,0),
  (13240715,40980674123,1), (13891500,2607470129986,0), (16812815,942462620873,0), (17463600,2352703492861,0),
  (17860500,168678389986,1), (21035700,2097936855736,1), (21462215,2834392641623,0), (21915815,2230293973373,0),
  (22426115,2359077108623,1), (22993115,3220742047373,1), (24607800,1843170218611,0), (25004700,2892721663861,0),
  (27529115,413331912998,0), (28096115,1274996851748,1), (28549715,670898183498,0), (38896200,824103670111,1),
  (42468300,569337032986,0), (42865200,1618888478236,1), (51059615,603084841748,0), (52533815,256552443998,0),
  (53044115,385335579248,1), (53581500,854588566861,1), (56162615,1890916194248,1), (56756700,2783847032611,1),
  (58147115,1673166931748,1), (60328800,2529080395486,0), (60725700,345055292611,1), (63760415,3089781419498,0),
  (71045100,1764780484111,0), (75043715,188739102248,1), (76517915,3075783252623,1), (77028215,3204566387873,0),
  (78189300,1255247209861,1), (78586200,2304798655111,0), (81110615,1001254921748,0), (81677615,1862919860498,1),
  (104641115,1191007850498,1), (111218315,2132306805248,0), (111728615,2261089940498,1), (114307200,2990708831986,0),
  (121054500,1431624112486,1), (124626600,1176857475361,0), (128198700,922090838236,0), (128625215,776662110998,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_0 : {xs : List Point // Path 3233576548125 (0,1442511575611,0) xs} :=
  ⟨arc8_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_0_ok : Path 3233576548125 (0,1442511575611,0) arc8_0 := checkedArc8_0.property

private def arc8_1 : List Point := [
  (130099415,430129713248,1), (130609715,558912848498,1), (131770800,667324201111,0), (132167700,1716875646361,1),
  (135259115,2450842869248,1), (138915000,157790926861,0), (145465115,1792929026123,1), (146059200,2881834200736,0),
  (156775500,2117534289361,1), (159696815,1432398461498,1), (160347600,1862767652236,1), (160744500,2912319097486,0),
  (163268915,2333880408248,1), (164799815,2720229813998,1), (169449215,1378583286623,0), (169902815,774484618373,0),
  (170413115,903267753623,0), (174636000,843701103736,1), (178208100,588934466611,0), (185749200,1128952637611,1),
  (192866315,102572608373,1), (199500215,1776753366623,1), (203609700,3088696000111,1), (204149615,435106839248,1),
  (210357000,1529611280611,1), (213929100,1274844643486,1), (217501200,1020078006361,1), (228587315,2650238979623,1),
  (234767615,1694941857998,1), (235361700,2979821368861,0), (237262415,1605975730748,1), (239330700,541029628861,0),
  (246078000,2215521457486,1), (246447815,690495617123,0), (249650100,1960754820361,1), (253081715,2364676375373,0),
  (253222200,1705988183236,0), (256200215,636680442248,0), (256794300,1451221546111,1), (257731115,1023029847998,1),
  (258184715,418931179748,0), (263938500,941688271861,1), (267907500,1736473079986,0), (270431915,276149877623,1),
  (271082700,432154997611,0), (277065815,1950330635873,0), (281799000,2901431634361,1), (285768000,462639894361,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_1 : {xs : List Point // Path 3233576548125 (128625215,776662110998,1) xs} :=
  ⟨arc8_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_1_ok : Path 3233576548125 (128625215,776662110998,1) arc8_1 := checkedArc8_1.property

private def arc8_2 : List Point := [
  (288802715,1678766198498,1), (288943200,2391898360111,1), (292885115,2709031280498,1), (293905715,2966597550998,1),
  (295946915,248153543873,1), (303628500,2422383256861,1), (306152915,2823816248873,0), (310772700,1912849982611,1),
  (317520000,353765263111,0), (318400115,2681034946748,0), (321092100,98998625986,0), (321972215,348940345373,0),
  (323503115,735289751123,0), (328606115,2023121103623,0), (335380500,2313508625611,0), (335750315,592508448998,1),
  (338952600,2058741988486,1), (339322415,1493990395748,0), (340399715,2484438469748,0), (341930615,2870787875498,1),
  (345502715,538693274123,1), (346096800,1549208714236,1), (346466615,63377741123,0), (347487215,320944011623,0),
  (352136615,2212874032373,0), (353241000,1039675439986,1), (357210000,1834460248111,0), (359734415,178162709498,1),
  (360385200,530142165736,1), (363957300,275375528611,1), (370450715,2882608549748,1), (375553715,936863354123,1),
  (378245700,2489885528236,0), (381817800,2235118891111,0), (382187615,2611044112373,1), (392534100,1470818979736,1),
  (392903915,2081913404498,0), (394434815,2468262810248,1), (399537815,522517614623,0), (399678300,961285705486,0),
  (400075200,2010837150736,1), (401068715,908867020373,0), (404640815,1810348967123,0), (405718115,2800797041123,1),
  (406171715,2196698372873,1), (411274715,250953177248,1), (413966700,3175795705111,0), (417538800,2921029067986,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_2 : {xs : List Point // Path 3233576548125 (285768000,462639894361,0) xs} :=
  ⟨arc8_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_2_ok : Path 3233576548125 (285768000,462639894361,0) arc8_2 := checkedArc8_2.property

private def arc8_3 : List Point := [
  (417935700,737003965111,0), (423521915,108171875123,0), (424683000,2411495793736,0), (428255100,2156729156611,1),
  (429702215,2386451301623,0), (431827200,1901962519486,0), (434805215,440706105998,0), (435399300,1647195882361,1),
  (441892715,1510788195998,0), (442543500,1137662608111,1), (445975115,2541053277998,0), (446485415,2669836413248,0),
  (446512500,1932447416236,1), (452665715,1714539291623,0), (453259800,373362696736,0), (453656700,1422914141986,1),
  (459299615,155143501748,0), (460404000,3097405970611,0), (464373000,658614230611,0), (464402615,1442974854248,0),
  (471120300,2333106059236,1), (471517200,149080956361,1), (477103415,696094883873,0), (478264500,1823572784986,1),
  (485408700,1314039510736,0), (487366115,771062844248,0), (492469115,2058894196748,0), (493489715,2316460467248,0),
  (499556615,3128976286748,1), (499697100,294972962236,0), (500094000,1344524407486,1), (507238200,834991133236,0),
  (511803815,2986194984623,0), (517984115,2030897862998,1), (518437715,1426799194748,1), (531846000,1235649776236,1),
  (535277615,2443066109873,0), (535418100,980883139111,0), (535815000,2030434584361,0), (538990200,726116501986,1),
  (542562300,471349864861,1), (545993915,1913935401998,0), (546050615,2646817205498,0), (547071215,2904383475998,1),
  (549055715,2686634213498,0), (552174215,958638280373,1), (552627815,354539612123,0), (553138115,483322747373,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_3 : {xs : List Point // Path 3233576548125 (417538800,2921029067986,1) xs} :=
  ⟨arc8_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_3_ok : Path 3233576548125 (417538800,2921029067986,1) arc8_3 := checkedArc8_3.property

private def arc8_4 : List Point := [
  (553278600,2940626501611,0), (558241115,1771154099873,1), (560422800,2431093227361,1), (560819700,247068124486,1),
  (571536000,2716344761236,1), (578142815,326543278373,1), (578283300,1157260041736,0), (582225215,1356808360373,1),
  (589396500,1442511575611,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_4 : {xs : List Point // Path 3233576548125 (553138115,483322747373,0) xs} :=
  ⟨arc8_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_4_ok : Path 3233576548125 (553138115,483322747373,0) arc8_4 := checkedArc8_4.property

private def cycle8 : Orbit := (3233576548125, 1442511575611, (arc8_0 ++ (arc8_1 ++ (arc8_2 ++ (arc8_3 ++ arc8_4)))))

set_option maxRecDepth 4096 in
private lemma cycle8_ok : OrbitValid cycle8 :=
  ⟨by decide, by decide, (joinPath arc8_0_ok (joinPath arc8_1_ok (joinPath arc8_2_ok (joinPath arc8_3_ok arc8_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc9_0 : List Point := [
  (199715,8836238597429,0), (2051915,6845284507304,1), (3072515,5462265620054,1), (3582815,4770756176429,0),
  (4252500,3293833776628,0), (4914000,2114358604753,1), (6153215,5439350102429,1), (7325015,9041130284429,0),
  (8685815,11867826782054,1), (9355500,2201976760378,1), (9895415,9709724210429,1), (10216715,9793298451179,1),
  (10745915,13227930151679,0), (11256215,12536420708054,1), (11577515,12619994948804,0), (12106715,2042461607429,1),
  (13958915,51507517304,0), (14458500,1110119744128,0), (14998415,2794629774179,1), (15120000,13942809614128,0),
  (15970500,4419390083503,1), (18211415,3630372181679,1), (21073500,3327533067253,0), (22963500,3961079731003,0),
  (23625000,2781604559128,0), (24013715,9260849659304,1), (24335015,9344423900054,0), (26176500,2235676051003,1),
  (28066500,2869222714753,1), (28266215,12839714323679,1), (30118415,10848760233554,0), (31279500,1143819034753,0),
  (38283215,13796774177429,1), (38934000,13518198552253,0), (39473915,7512530461679,0), (39784500,3994779021628,0),
  (40173215,6045937333679,1), (40824000,139580174128,1), (41485500,12972270044128,1), (43064915,6798105500429,0),
  (43375500,13605816707878,0), (44037000,12426341536003,1), (45276215,13143007939304,0), (46588500,11880413027878,0),
  (46958315,2041113635804,0), (47628000,8025214180378,1), (48167915,13895176106054,1), (48489215,13978750346804,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_0 : {xs : List Point // Path 14012165041875 (0,8874436304128,0) xs} :=
  ⟨arc9_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_0_ok : Path 14012165041875 (0,8874436304128,0) arc9_0 := checkedArc9_0.property

private def arc9_1 : List Point := [
  (49990500,1811064989128,1), (51380915,718753471679,1), (51691500,10788556011628,0), (53581500,11422102675378,1),
  (53762315,2162431082054,0), (54243000,10242627503503,1), (56143715,3606108692429,0), (56483915,7815824077304,0),
  (57523415,10558946334179,0), (58684500,10330245659128,0), (59346000,9150770487253,0), (59545715,3666767415554,0),
  (60396215,7184973356804,1), (61236000,9784317151003,1), (61435715,9928095613679,0), (62748000,13093587490378,1),
  (64327415,10680263780429,1), (64449000,8058913471003,1), (64648715,10763838021179,1), (65688215,13506960278054,0),
  (66009515,13590534518804,0), (67851000,12001730474128,1), (68390915,1022047087304,0), (69552000,6967056454753,0),
  (69751715,3848743584929,0), (71442000,7600603118503,0), (72103500,6421127946628,0), (73682915,7344034008554,0),
  (74655000,5875199438503,0), (75024815,6044589362054,0), (77916515,6796757528804,1), (78445715,10231389229304,0),
  (78767015,10314963470054,1), (79096500,5962817594128,0), (80127815,13141659967679,1), (81337415,10983557396054,0),
  (82309500,4237413914128,1), (82698215,13810253893679,0), (85911215,633831259304,0), (86081315,9744771472679,1),
  (86440415,4068462959804,1), (87412500,3145556897878,0), (88263000,7634302409128,0), (89653415,4904205367304,0),
  (90674015,3521186480054,1), (92704500,7721920564753,0), (93366000,6542445392878,1), (96768000,10485262396003,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_1 : {xs : List Point // Path 14012165041875 (48489215,13978750346804,0) xs} :=
  ⟨arc9_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_1_ok : Path 14012165041875 (48489215,13978750346804,0) arc9_1 := checkedArc9_1.property

private def arc9_2 : List Point := [
  (98469000,5450588376628,0), (100170000,415914357253,1), (100539815,13505612306429,0), (102921215,937124874929,0),
  (103572000,4358731360378,0), (106852415,4432415298554,0), (109725215,1058442321179,1), (110915915,8786363647304,0),
  (111226500,2720945836003,0), (111936515,7403344760054,1), (113116500,3354492499753,0), (113297315,10230041257679,0),
  (113778000,2175017327878,1), (120101315,10351358703929,0), (123322500,1170778467253,0), (123984000,14003468337253,0),
  (127075415,5571451321679,0), (128096015,4188432434429,1), (129087000,12911611321003,1), (130987715,4940600601179,1),
  (131838215,8458806542429,1), (132489000,2842263282253,0), (132877715,11201928799304,1), (133709315,10593993596429,0),
  (135769415,11954096966054,0), (136080000,12453300968503,1), (136090715,12037671206804,0), (136741500,11273825796628,0),
  (136930500,2929881437878,0), (137451515,852202662554,0), (137592000,1750406266003,0), (138982415,12789839373554,1),
  (139832915,2295880272929,0), (140143500,1204477757878,0), (141193715,5122576770554,1), (141844500,10181968780378,1),
  (142695000,658549249753,0), (143734500,10815515444128,1), (144255515,973520108804,0), (145246500,112620741628,0),
  (146947500,9090111764128,0), (147997715,5243894216804,0), (148837500,9723658427878,0), (149499000,8544183256003,0),
  (149688000,200238897253,1), (150349500,13032928767253,0), (152779415,12257390581679,1), (153100715,12340964822429,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_2 : {xs : List Point // Path 14012165041875 (96768000,10485262396003,1) xs} :=
  ⟨arc9_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_2_ok : Path 14012165041875 (96768000,10485262396003,1) arc9_2 := checkedArc9_2.property

private def arc9_3 : List Point := [
  (154140215,1071922037429,0), (154461515,1155496278179,1), (154602000,7452326239753,1), (155452500,11941071751003,0),
  (155992415,13093132989179,1), (157342500,12574618414753,0), (158004000,11395143242878,0), (161095415,6178038552929,1),
  (161595000,6994015887253,0), (162134915,8921160809804,0), (162445500,11482761398503,0), (163957500,779866696003,1),
  (165518015,4855678388804,1), (166698000,5902158871003,0), (166878815,7682374886429,0), (167548500,10390904382253,0),
  (168938915,9042478256054,0), (169260215,9126052496804,1), (170621015,11952748994429,1), (171981815,767280450179,0),
  (172151915,9878220663554,1), (172651500,9299047366003,1), (173002415,13396426604804,1), (173191415,12621342920429,1),
  (173313000,8119572194128,1), (173682815,7803692332679,0), (174041915,2127383819804,0), (175203000,8753118857878,0),
  (175864500,7573643686003,1), (178294415,5706248484179,1), (178785815,888597896429,1), (180306000,7661261841628,0),
  (180967500,6481786669753,0), (181507415,6541990891679,1), (181818000,10970532181003,0), (182546915,9285113148554,0),
  (183519000,5935858161628,1), (185409000,6569404825378,0), (185419715,5911140171179,1), (185948915,9345771871679,1),
  (186270215,9429346112429,0), (186459215,8654262428054,1), (186780515,8737836668804,0), (187631015,12256042610054,0),
  (187960500,6023476317253,1), (188622000,4844001145378,1), (191543315,11625191889554,1), (193063500,4931619301003,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_3 : {xs : List Point // Path 14012165041875 (153100715,12340964822429,1) xs} :=
  ⟨arc9_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_3_ok : Path 14012165041875 (153100715,12340964822429,1) arc9_3 := checkedArc9_3.property

private def arc9_4 : List Point := [
  (193725000,3752144129128,0), (194435015,12377360056304,0), (194575500,8240889640378,0), (196465500,8874436304128,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_4 : {xs : List Point // Path 14012165041875 (193063500,4931619301003,0) xs} :=
  ⟨arc9_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_4_ok : Path 14012165041875 (193063500,4931619301003,0) arc9_4 := checkedArc9_4.property

private def cycle9 : Orbit := (14012165041875, 8874436304128, (arc9_0 ++ (arc9_1 ++ (arc9_2 ++ (arc9_3 ++ arc9_4)))))

set_option maxRecDepth 4096 in
private lemma cycle9_ok : OrbitValid cycle9 :=
  ⟨by decide, by decide, (joinPath arc9_0_ok (joinPath arc9_1_ok (joinPath arc9_2_ok (joinPath arc9_3_ok arc9_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc10_0 : List Point := [
  (1341900,13836490655384,0), (4063500,5477718608759,1), (4263215,137709831412,0), (5103000,8220840865634,0),
  (5613300,7529331422009,0), (5953500,11739046806884,0), (6153215,4329901585162,1), (8826300,8365073829509,0),
  (9676800,11883279770759,1), (9865800,11108196086384,1), (10716300,614236985759,1), (11917715,4505137896412,0),
  (12106715,7726790080162,1), (12957215,8212059865162,0), (13618715,5475677466412,0), (14968800,4193101650134,0),
  (15800400,3585166447259,0), (17860500,4945269816884,1), (18181800,5028844057634,1), (19221300,7771966314509,1),
  (20563200,6472521668009,0), (20611715,12579487930162,1), (21273215,9843105531412,0), (22113000,8524134481259,1),
  (22123715,10328375316412,1), (22623300,7832625037634,0), (22974215,10813645101412,0), (26565215,1964211383287,0),
  (27415715,2449481168287,1), (28077215,13725263811412,0), (28266215,2934750953287,1), (28557900,309595398509,1),
  (29778215,683638339537,0), (30628715,1168908124537,1), (31479215,1654177909537,0), (32130000,9481194335009,1),
  (32470200,13690909719884,0), (33320700,3196950619259,1), (34020000,1730357491259,0), (35191800,5332137673259,1),
  (35361900,430912844759,0), (35920715,7302179018287,1), (36582215,4565796619537,0), (37432715,5051066404537,0),
  (38283215,5536336189537,1), (39123000,8827428096884,0), (42336000,9663170504384,1), (43035300,8196577376384,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_0 : {xs : List Point // Path 14012165041875 (0,1123770260009,0) xs} :=
  ⟨arc10_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_0_ok : Path 14012165041875 (0,1123770260009,0) arc10_0 := checkedArc10_0.property

private def arc10_1 : List Point := [
  (43386215,8447954899537,1), (43885800,11714783317634,1), (44236715,8933224684537,1), (45087215,9418494469537,1),
  (45227700,10415338671134,0), (47098800,12550525725134,0), (47638715,10874303824537,1), (48138300,1281482940134,1),
  (48969900,673547737259,1), (49990500,13302693891884,0), (51351300,2117225347634,0), (51891215,13300652749537,0),
  (53392500,13363352615009,0), (54243000,2869393514384,0), (55282500,5612515771259,0), (58033715,5907028386412,1),
  (58495500,6448258178759,0), (58884215,6392298171412,1), (59535000,9191380435634,1), (59545715,3655915772662,1),
  (60396215,4141185557662,1), (61246715,4626455342662,0), (62947715,5596994912662,1), (63258300,9335613399509,1),
  (63598500,13545328784384,1), (65688215,10274456451412,1), (66490200,285331909259,0), (66538715,10759726236412,1),
  (67200215,8023343837662,1), (67389215,11244996021412,0), (72292500,5915809386884,1), (72613800,5999383627634,1),
  (75705215,12876041687662,1), (76204800,5284958666384,1), (76545000,9494674051259,1), (77406215,13846581257662,0),
  (79758000,10330416458759,0), (81307800,12382029272009,1), (82139400,11774094069134,1), (82649700,11082584625509,0),
  (83359715,3231304710787,0), (84210215,3716574495787,0), (84520800,13217771679509,0), (85060715,4201844280787,0),
  (87242400,4858999632884,0), (88943400,11895411515384,0), (89623800,6302677243259,0), (90663300,9045799500134,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_1 : {xs : List Point // Path 14012165041875 (43035300,8196577376384,0) xs} :=
  ⟨arc10_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_1_ok : Path 14012165041875 (43035300,8196577376384,0) arc10_1 := checkedArc10_1.property

private def arc10_2 : List Point := [
  (92005200,7746354853634,1), (92715215,8569272345787,0), (94046400,4980317079134,0), (96768000,10633710074384,0),
  (97467300,9167116946384,0), (98007215,690378197662,0), (98809200,7867672299884,0), (99519215,12451430625787,0),
  (99708215,1660917767662,1), (100369715,12936700410787,0), (101530800,13521065295134,0), (102921215,380344723912,1),
  (103572000,10755027520634,0), (105472715,1836154078912,0), (106803900,1704746030384,1), (106822800,5830887174509,0),
  (107173715,2806693648912,1), (109015200,8049648469259,0), (113316215,9425234327662,0), (113977715,6688851928912,0),
  (114477300,9470410562009,1), (114828215,7174121713912,1), (115308900,8862475359134,1), (115678715,7659391498912,0),
  (119580300,2555316125759,0), (120071700,11749830579884,0), (120411900,1947380922884,1), (121632215,11056279993912,1),
  (122793300,3391058533259,0), (123333215,12026819563912,0), (124834500,625020758759,0), (125174700,4834736143634,0),
  (125685000,4143226700009,0), (126724500,6886348956884,0), (129937500,7722091364384,0), (130987715,2382082587037,0),
  (132688715,3352622157037,0), (135040500,806996928134,1), (137980715,9485893050787,0), (138831215,9971162835787,1),
  (139992300,2919268464509,1), (140343215,7720050222037,1), (141334200,1619823818009,1), (141844500,928314374384,0),
  (142184700,5138029759259,1), (143083715,12397511760787,0), (144055800,7273216813259,0), (144784715,13368051330787,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_2 : {xs : List Point // Path 14012165041875 (90663300,9045799500134,1) xs} :=
  ⟨arc10_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_2_ok : Path 14012165041875 (90663300,9045799500134,1) arc10_2 := checkedArc10_2.property

private def arc10_3 : List Point := [
  (145635215,13853321115787,0), (146485715,326425858912,1), (146947500,8025384980009,0), (147987000,10768507236884,1),
  (147997715,12087478287037,0), (148848215,12572748072037,0), (148988700,5259347205509,1), (153289715,4208584138912,0),
  (154091700,12356417811134,0), (154801715,1957471525162,1), (155652215,2442741310162,0), (158344200,1923117433634,1),
  (158684400,6132832818509,1), (160215300,4058304487634,1), (161605715,5839629805162,0), (162596700,5501982098009,1),
  (163107000,4810472654384,0), (165488400,6254150264759,1), (165858215,8265978730162,0), (168909300,10440950132009,0),
  (169449215,13428710053912,1), (172122300,11276692539509,1), (172972800,782733438884,0), (175354200,2226411049259,1),
  (176253215,3298703292037,0), (176914715,562320893287,1), (177954215,4269242862037,0), (178804715,4754512647037,1),
  (179266500,1595560328759,0), (180117000,5113766270009,1), (180306000,4338682585634,1), (180316715,2503400033287,1),
  (183057215,7180861572037,1), (183907715,7666131357037,1), (184569215,4929748958287,0), (184758215,8151401142037,1),
  (185919300,10744243747634,0), (186270215,5900288528287,1), (186750900,10136308544759,0), (187120715,6385558313287,1),
  (187971215,6870828098287,0), (189132300,11579986155134,1), (190512000,4520658755009,1), (190711715,11548289637037,1),
  (191562215,12033559422037,0), (191853900,3221214108509,1), (192412715,12518829207037,1), (193074215,9782446808287,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_3 : {xs : List Point // Path 14012165041875 (144784715,13368051330787,0) xs} :=
  ⟨arc10_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_3_ok : Path 14012165041875 (144784715,13368051330787,0) arc10_3 := checkedArc10_3.property

private def arc10_4 : List Point := [
  (193924715,10267716593287,0), (194235300,4664891718884,0), (195274800,7408013975759,0), (196465500,1123770260009,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_4 : {xs : List Point // Path 14012165041875 (193074215,9782446808287,0) xs} :=
  ⟨arc10_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_4_ok : Path 14012165041875 (193074215,9782446808287,0) arc10_4 := checkedArc10_4.property

private def cycle10 : Orbit := (14012165041875, 1123770260009, (arc10_0 ++ (arc10_1 ++ (arc10_2 ++ (arc10_3 ++ arc10_4)))))

set_option maxRecDepth 4096 in
private lemma cycle10_ok : OrbitValid cycle10 :=
  ⟨by decide, by decide, (joinPath arc10_0_ok (joinPath arc10_1_ok (joinPath arc10_2_ok (joinPath arc10_3_ok arc10_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc11_0 : List Point := [
  (1530900,5447205884443,0), (1832675,23007219880124,0), (2075220,3777877824043,0), (4592700,21279132620068,1),
  (4622315,6500768143349,1), (5200655,5231787655574,0), (5813015,15757289292224,0), (6055560,16792813457743,1),
  (7343915,16849146308474,0), (8874815,17941003324724,0), (9423540,6463846084018,0), (11260620,829863880168,0),
  (13195355,2526408604199,1), (14726255,3618265620449,0), (16159500,11027808411943,0), (23814000,12774779637943,0),
  (24183815,3637676411849,1), (26327075,15255035064749,0), (29695055,22701499915574,1), (30005640,19008070026268,0),
  (30035255,14536835782949,1), (30647615,25062337419599,1), (31838315,9096961493099,0), (32387040,11704759762018,1),
  (33067440,9618099686518,1), (33709415,2024154376724,0), (33917940,7009774592143,0), (34593935,6017924707274,1),
  (36741600,23572032354193,1), (38204460,19085713191868,1), (39735360,14390728021993,0), (40751555,22179834896699,0),
  (41266260,9695742852118,1), (41572440,8756745818143,1), (41636075,951708151874,1), (43103340,4061760648268,1),
  (43166975,2043565168124,0), (48002220,14259705180043,1), (48988800,11234048070568,1), (50209115,22199245688099,0),
  (54529655,6784650967574,1), (55720355,16041172116449,0), (57251255,17133029132699,1), (57591455,8968365000074,0),
  (59734715,20585723652974,1), (62150135,449453924399,1), (64229760,14936656530118,1), (65216340,11910999420643,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_0 : {xs : List Point // Path 25221897075375 (0,10142191054318,0) xs} :=
  ⟨arc11_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_0_ok : Path 25221897075375 (0,10142191054318,0) arc11_0 := checkedArc11_0.property

private def arc11_1 : List Point := [
  (66747240,7216014250768,0), (67661375,19513277428124,1), (72560255,2829702219824,0), (73415160,11988642586243,1),
  (75014100,7084991408818,1), (76783140,1659675212518,1), (77765315,16630774905224,0), (80151120,16552604914168,0),
  (82085855,1216180184699,0), (89706335,20102880216899,0), (91241640,7761942758893,1), (93686675,12852949628999,0),
  (94235400,23802535502068,0), (96748475,15036663661499,1), (98585555,21391271496074,1), (100052820,5961591856543,0),
  (100359000,5022594822568,1), (101069015,24843966016349,0), (102599915,713925957224,1), (103790615,9970447106099,1),
  (104951700,16159536388318,1), (106580255,18685892444699,0), (108625860,4891571980618,0), (110156760,196586810743,1),
  (111143340,22392826776643,0), (111687660,20723498716243,1), (112674240,17697841606768,0), (113524740,15089516512393,1),
  (117568715,19797160252349,0), (119711975,6192621829874,1), (120630515,21980874284849,1), (121179240,16836487738393,1),
  (122710140,12141502568518,1), (122773775,8376335862374,1), (123420155,5474422548074,0), (124032515,15999924184724,1),
  (124241040,7446517398643,1), (127064700,24008775160693,0), (127094315,18183638217224,0), (128595600,19313789990818,1),
  (131040635,24361122580274,1), (132201720,8254491590668,0), (132605555,12025564645574,0), (134136455,13117421661824,1),
  (135569700,23147421292318,0), (135637740,22938755284768,0), (137164235,3506653569899,1), (143594015,13136832453224,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_1 : {xs : List Point // Path 25221897075375 (65216340,11910999420643,0) xs} :=
  ⟨arc11_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_1_ok : Path 25221897075375 (65216340,11910999420643,0) arc11_1 := checkedArc11_1.property

private def arc11_2 : List Point := [
  (143836560,23016398450368,1), (144823140,19990741340893,1), (145465115,6064025336849,0), (147884940,10600771001143,0),
  (150636155,8070615897824,1), (150976355,25127848840574,1), (153119615,11523310418099,0), (156083760,10678414166743,1),
  (158596835,18792651797399,0), (159451740,349446793018,1), (162275400,16911704555068,1), (162819720,15242376494668,0),
  (163738260,12425385392743,1), (163806300,12216719385193,0), (165638975,13726435241999,0), (166251335,24251936878649,1),
  (167476055,20081043076574,1), (168943320,21684332890543,0), (169006955,21172900092824,0), (171150215,7568361670349,1),
  (172311300,11355365516818,0), (173842200,6660380346943,0), (178532555,19559378057699,1), (181560335,9948609965774,0),
  (181564740,8198685565393,0), (183027600,3712366403068,1), (184558500,24239278308568,1), (191600640,2642346527143,0),
  (193131540,23169258432643,1), (194968620,17535276228793,0), (195032255,14512572293699,0), (195984815,16873409797724,0),
  (197175515,908033871224,1), (197486100,9814633949443,1), (197515715,17965266813974,0), (200479860,633329617243,0),
  (201496055,10715336226074,0), (203026955,11807193242324,1), (204154020,14587262284918,1), (207522000,4258294911193,0),
  (207585635,3288282166649,1), (209052900,24785206816693,1), (216707400,1310280967318,1), (218238300,21837192872818,0),
  (219526655,6760387478324,0), (219769200,17142207702943,0), (221057555,7852244494574,0), (223541015,11304939014849,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_2 : {xs : List Point // Path 25221897075375 (143594015,13136832453224,1) xs} :=
  ⟨arc11_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_2_ok : Path 25221897075375 (143594015,13136832453224,1) arc11_2 := checkedArc11_2.property

private def arc11_3 : List Point := [
  (224731715,20561460163724,0), (224974260,1179258125368,0), (225960840,23375498091268,0), (226811340,20767172996893,0),
  (227487335,17482423377899,1), (228954600,14194193759068,1), (234529475,12416206822499,0), (235690560,18758156086993,1),
  (235996740,17819159053018,1), (238509815,5166276234599,1), (240040715,6258133250849,1), (240895620,2795206509418,1),
  (242183975,17875491903749,0), (248613755,2283773711699,0), (250450835,8638381546274,1), (250455240,23921426599393,0),
  (251918100,19435107437068,0), (251986140,19226441429518,1), (257492975,3572164990874,1), (259023875,4664022007124,0),
  (259640640,20973412655518,1), (260797320,17426090527168,1), (261103500,16487093493193,0), (262391855,12110486857949,1),
  (262698035,17373237676274,0), (263004215,22635988494599,0), (263344415,14471324361974,0), (263922755,13202343874199,0),
  (264535115,23727845510849,0), (267839460,21051055821118,1), (270386555,9405107806574,1), (277092900,17894375869693,1),
  (278007035,3069910763399,0), (278623800,13199390699818,0), (286580075,24317448299624,0), (286822620,13277033865418,1),
  (287226455,21415534985324,0), (289029515,15975660695474,1), (291478955,7633873091324,0), (296314200,9390022887568,1),
  (296382240,9181356880018,1), (297913140,4486371710143,0), (297942755,3836637023699,0), (299473655,4928494039949,1),
  (300358175,8922264370499,1), (304032335,21631480039649,0), (305567640,6233342936143,1), (306418140,3625017841768,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_3 : {xs : List Point // Path 25221897075375 (223541015,11304939014849,1) xs} :=
  ⟨arc11_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_3_ok : Path 25221897075375 (223541015,11304939014849,1) arc11_3 := checkedArc11_3.property

private def arc11_4 : List Point := [
  (308931215,4947904831349,0), (310772700,15492290433943,1), (312605375,17657120500499,0), (315973355,25103585351324,0),
  (317134440,21203915803393,1), (317504255,973545292199,0), (318456815,3334382796224,1), (318971520,15569933599543,0),
  (319341335,7328153126774,0), (323019900,3154306150318,0), (325498955,23490063316199,1), (326626020,17316904825543,1),
  (326995835,12787438208024,1), (327914375,3353793587624,0), (329687820,7926934485793,0), (333055800,22819864187443,1),
  (342309240,19663184236018,1), (348977160,24435812571493,0), (350508060,19740827401618,0), (351494640,16715170292143,0),
  (352345140,14106845197768,0), (353637900,10142191054318,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_4 : {xs : List Point // Path 25221897075375 (306418140,3625017841768,0) xs} :=
  ⟨arc11_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_4_ok : Path 25221897075375 (306418140,3625017841768,0) arc11_4 := checkedArc11_4.property

private def cycle11 : Orbit := (25221897075375, 10142191054318, (arc11_0 ++ (arc11_1 ++ (arc11_2 ++ (arc11_3 ++ arc11_4)))))

set_option maxRecDepth 4096 in
private lemma cycle11_ok : OrbitValid cycle11 :=
  ⟨by decide, by decide, (joinPath arc11_0_ok (joinPath arc11_1_ok (joinPath arc11_2_ok (joinPath arc11_3_ok arc11_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc12_0 : List Point := [
  (3601715,32208664803004,1), (4762800,33039204825278,0), (6153215,8551762784254,0), (10716300,18177817659653,1),
  (11256215,3274453872379,1), (13807715,21654046979254,1), (20071800,12839850024653,0), (21462215,34756331174254,0),
  (26025300,40014957984653,1), (33679800,8897033021528,1), (34219715,544811331754,0), (41334300,19815603184028,1),
  (43035300,3559065386528,1), (44425715,32026688633629,1), (56643300,41652743509028,0), (57183215,39851663916754,0),
  (58344300,25396205711528,0), (59734715,16194761898004,0), (64297800,10534818545903,1), (65998800,36314775874028,1),
  (67389215,29297046093004,0), (73653300,5196850910903,0), (75043715,362835162379,0), (75184200,15787863968528,0),
  (80146715,37122021376129,0), (82698215,13465119357379,1), (87801215,8187810445504,0), (90352715,26567403552379,1),
  (95085900,27361548340778,1), (98007215,39669687747379,1), (102570300,23091174232778,1), (103110215,34392378835504,1),
  (110764715,5458167904879,1), (113316215,23837761011754,1), (116518500,7489750645028,0), (118049400,18080763702653,1),
  (121111200,39262789817903,0), (125533800,13810389594653,1), (125703900,28999333865153,1), (133728215,2728525364254,0),
  (136279715,21108118471129,1), (140842800,35647529919653,1), (141012900,8799979064528,0), (141382715,15830809559254,0),
  (143934215,34210402666129,0), (148667400,19718549227028,0), (154791000,20046106331903,1), (159383700,9782650379153,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_0 : {xs : List Point // Path 42036495125625 (0,28113716507528,0) xs} :=
  ⟨arc12_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_0_ok : Path 42036495125625 (0,28113716507528,0) arc12_0 := checkedArc12_0.property

private def arc12_1 : List Point := [
  (162445500,30964676494403,0), (164346215,13101167018629,0), (166897715,31480760125504,0), (170100000,41883246656903,1),
  (171630900,10437764588903,1), (182347200,501865741028,0), (185409000,21683891856278,0), (187309715,10371524478004,0),
  (194594400,1156979950778,0), (200718000,1484537055653,0), (205310700,33257576228528,0), (208372500,12403107218153,1),
  (214326000,39578215178153,0), (217927715,20744166132379,1), (221980500,8460290215028,0), (225582215,33846450327379,1),
  (229635000,19378860377528,0), (233236715,4912239396754,1), (238990500,14040892742528,1), (240891215,18014523591754,1),
  (244944000,41216000702528,0), (246645000,24959462905028,1), (248545715,31116807786754,1), (256200215,2182596856129,0),
  (260253000,21016645901903,1), (263854715,15284881051129,0), (265015800,25942134219653,0), (267907500,31935216064403,0),
  (271509215,28387165246129,0), (272670300,36860704382153,1), (274060715,4730263227379,0), (277263000,26597248429403,0),
  (279163715,41489449441129,1), (280324800,5742779419028,1), (281715215,17832547422379,1), (283216500,11735861263778,0),
  (286278300,32917887379028,0), (294472715,25657522705504,0), (301587300,12718532578403,0), (302127215,38759806900504,0),
  (304678715,15102904881754,0), (309241800,23637102740903,1), (309781715,9825595969879,0), (310942800,7380564943403,1),
  (312333215,28205189076754,1), (313834500,13373646788153,1), (317066400,7708122048278,0), (317436215,22927880164879,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_1 : {xs : List Point // Path 42036495125625 (159383700,9782650379153,0) xs} :=
  ⟨arc12_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_1_ok : Path 42036495125625 (159383700,9782650379153,0) arc12_1 := checkedArc12_1.property

private def arc12_2 : List Point := [
  (321489000,24292216950653,1), (324550800,3437747940278,1), (326251800,29217705268403,1), (327642215,12373262341129,1),
  (333906300,40136275430903,0), (335296715,25475546536129,1), (341560800,9018350467778,1), (342951215,38577830731129,1),
  (347514300,36193458427778,0), (348054215,33300521819254,0), (350605715,9643619800504,1), (355708715,4366310888629,1),
  (362993400,31183047897653,1), (365914715,35848188190504,0), (370477800,26912673789653,0), (370647900,65122934528,1),
  (373569215,6913977259879,1), (373709700,21247149049778,0), (378672215,1636668348004,1), (381223715,20016261454879,1),
  (385956900,21902263259528,1), (388878215,33118545649879,1), (389018700,1047794249153,0), (393611400,32820833422028,0),
  (404187215,17286618914254,1), (404327700,22884934574153,1), (408750300,39469029476528,0), (409290215,12009310002379,1),
  (411841715,30388903109254,0), (416944715,25111594197379,1), (419636700,2685579773528,0), (424599215,38213878392379,1),
  (427150715,14556976373629,1), (427291200,13604149936028,0), (432253715,9279667461754,0), (439538400,14259264145778,1),
  (442600200,35441290261028,0), (447562715,35484235851754,0), (455217215,6550024921129,0), (457909200,15241935460403,1),
  (460971000,36423961575653,1), (462501900,4978479507653,0), (462871715,19652309116129,0), (465563700,26160505622903,0),
  (470526215,32754593311129,0), (473218200,37079075785403,1), (476280000,16224606775028,0), (478180715,3820382380504,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_2 : {xs : List Point // Path 42036495125625 (317436215,22927880164879,0) xs} :=
  ⟨arc12_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_2_ok : Path 42036495125625 (317436215,22927880164879,0) arc12_2 := checkedArc12_2.property

private def arc12_3 : List Point := [
  (488527200,16879720984778,0), (491589000,38061747100028,1), (493489715,30024950770504,1), (501144215,1090739839879,0),
  (508798715,14193024034879,1), (514552500,28780962461903,1), (516453215,27295308229879,0), (519145200,18517506509153,0),
  (520506000,13919575296278,0), (522207000,39699532624403,1), (524107715,40397592424879,1), (525268800,18845063614028,1),
  (526799700,29436076671653,1), (529861500,8581607661278,1), (531762215,11463381494254,0), (537516000,19500177823778,1),
  (539416715,24565665689254,0), (546531300,25820816773403,1), (547071215,37667949884254,0), (548232300,9564278975903,1),
  (551124000,15557360820653,0), (560479500,10219393185653,1), (562380215,21836023148629,0), (569494800,16540032135278,0),
  (571195800,283494337778,1), (572586215,11281405324879,1), (574087500,6276576182528,1), (577149300,27458602297778,1),
  (577689215,6004096413004,0), (578850300,11202064500278,0), (581742000,17195146345028,1), (584973900,11529621605153,1),
  (587895215,37485973714879,0), (589396500,28113716507528,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_3 : {xs : List Point // Path 42036495125625 (478180715,3820382380504,1) xs} :=
  ⟨arc12_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_3_ok : Path 42036495125625 (478180715,3820382380504,1) arc12_3 := checkedArc12_3.property

private def cycle12 : Orbit := (42036495125625, 28113716507528, (arc12_0 ++ (arc12_1 ++ (arc12_2 ++ arc12_3))))

set_option maxRecDepth 4096 in
private lemma cycle12_ok : OrbitValid cycle12 :=
  ⟨by decide, by decide, (joinPath arc12_0_ok (joinPath arc12_1_ok (joinPath arc12_2_ok arc12_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc13_0 : List Point := [
  (5586215,46985501086658,0), (6153215,7826406929783,1), (9298800,1591618702606,0), (10689215,24378461583533,1),
  (23587200,42903008784106,0), (24607800,45853822361356,1), (35721000,4690501778356,1), (41307215,53648628519158,0),
  (45927000,34198637550856,0), (46410215,31041589016033,1), (67389215,11395939482908,0), (71925215,27947994136658,1),
  (77028215,5340954633533,1), (80740800,43236165155731,0), (91967400,20724313187356,0), (92988000,23675126764606,0),
  (100018800,25679353190731,1), (102060000,31580980345231,0), (102543215,2247359754158,1), (103110215,18059066915408,1),
  (103194000,53183262537106,1), (107276400,10015715527981,0), (115327800,14970755531356,1), (122955215,21760804377908,0),
  (133728215,47329233851033,0), (138264215,8910487186658,0), (153573215,51030971313533,0), (158306400,47614791754231,1),
  (158676215,28423931810408,0), (159327000,50565605331481,0), (161368200,1496431167856,0), (171460800,12353098325731,0),
  (184758215,41142044092283,0), (184842000,14394342126481,0), (189294215,2723297427908,1), (194397215,35087059242908,1),
  (215376215,15441409709783,1), (230769000,37239350466481,0), (239841000,45145204047106,0), (242902800,53997644778856,1),
  (243016200,17678312075356,0), (245057400,23579939229856,1), (253108800,28534979233231,1), (255633215,38656591796033,0),
  (260736215,16049552292908,0), (265356000,8973940842106,1), (268417800,17826381573856,1), (281715215,51374704077908,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_0 : {xs : List Point // Path 54970801318125 (0,11353629210856,0) xs} :=
  ⟨arc13_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_0_ok : Path 54970801318125 (0,11353629210856,0) arc13_0 := checkedArc13_0.property

private def arc13_1 : List Point := [
  (286251215,12955957413533,0), (286818215,28767664574783,0), (288943200,40523320415356,0), (291354215,45319719228533,0),
  (300169800,18011468446981,1), (306663215,32469402037283,0), (309241800,25917322027606,0), (311396400,50470417796731,1),
  (312417000,53421231373981,0), (314458200,4352057210356,1), (317436215,3067030192283,1), (321972215,19619084846033,0),
  (342384215,39132529469783,0), (348054215,32337197127908,0), (355282200,12442997664106,0), (368550000,50803574168356,0),
  (371611800,4685213581981,0), (381817800,34193349354481,0), (382838400,37144162931731,1), (390889800,42099202935106,1),
  (403620215,42702062022908,0), (406198800,31390605275731,1), (408723215,20095022519783,1), (424683000,48185916962731,1),
  (426724200,54087544117231,0), (428765400,5018369953606,1), (429702215,449372986658,1), (439341215,49365189455408,0),
  (453259800,20867094489481,0), (454650215,36514872264158,1), (469959215,23664555072908,0), (470526215,39476262234158,1),
  (474579000,9211909678981,1), (501144215,13775627851658,1), (509392800,18249437283856,1), (518578200,44806759479106,0),
  (519598800,47757573056356,0), (520619400,50708386633606,0), (530825400,25245721087981,0), (533773800,15446693205106,1),
  (536298215,4627048122908,0), (556710215,24140492746658,1), (564505200,12680966500981,0), (566546400,18582593655481,1),
  (577122215,43653937370408,1), (577689215,4494843213533,1), (586845000,3976595267731,0), (587328215,53410659682283,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_1 : {xs : List Point // Path 54970801318125 (281715215,51374704077908,1) xs} :=
  ⟨arc13_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_1_ok : Path 54970801318125 (281715215,51374704077908,1) arc13_1 := checkedArc13_1.property

private def arc13_2 : List Point := [
  (613410215,11157970646033,1), (617946215,27710025299783,0), (618513215,43521732461033,1), (633906000,48423885799606,0),
  (649131215,17821098078533,1), (659421000,12252622594606,0), (681760800,3548251361356,0), (684285215,8672518349783,0),
  (689388215,41036280164783,0), (704327400,32146817357356,0), (705348000,35097630934606,1), (715470215,53754392446658,0),
  (718615800,18487406120731,1), (720006215,15335645782283,0), (725760000,39143101161481,1), (727801200,45044728315981,1),
  (730779215,40904075255408,1), (737893800,930594155731,1), (740418215,34849090406033,1), (750624215,44605812717908,1),
  (771687000,7017308183356,1), (783934200,42427071110356,1), (784954800,45377884687606,0), (786345215,51268940150408,1),
  (796068000,4214564104606,0), (797118215,21866568305408,0), (800263800,34669287028231,0), (806274000,33722699877106,0),
  (819541800,17112475063231,0), (821583000,23014102217731,0), (822066215,2961266264783,1), (827736215,51136735241033,0),
  (832839215,28529695737908,1), (837375215,45081750391658,1), (840067200,39809413904731,1), (853335000,23199189090856,0),
  (857417400,35002443399856,0), (863457215,2829061355408,1), (865468800,39957483403231,1), (866602800,6588964276981,0),
  (868644000,12490591431481,1), (875674800,14494817857606,0), (877716000,20396445012106,1), (883302215,6530798817908,1),
  (883869215,22342505979158,1), (888405215,38894560632908,1), (899178215,9492188787908,1), (903714215,26044243441658,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_2 : {xs : List Point // Path 54970801318125 (587328215,53410659682283,1) xs} :=
  ⟨arc13_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_2_ok : Path 54970801318125 (587328215,53410659682283,1) arc13_2 := checkedArc13_2.property

private def arc13_3 : List Point := [
  (908447400,17630718307981,0), (911509200,26483159039731,0), (914487215,51612672914783,1), (919023215,13193926250408,0),
  (924777000,9872934225856,1), (934332215,343609059158,1), (934983000,39381069998356,0), (937024200,45282697152856,0),
  (938044800,48233510730106,1), (939435215,32707370874158,0), (950208215,3304999029158,0), (954744215,19857053682908,1),
  (957322800,30676698765106,1), (962425800,45430766651356,1), (964950215,29613775994783,1), (980826215,32575165964783,0),
  (995198400,48566667101731,0), (1000671215,36276903427283,1), (1015497000,33960668713981,0), (1015610400,52612137328606,1),
  (1016547215,39238293397283,1), (1031856215,26387976206033,1), (1047165215,13537659014783,0), (1047249000,34145755587106,0),
  (1049290200,40047382741606,0), (1050310800,42998196318856,0), (1059496200,14584717195981,1), (1061537400,20486344350481,1),
  (1064599200,29338785082231,0), (1067010215,17239396477283,1), (1071630000,31343011508356,0), (1075825800,6826933113856,1),
  (1087422215,36752841101033,1), (1092525215,14145801597908,1), (1098195215,7350469256033,1), (1102731215,23902523909783,0),
  (1128813215,36620636191658,1), (1131958800,4209275908231,1), (1133349215,53172690845408,0), (1134000000,10110903062731,1),
  (1138452215,30565651342283,1), (1141030800,12115129488856,1), (1143072000,18016756643356,0), (1146247200,45520665989731,1),
  (1147267800,48471479566981,1), (1148658215,40322373654158,0), (1153761215,17715334151033,1), (1154412000,14156373289606,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_3 : {xs : List Point // Path 54970801318125 (903714215,26044243441658,1) xs} :=
  ⟨arc13_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_3_ok : Path 54970801318125 (903714215,26044243441658,1) arc13_3 := checkedArc13_3.property

private def arc13_4 : List Point := [
  (1156339800,1406531829481,1), (1166545800,30914667601981,0), (1169070215,4865016959783,1), (1178793000,11353629210856,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_4 : {xs : List Point // Path 54970801318125 (1154412000,14156373289606,1) xs} :=
  ⟨arc13_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_4_ok : Path 54970801318125 (1154412000,14156373289606,1) arc13_4 := checkedArc13_4.property

private def cycle13 : Orbit := (54970801318125, 11353629210856, (arc13_0 ++ (arc13_1 ++ (arc13_2 ++ (arc13_3 ++ arc13_4)))))

set_option maxRecDepth 4096 in
private lemma cycle13_ok : OrbitValid cycle13 :=
  ⟨by decide, by decide, (joinPath arc13_0_ok (joinPath arc13_1_ok (joinPath arc13_2_ok (joinPath arc13_3_ok arc13_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc14_0 : List Point := [
  (453600,69326965208191,1), (546215,23964526212563,1), (3011400,6821071633066,0), (3465000,28201249577191,0),
  (4258800,6064859551441,0), (4742015,47957073165938,1), (5556600,51796594225066,0), (5733000,55699870727191,0),
  (6153215,46727273720063,0), (6186600,77080048671316,0), (6804000,51040382143441,0), (7463615,39913726479563,0),
  (8001000,3796223306566,1), (8030615,21695889967688,0), (8081015,64188898150313,0), (9278015,61018918212188,0),
  (9525600,20516912666941,0), (10412015,24583245188438,1), (10525415,20939677886063,1), (10689215,59789118766313,1),
  (11546015,67549840735313,1), (12050015,16066311137813,0), (13494600,68639499679441,0), (14721215,44932224839438,0),
  (14805000,6889818185941,1), (14834615,41288657537063,1), (15762600,16735852258816,0), (16052400,6133606104316,1),
  (16359215,36415290788813,0), (16392600,42019306705066,0), (17329415,40532445455438,0), (17493215,79381886335688,0),
  (18030600,44234473408816,0), (18320400,33632227254316,1), (18854015,35659078707188,1), (19567800,32876015172691,0),
  (20134800,39750670460191,0), (21525215,64524992408813,1), (21638615,60881425106438,1), (22659215,28089319385063,1),
  (24381000,25947890344066,0), (26968415,48438299036063,0), (27279000,78729965940316,1), (27359015,598336740938,1),
  (28329215,4715491407563,0), (29576615,44038519652063,0), (29967215,75600825927563,1), (30618000,22166829935941,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_0 : {xs : List Point // Path 79402268570625 (0,47946787264066,0) xs} :=
  ⟨arc14_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_0_ok : Path 79402268570625 (0,47946787264066,0) arc14_0 := checkedArc14_0.property

private def arc14_1 : List Point := [
  (32525015,28708038360938,1), (32638415,25064471058563,1), (33175800,39063204931441,1), (34163015,20191104310313,0),
  (35133215,24308258976938,1), (37711800,14658178660816,0), (38165400,36038356604941,1), (38195015,5334210383438,0),
  (39442415,44657238627938,1), (40576415,8221565604188,1), (40967015,39783871879688,1), (41958000,855398544691,1),
  (42588000,26138852990941,0), (43071215,7465353522563,1), (43184615,3821786220188,1), (43381800,4002462965191,1),
  (43751615,65006218278938,1), (44679600,49734197638816,0), (44999015,24926977952813,1), (46246415,64250006197313,0),
  (46637015,16410043902188,0), (47577600,23114004664441,1), (47607215,20527198568813,1), (47771015,59376639449063,0),
  (48484800,65874360552691,1), (49278600,43737970526941,1), (49505400,14726925213691,1), (50555615,5196717277688,1),
  (52080215,323350529438,0), (52937015,8084072498438,1), (53184600,73451758380691,0), (53214215,43289946076313,1),
  (53441015,36002811471563,0), (53928000,4827421599691,1), (54184415,47407100742938,0), (54432000,72695546299066,0),
  (54885600,14673455672566,0), (56276015,24315897482813,0), (56649600,53706220693816,1), (56989800,10189652723941,1),
  (57443400,31569830668066,1), (57750215,56351791122563,1), (57897000,52950008612191,0), (58607015,64112513091563,0),
  (59535000,55165175315941,0), (60618600,22426539135691,0), (62886600,49925160285691,0), (63080015,43908665052188,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_1 : {xs : List Point // Path 79402268570625 (30618000,22166829935941,1) xs} :=
  ⟨arc14_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_1_ok : Path 79402268570625 (30618000,22166829935941,1) arc14_1 := checkedArc14_1.property

private def arc14_2 : List Point := [
  (63504000,23885493757816,1), (63680400,27788770259941,1), (64050215,48025819718813,0), (64163615,44382252416438,1),
  (64554215,75944558691938,0), (65297615,7946579392688,1), (65524415,659444787938,0), (65772000,51384114907816,1),
  (66431615,50913174939563,0), (66855600,18645478727566,1), (67473000,72008080770316,0), (67536000,11014611358441,0),
  (68329800,68280489903316,0), (68359415,68374799369813,1), (68493600,20860645431316,0), (68783400,10258399276816,0),
  (69123600,46144099877566,1), (71358215,16135057690688,1), (73092600,14864418319441,0), (73916015,48644538694688,0),
  (74420015,76563277667813,0), (76431600,37703550885691,1), (76688015,3691931620313,1), (77658215,7809086286938,1),
  (78699600,65202172035691,1), (78792215,50775681833813,0), (79472615,28914278019563,0), (79586015,25270710717188,0),
  (80010000,3452490542191,0), (80720015,68237306264063,1), (81711000,24076456404691,1), (82194215,20870931333188,1),
  (83328215,63837526880063,0), (83492015,23284699189688,1), (84432600,72955255498816,0), (85533215,37102756317563,0),
  (86070600,75170422202566,1), (86276615,48507045588938,1), (86360400,64568176048066,1), (86503415,41219910984188,1),
  (86700600,21051608078191,1), (87524015,8427805262813,0), (87607800,63811963966441,1), (87801215,43633678840688,0),
  (88771415,47750833507313,0), (88998215,40463698902563,0), (89082000,34044706571566,1), (89162015,79313139782813,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_2 : {xs : List Point // Path 79402268570625 (63080015,43908665052188,1) xs} :=
  ⟨arc14_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_2_ok : Path 79402268570625 (63080015,43908665052188,1) arc14_2 := checkedArc14_2.property

private def arc14_3 : List Point := [
  (89586000,22510562700316,1), (90296015,42877466759063,0), (90669600,69174195090691,0), (92143800,39406937695816,1),
  (92307600,71389361794441,1), (93080615,68099813158313,1), (93307415,60812678553563,0), (95319000,30263646163441,1),
  (95772600,51643824107566,1), (95966015,19503638781563,0), (96112800,8127256137691,1), (96566400,29507434081816,1),
  (97246800,21876566712691,0), (98637215,48369552483188,0), (98834400,57006055231816,1), (99884615,8290312157063,1),
  (99998015,4646744854688,1), (100111415,1003177552313,0), (100245600,8829998678191,0), (100926000,1199131309066,1),
  (101245415,43969773099188,1), (101379600,22579309253191,1), (101556000,26482585755316,1), (102606215,246965470688,0),
  (103337015,20878569839063,0), (103824000,53981206905316,1), (103937400,39475684248691,0), (104277600,75361384849441,1),
  (104895000,49321718321566,0), (105668015,60675185447813,1), (107616600,18798248845066,1), (107906400,8196002690566,1),
  (108246600,44081703291316,0), (109977215,1621896528188,0), (111111215,44588492075063,0), (111132000,45540657913441,1),
  (111421800,34938411758941,0), (112472015,865684446563,1), (112749215,36071558024438,0), (112896000,5171154364066,1),
  (113379215,51119414598188,0), (113719415,40188712691063,1), (113883215,79038153571313,1), (114626615,11040174272063,0),
  (114853415,3753039667313,1), (115164000,32669775514066,1), (115307015,68581039028438,1), (116235000,28010286930316,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_3 : {xs : List Point // Path 79402268570625 (89162015,79313139782813,0) xs} :=
  ⟨arc14_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_3_ok : Path 79402268570625 (89162015,79313139782813,0) arc14_3 := checkedArc14_3.property

private def arc14_4 : List Point := [
  (116411400,31913563432441,1), (116865000,53293741376566,0), (117822600,63139775449441,0), (119049215,27745586620688,1),
  (119586600,22770271900066,0), (120380400,633881874316,0), (121060800,72405283075816,1), (121514400,14383192449316,0),
  (122925600,45609404466316,1), (123102000,49512680968441,0), (123358415,48094566271688,0), (123555600,70892858912566,0),
  (124883015,43221199523438,0), (125193600,73108025616316,0), (125483400,62505779461816,1), (126730800,61749567380191,1),
  (127751400,10602132041191,0), (127781015,64799978620313,1), (129192215,63570179174438,0), (129419015,56283044569688,0),
  (130473000,59480931135316,0), (130977000,47946787264066,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_4 : {xs : List Point // Path 79402268570625 (116235000,28010286930316,0) xs} :=
  ⟨arc14_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_4_ok : Path 79402268570625 (116235000,28010286930316,0) arc14_4 := checkedArc14_4.property

private def cycle14 : Orbit := (79402268570625, 47946787264066, (arc14_0 ++ (arc14_1 ++ (arc14_2 ++ (arc14_3 ++ arc14_4)))))

set_option maxRecDepth 4096 in
private lemma cycle14_ok : OrbitValid cycle14 :=
  ⟨by decide, by decide, (joinPath arc14_0_ok (joinPath arc14_1_ok (joinPath arc14_2_ok (joinPath arc14_3_ok arc14_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc15_0 : List Point := [
  (1050215,39223031907827,0), (1701000,52646652506164,0), (2751215,59846997770327,1), (3402000,43365867868039,1),
  (4452215,1068695062202,0), (5103000,34085083229914,1), (6153215,21692660924702,0), (9185400,11811200098414,0),
  (9555215,62940592649702,1), (10206000,6242729315539,1), (11256215,4162289941577,0), (11566800,78220370175664,1),
  (11907000,76364213248039,1), (12587400,72651899392789,0), (12957215,24786255804077,1), (13608000,67083428609914,1),
  (14658215,45410221666577,1), (14968800,59658800899414,1), (15989400,54090330116539,1), (16669800,50378016261289,1),
  (18060215,7255884820952,0), (18370800,41097231623164,1), (19761215,27879850683452,0), (20071800,31816446985039,0),
  (21462215,48503816545952,0), (21772800,22535662346914,0), (23163215,69127782408452,0), (23473800,13254877708789,1),
  (24864215,10349479700327,1), (25174800,3974093070664,1), (25855200,261779215414,1), (27556200,70383263147914,1),
  (28266215,51597411425327,0), (29257200,61102478509789,0), (29967215,72221377287827,0), (30958200,51821693871664,1),
  (31668215,13443074579702,1), (32659200,42540909233539,1), (33369215,34067040442202,0), (34360200,33260124595414,1),
  (35070215,54691006304702,1), (36771215,75314972167202,1), (37762200,14698555319164,1), (40173215,37160635321577,0),
  (40824000,77395411541164,0), (41874215,57784601184077,0), (44566200,56977685337289,0), (44906400,55121528409664,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_0 : {xs : List Point // Path 79402268570625 (0,61927437144289,0) xs} :=
  ⟨arc15_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_0_ok : Path 79402268570625 (0,61927437144289,0) arc15_0 := checkedArc15_0.property

private def arc15_1 : List Point := [
  (45276215,19630264338452,1), (45927000,49553057626789,1), (47628000,40272272988664,0), (48308400,36559959133414,1),
  (48678215,60878196063452,0), (48988800,32847645278164,1), (49329000,30991488350539,0), (50379215,2099893355327,1),
  (51030000,21710703712414,0), (51710400,17998389857164,0), (52080215,22723859217827,0), (52731000,12429919074289,0),
  (54091800,5005291363789,0), (54432000,3149134436164,1), (55112400,78839089151539,1), (55482215,63971790942827,0),
  (57183215,5193488234702,1), (57834000,63989833730539,1), (58884215,25817454097202,0), (59194800,56565206020039,0),
  (59535000,54709049092414,0), (60215400,50996735237164,0), (60585215,46441419959702,1), (62596800,38003636743789,1),
  (63617400,32435165960914,1), (64297800,28722852105664,0), (65998800,19442067467539,0), (66679200,15729753612289,0),
  (67389215,49535014839077,1), (67699800,10161282829414,0), (69090215,70158980701577,1), (69400800,880498191289,1),
  (70421400,74714295979039,1), (70791215,11380677993452,1), (71101800,71001982123789,1), (72492215,32004643855952,0),
  (72802800,61721197485664,1), (73483200,58008883630414,1), (74193215,52628609718452,0), (74503800,52440412847539,1),
  (76204800,43159628209414,0), (77595215,14474272872827,0), (80287200,20885745077914,1), (80997215,55722204597827,1),
  (81988200,11604960439789,1), (82698215,76346170460327,1), (83349000,4180332729289,1), (83689200,2324175801664,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_1 : {xs : List Point // Path 79402268570625 (44906400,55121528409664,1) xs} :=
  ⟨arc15_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_1_ok : Path 79402268570625 (44906400,55121528409664,1) arc15_1 := checkedArc15_1.property

private def arc15_2 : List Point := [
  (85050000,74301816661789,0), (86100215,38191833614702,1), (86751000,65021032023664,0), (87801215,58815799477202,1),
  (88452000,55740247385539,1), (88792200,53884090457914,0), (89502215,37496769077,1), (90153000,46459462747414,1),
  (91203215,20661462631577,0), (92534400,33466364254039,0), (92904215,41285428494077,1), (93555000,27897893471164,1),
  (94915800,20473265760664,1), (95256000,18617108833039,1), (95936400,14904794977789,1), (96306215,3131091648452,1),
  (96616800,11192481122539,1), (96957000,9336324194914,0), (98007215,23755057510952,1), (98317800,1911696484414,1),
  (98658000,55539556789,0), (99708215,44379023373452,0), (100018800,72033180416914,1), (101409215,65002989235952,1),
  (101719800,62752395778789,0), (102060000,60896238851164,0), (102740400,57183924995914,1), (104811215,26848652390327,0),
  (105121800,44190826502539,1), (106142400,38622355719664,1), (106512215,47472618252827,1), (108523800,25629257226289,0),
  (108864000,23773100298664,1), (109204200,21916943371039,0), (109914215,9318281407202,1), (110224800,16348472588164,0),
  (111925800,7067687950039,1), (113316215,50566213132202,1), (115327800,67908387244414,0), (116718215,12411876286577,0),
  (118049400,53059131823414,1), (118419215,33035842149077,1), (119410200,45634504112914,0), (120120215,53659808011577,1),
  (121821215,74283773874077,1), (123522215,15505471165952,0), (126924215,56753402890952,0), (128625215,77377368753452,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_2 : {xs : List Point // Path 79402268570625 (83689200,2324175801664,0) xs} :=
  ⟨arc15_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_2_ok : Path 79402268570625 (83689200,2324175801664,0) arc15_2 := checkedArc15_2.property

private def arc15_3 : List Point := [
  (129616200,69352064854789,0), (130326215,18599066045327,1), (130977000,61927437144289,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_3 : {xs : List Point // Path 79402268570625 (128625215,77377368753452,1) xs} :=
  ⟨arc15_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_3_ok : Path 79402268570625 (128625215,77377368753452,1) arc15_3 := checkedArc15_3.property

private def cycle15 : Orbit := (79402268570625, 61927437144289, (arc15_0 ++ (arc15_1 ++ (arc15_2 ++ arc15_3))))

set_option maxRecDepth 4096 in
private lemma cycle15_ok : OrbitValid cycle15 :=
  ⟨by decide, by decide, (joinPath arc15_0_ok (joinPath arc15_1_ok (joinPath arc15_2_ok arc15_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc16_0 : List Point := [
  (1701000,70795242893267,1), (9355500,122112522657017,1), (17010000,47320317043892,1), (17379815,88199017357306,1),
  (31157915,118334271005806,1), (32319000,23845391194517,1), (47628000,370465345142,1), (49528715,74441618952556,0),
  (62937000,103005024872642,0), (70591500,28212819259517,0), (77084915,8602640872681,0), (100048415,16791568494556,1),
  (136790015,55115749764931,0), (155160815,11223097711681,1), (168938915,41358351360181,1), (205680515,79682532630556,0),
  (220479215,51330645441931,1), (237829415,65925134225806,0), (243442715,59519573063806,1), (267907500,47926904275142,0),
  (274571015,104249315496181,0), (275562000,99244184038892,0), (284917500,77892313498892,1), (300226500,54417387649517,0),
  (306180000,52294332340142,1), (307881000,105734667413267,0), (315535500,30942461800142,0), (330844500,7467535950767,1),
  (335296715,92275283551306,0), (338499000,58784815714517,0), (361462500,86627169628892,1), (369117000,11834964015767,1),
  (376771500,63152243779517,1), (381223715,108653138795056,1), (389388515,19084468228681,1), (404187215,116842066416931,0),
  (407389500,16202392080767,0), (408779915,42814160715181,0), (450114215,7110436283806,0), (454706915,59192015958931,0),
  (485835215,103921758391306,1), (491589000,76254527974517,1), (496041215,23488291527556,1), (506898000,52779602125142,1),
  (519004715,31677219149431,1), (522576815,16136454284806,1), (523597415,83758798824556,1), (527169515,68218033959931,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_0 : {xs : List Point // Path 126109485376875 (0,17354907820142,0) xs} :=
  ⟨arc16_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_0_ok : Path 126109485376875 (0,17354907820142,0) arc16_0 := checkedArc16_0.property

private def arc16_1 : List Point := [
  (541968215,39866146771306,0), (554725715,2379055880056,1), (566433000,31549049031392,1), (577689215,10567983501931,1),
  (581742000,8074123182017,1), (591467315,40703237150431,0), (597051000,110708682709517,0), (600652715,18756911123806,1),
  (604705500,35916477096392,0), (623616215,26945838745681,1), (627669000,63758831010767,0), (638414915,124703436933931,1),
  (650632500,91601184925142,0), (652333500,18932034621392,1), (658287000,16808979312017,1), (660357815,65270020016056,0),
  (661378415,6782879178931,1), (665941500,68126259075767,1), (673596000,119443538839517,0), (682951500,98091668299517,1),
  (683321315,73458947637931,1), (692506715,51512621611306,0), (696559500,21176407377017,0), (705915000,125934022213892,1),
  (707305415,23160734422681,0), (728878500,27666890751392,0), (729248315,89836802881681,0), (730268915,31349662044556,1),
  (738433715,67890476855056,1), (751842000,55509244665767,0), (752211815,98025730503556,0), (753232415,39538589666431,1),
  (782460000,8559392967017,0), (784360715,84268332098806,1), (788953415,10240426397056,0), (799159415,55916444910181,1),
  (811916915,18429354018931,1), (821102315,122592513369181,0), (834880415,26618281640806,0), (857304000,89963399400767,1),
  (868049915,80483227775806,1), (880807415,42996136884556,1), (887922000,43013547702017,0), (891013415,88672155397681,1),
  (910885500,70855901616392,0), (918540000,122173181380142,0), (926194500,47380975767017,1), (933849000,98698255530767,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_1 : {xs : List Point // Path 126109485376875 (527169515,68218033959931,1) xs} :=
  ⟨arc16_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_1_ok : Path 126109485376875 (527169515,68218033959931,1) arc16_1 := checkedArc16_1.property

private def arc16_2 : List Point := [
  (940512515,89509245776806,1), (949158000,75223329681392,0), (956812500,431124068267,0), (959903915,113238938263306,0),
  (963476015,97698173398681,1), (964467000,51748403832017,0), (972121500,103065683595767,0), (972661415,75751847372056,0),
  (987430500,79590757746392,1), (995085000,4798552133267,1), (995624915,83940774993931,0), (1004440500,109556166970142,1),
  (1010394000,107433111660767,0), (1018588415,92129702615806,0), (1027404000,11289035507642,1), (1055330015,4344398509306,0),
  (1058022000,90448669185767,1), (1065676500,15656463572642,1), (1073331000,66973743336392,1), (1096294500,94816097250767,0),
  (1101257015,20722253753056,1), (1103949000,20023891637642,1), (1111603500,71341171401392,1), (1119627815,102939087076681,0),
  (1124220515,28911181374931,0), (1126912500,47866245552017,1), (1147184015,37100108996806,0), (1149876000,75708599466392,1),
  (1157530500,916393853267,1), (1180494000,28758747767642,0), (1184946215,16937149430056,0), (1193111015,53477964240556,0),
  (1207909715,25126077051931,0), (1211112000,107918381445767,1), (1230873215,33315004673806,1), (1232374500,82320400287017,0),
  (1239038015,69855819484306,1), (1262001515,78044747106181,0), (1270647000,86687828352017,0), (1285956000,63212902502642,1),
  (1299763715,57881787539431,0), (1307928515,94422602349931,0), (1308919500,91055256417017,0), (1316574000,16263050803892,0),
  (1325929500,121020665640767,1), (1335484715,28583624270056,1), (1339537500,44105404718267,1), (1348893000,22753534178267,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_2 : {xs : List Point // Path 126109485376875 (933849000,98698255530767,1) xs} :=
  ⟨arc16_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_2_ok : Path 126109485376875 (933849000,98698255530767,1) arc16_2 := checkedArc16_2.property

private def arc16_3 : List Point := [
  (1353855515,110800457593681,1), (1371856500,50595888092642,0), (1373246915,8420664703306,1), (1379511000,101913167856392,0),
  (1391617715,90637498026931,0), (1399782515,1068827460556,1), (1402474500,3646036393892,1), (1425438000,31488390308267,1),
  (1427338715,61339334757556,1), (1450302215,69528262379431,0), (1456056000,110648023986392,1), (1463710500,35855818373267,1),
  (1471365000,87173098137017,0), (1487043815,107852443649806,0), (1488064415,49365302812681,0), (1494328500,115015452051392,0),
  (1501983000,40223246438267,1), (1509637500,91540526202017,0), (1532601000,119382880116392,0), (1542156215,102283972866931,1),
  (1555934315,6309741138556,0), (1556954915,73932085678306,1), (1565119715,110472900488806,0), (1592675915,44633922408931,0),
  (1611046715,741270355681,1), (1615639415,52822850030806,0), (1625845415,98498868543931,0), (1638602915,61011777652681,1),
  (1656973715,17119125599431,1), (1671772415,114876723787681,1), (1679937215,25308053221306,1), (1684529915,77389632896431,0),
  (1693715315,55443306869806,0), (1694735915,123065651409556,0), (1702900715,33496980843181,1), (1708654500,38585460913892,0),
  (1716678815,63632234491681,0), (1731618000,66427814828267,1), (1740662915,13334021276431,1), (1746927000,42952888978892,0),
  (1753420415,101956415762056,1), (1754581500,94270168742642,0), (1762236000,19477963129517,0), (1762605815,80010089735431,1),
  (1768189500,17354907820142,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_3 : {xs : List Point // Path 126109485376875 (1348893000,22753534178267,0) xs} :=
  ⟨arc16_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_3_ok : Path 126109485376875 (1348893000,22753534178267,0) arc16_3 := checkedArc16_3.property

private def cycle16 : Orbit := (126109485376875, 17354907820142, (arc16_0 ++ (arc16_1 ++ (arc16_2 ++ arc16_3))))

set_option maxRecDepth 4096 in
private lemma cycle16_ok : OrbitValid cycle16 :=
  ⟨by decide, by decide, (joinPath arc16_0_ok (joinPath arc16_1_ok (joinPath arc16_2_ok arc16_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc17_0 : List Point := [
  (5103000,49456623888604,1), (22963500,55825789816729,1), (28066500,57645551510479,0), (45927000,64014717438604,1),
  (59054315,90079484434997,1), (64808100,45525938630104,0), (66708815,51318560358122,1), (87771600,53714866251979,0),
  (96957000,82212334376104,0), (103450415,16597507241372,0), (111104915,103946068541372,0), (114817500,88581500304229,1),
  (133698600,70092721495729,0), (135599315,80798699796872,1), (142884000,98590189619854,0), (156662100,78281649117604,0),
  (166897715,9185011275497,0), (172340915,46077646680122,1), (173871815,13103564789372,1), (181526315,100452126089372,1),
  (188300700,64342274543479,1), (188811000,114968044863604,1), (193403700,66162036237229,1), (206671500,121337210791729,1),
  (216367200,74350963859104,0), (225552600,102848431983229,1), (227453315,120105552381872,0), (239330700,82539891480979,0),
  (250416815,3822780151247,1), (251947715,96958183637372,0), (264194915,85384499265122,0), (265725815,52410417374372,0),
  (285257700,98917746724729,1), (296343815,23476206443747,0), (303118200,105286912652854,1), (326961815,120651480889997,0),
  (333085415,114864638703872,0), (344962800,94987061466229,1), (367926300,103175989088104,1), (372008700,3744210141604,0),
  (377111700,5563971835354,0), (400075200,13752899457229,1), (403506815,111370696251872,1), (412692215,39635690284247,0),
  (418815815,33848848098122,0), (423038700,21941827079104,0), (434805215,39757007730497,1), (440899200,28310993007229,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_0 : {xs : List Point // Path 126109485376875 (0,47636862194854,0) xs} :=
  ⟨arc17_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_0_ok : Path 126109485376875 (0,47636862194854,0) arc17_0 := checkedArc17_0.property

private def arc17_1 : List Point := [
  (459780300,9822214198729,1), (473077715,98171358099872,1), (486826200,44688848250979,1), (487706315,63328987536872,0),
  (495360815,24568063459997,0), (505707300,26200069442479,0), (509789700,52877775872854,1), (519855215,1420694715497,0),
  (524078100,83195005690729,0), (527509715,88769256015497,1), (528670800,34388997064354,1), (549622715,88890573461747,1),
  (551634300,42577924686229,1), (555716700,69255631116604,0), (565782215,21074121007997,1), (571905815,15287278821872,1),
  (578029415,9500436635747,1), (597561300,58955779929979,0), (626167715,79609788823622,0), (627698615,46635706932872,0),
  (633822215,40848864746747,1), (634672715,50554260446747,0), (642327215,11793336369872,1), (643488300,75333635173729,0),
  (649981715,99141897669872,1), (654574415,219651997622,0), (664440215,11914653816122,0), (666451800,83522562795604,0),
  (672094715,99263215116122,1), (672945215,108968610816122,1), (673625615,66289133225372,1), (674476115,75994528925372,1),
  (682130615,37233604848497,1), (702712715,70329004185497,1), (712378800,99900418039354,0), (717341315,35486633622497,1),
  (720403115,95647955217872,0), (724995815,122835194922497,0), (739935000,59283337034854,0), (756294215,51221506401122,0),
  (757144715,60926902101122,0), (758305800,116278273283104,1), (758675615,27952820210372,1), (786912215,22287295470497,1),
  (794566715,109635856770497,0), (803071715,80580328393622,1), (803722500,82030358206729,0), (804232800,6546643149979,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_1 : {xs : List Point // Path 126109485376875 (440899200,28310993007229,0) xs} :=
  ⟨arc17_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_1_ok : Path 126109485376875 (440899200,28310993007229,0) arc17_1 := checkedArc17_1.property

private def arc17_2 : List Point := [
  (819061115,86488488025997,0), (826686000,90219285828604,1), (827566115,57432959649122,1), (831789000,92039047522354,1),
  (833689715,51646117462997,1), (834370115,8966639872247,1), (835220615,18672035572247,1), (841344215,12885193386122,1),
  (842875115,106020596872247,1), (854752500,100227975144229,0), (864307715,22711906532372,1), (864988115,106141914318497,1),
  (881147615,38325461864747,0), (891494100,88108362263854,0), (895606115,77207703387872,0), (910234715,42365332824872,0),
  (910915115,125795340610997,0), (918540000,122974996316104,0), (919420115,96739812234122,1), (940002215,3725726194247,1),
  (942383615,106566525380372,0), (946606500,6874200254854,1), (947656715,91074287494247,0), (960384600,112675145129479,1),
  (964467000,13243366182979,0), (969570000,15063127876729,0), (979805615,29165994672872,0), (987430500,21432293804854,0),
  (988310615,110466295997,1), (992023200,98735770555354,0), (994434215,120433109486747,1), (995965115,87459027595997,0),
  (997126200,100555532249104,1), (1010423615,231783742247,1), (1015497000,31440983120479,0), (1020089700,108744459870979,1),
  (1025732615,48819420965372,0), (1026583115,58524816665372,0), (1032706715,52737974479247,1), (1033357500,37810149048604,1),
  (1037950200,115113625799104,1), (1043053200,116933387492854,0), (1048696115,58646134111622,0), (1061424000,47818838364229,0),
  (1064855615,116939167034747,0), (1079284500,54188004292354,1), (1084387500,56007765986104,0), (1088980200,7201757359729,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_2 : {xs : List Point // Path 126109485376875 (804232800,6546643149979,0) xs} :=
  ⟨arc17_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_2_ok : Path 126109485376875 (804232800,6546643149979,0) arc17_2 := checkedArc17_2.property

private def arc17_3 : List Point := [
  (1094623115,78299560404122,1), (1098165600,35699225483854,0), (1102248000,62376931914229,0), (1106840700,13570923287854,0),
  (1107351000,64196693607979,1), (1110782615,10483107950372,0), (1121129100,43888153105729,1), (1125211500,70565859536104,0),
  (1157870700,31768540225354,0), (1163513615,107779699842872,1), (1167056100,60266008349479,0), (1171168115,69018775765997,0),
  (1184946215,24471009502997,0), (1185796715,34176405202997,1), (1187327615,1202323312247,0), (1190019600,68454935971354,0),
  (1193451215,121524966502997,0), (1203797700,48146395469104,0), (1209440615,1323640758497,0), (1213352915,71190358053872,0),
  (1221658200,54515561397229,0), (1222168500,105141331717354,1), (1244621700,62704489019104,1), (1249724700,64524250712854,0),
  (1255367615,20977067050997,0), (1263872615,118031024050997,0), (1272688200,72713178334729,1), (1285985615,118152341497247,0),
  (1290548700,79082344262854,1), (1302145115,50335889043497,0), (1309429800,60593565454354,1), (1313512200,87271271884729,1),
  (1327800600,117588501702604,1), (1328170415,120323923785122,1), (1331912615,11696282412872,0), (1336475700,95460199506604,1),
  (1341578700,97279961200354,0), (1346541215,102963397226747,0), (1370185115,70110632782247,0), (1374097415,13867864700747,1),
  (1378320300,85160348319979,1), (1382402700,111838054750354,1), (1410469200,121846744065979,0), (1442987915,43348004139497,0),
  (1447210800,109727131185604,0), (1451293200,10295352239104,1), (1474256700,18484279860979,0), (1485002615,119244198513497,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_3 : {xs : List Point // Path 126109485376875 (1088980200,7201757359729,1) xs} :=
  ⟨arc17_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_3_ok : Path 126109485376875 (1088980200,7201757359729,1) arc17_3 := checkedArc17_3.property

private def arc17_4 : List Point := [
  (1488914915,63001430431997,1), (1534841915,82654856724497,0), (1543147200,43051062726604,0), (1562028300,24562283918104,1),
  (1649659415,5678937078872,0), (1658475000,8511985779229,1), (1695216600,122501858275729,1), (1699809300,73695849649354,0),
  (1712426315,40945918703747,1), (1718549915,35159076517622,0), (1727365500,33078768644854,1), (1750329000,41267696266729,0),
  (1764107100,20959155764479,0), (1764476915,54812502810122,1), (1768189500,47636862194854,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_4 : {xs : List Point // Path 126109485376875 (1485002615,119244198513497,0) xs} :=
  ⟨arc17_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_4_ok : Path 126109485376875 (1485002615,119244198513497,0) arc17_4 := checkedArc17_4.property

private def cycle17 : Orbit := (126109485376875, 47636862194854, (arc17_0 ++ (arc17_1 ++ (arc17_2 ++ (arc17_3 ++ arc17_4)))))

set_option maxRecDepth 4096 in
private lemma cycle17_ok : OrbitValid cycle17 :=
  ⟨by decide, by decide, (joinPath arc17_0_ok (joinPath arc17_1_ok (joinPath arc17_2_ok (joinPath arc17_3_ok arc17_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc18_0 : List Point := [
  (32178515,17707397371541,1), (35750615,30190962590666,1), (58714115,2348608676291,0), (75014100,16448174844037,0),
  (78246000,75614693380162,1), (81677615,100615740138791,0), (95455715,58688430714791,1), (99508500,53352941993287,0),
  (100048415,2676165781166,1), (122642100,32158784133412,1), (123011915,100943297243666,1), (141382715,3003722886041,0),
  (145975415,73100943329291,1), (146996015,4605113176541,0), (151559100,37193458152787,0), (176223600,97124276600287,0),
  (187309715,73428500434166,0), (193063500,106732618343287,0), (205680515,101598411453416,1), (216027000,62512409185162,0),
  (217557900,17527900115662,0), (220449600,30642316055287,1), (220479215,117284757253541,1), (251607515,45913703624666,0),
  (260253000,122139934017037,0), (266406215,61600049424791,1), (269608500,1368416275162,1), (274571015,18071349710291,1),
  (280324800,64805308919287,1), (286448400,10976758018162,0), (289369715,33757695510416,0), (304649100,78684024770287,0),
  (307740515,61927606529666,0), (311312615,74411171748791,0), (329683415,102581082768041,1), (330704015,34085252615291,1),
  (334276115,46568817834416,1), (342921600,89056666424662,0), (353667515,6242898700916,0), (361462500,76706550396412,0),
  (375070500,27148373603287,0), (376631015,104510030163416,1), (378302400,86314892139412,0), (380203115,116993595382541,1),
  (382725000,54444799009537,0), (382895100,77470850307787,1), (398573915,19054021024916,1), (403166615,89151241468166,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_0 : {xs : List Point // Path 126109485376875 (0,76827867842662,0) xs} :=
  ⟨arc18_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_0_ok : Path 126109485376875 (0,76827867842662,0) arc18_0 := checkedArc18_0.property

private def arc18_1 : List Point := [
  (411812100,82505524327162,0), (416944715,47223932044166,1), (462871715,117648709592291,0), (467464415,61636444658666,0),
  (476280000,107824475359537,1), (503666100,31734173071537,1), (505367100,9775715300287,0), (529861500,46680482449537,1),
  (549593100,69403240132162,0), (550133015,62291558868416,0), (572556600,25183030974037,1), (573096515,34449204954041,0),
  (583302515,106147815687791,1), (584973900,66661465846912,0), (586504800,21676956777412,1), (587895215,50135550754166,1),
  (596060015,6606851039666,0), (597221100,85113849421537,1), (605245415,20691806549291,1), (606266015,78305461773416,0),
  (629229515,50463107859041,0), (641447100,18631888876537,1), (642978000,99756865183912,1), (646579715,21019363654166,1),
  (651172415,91116584097416,0), (652193015,22620753944666,1), (655395300,15125814679912,0), (655765115,35104319163791,1),
  (663049800,42422240086162,1), (666111600,78562707324037,1), (678358800,97015090898662,1), (678728615,7261965249416,0),
  (690606000,115467474473287,1), (692506715,91444141202291,0), (698120015,93045531492791,0), (701692115,105529096711916,0),
  (715470215,63601787287916,0), (721083515,65203177578416,1), (724285800,8574672582412,0), (724655615,77686742797541,0),
  (735002100,72011565226537,1), (738433715,35759433373541,1), (747249300,90463948801162,0), (761027400,63931823306287,0),
  (779228100,5529604681537,1), (780759000,86654580988912,0), (788583600,10867572316537,0), (800830800,29319955891162,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_1 : {xs : List Point // Path 126109485376875 (403166615,89151241468166,1) xs} :=
  ⟨arc18_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_1_ok : Path 126109485376875 (403166615,89151241468166,1) arc18_1 := checkedArc18_1.property

private def arc18_2 : List Point := [
  (802731515,8244636564041,1), (807324215,78341857007291,0), (816139800,83912806703662,0), (817530215,23930982364166,1),
  (823794300,111209232109912,1), (840493715,122198113826666,1), (848118600,125087947960912,1), (863457215,94355759912291,1),
  (871622015,50827060197791,1), (881828015,122525670931541,1), (885030300,77361664606162,0), (897277500,95814048180787,0),
  (903770915,37069661793041,0), (904791515,94683317017166,1), (909384215,38671052083541,1), (926364600,123874773498412,0),
  (941503500,29332087635787,0), (949697915,107494439341166,0), (950859000,34670055270787,1), (972661415,79652085426791,0),
  (991032215,107821996446041,0), (995624915,51809731512416,0), (1004440500,99635547737662,1), (1018588415,23967377598041,0),
  (1019749500,28118913173287,1), (1024172100,122358305420287,0), (1042713000,110008189392037,1), (1055330015,80307199636541,1),
  (1059552900,119616531135037,0), (1059922715,24294934702916,0), (1063975500,87746438005162,1), (1071800100,11959429332787,1),
  (1078293515,52464845722166,1), (1088640000,21567771075787,0), (1093062600,115807163322787,0), (1101257015,24622491807791,1),
  (1108371600,44290528758412,1), (1115035115,108804667760666,0), (1116055715,40308837607916,0), (1124220515,122889623270291,1),
  (1132866000,81195295907662,1), (1140690600,5408287235287,1), (1142221500,86533263542662,1), (1157530500,15016628978287,1),
  (1165185000,42313054384537,1), (1184916600,65035812067162,0), (1184946215,82891261241666,0), (1193111015,39362561527166,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_2 : {xs : List Point // Path 126109485376875 (800830800,29319955891162,1) xs} :=
  ⟨arc18_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_2_ok : Path 126109485376875 (800830800,29319955891162,1) arc18_2 := checkedArc18_2.property

private def arc18_3 : List Point := [
  (1211112000,79982121445162,0), (1226280515,83218818346541,0), (1249244015,55376464432166,0), (1250915400,45370254030037,1),
  (1255338000,13500160900162,0), (1289557715,124199851689791,0), (1304496900,110335746496912,0), (1319805900,38819111932537,1),
  (1324228500,6949018802662,0), (1332053100,57271495507162,1), (1347362100,111864346319662,1), (1358448215,40672789946666,1),
  (1371856500,22659628092037,0), (1376279100,116899020339037,1), (1388696400,32267969835037,1), (1393119000,397876705162,1),
  (1399782515,41000347051541,1), (1414581215,56686692851666,1), (1436524115,97340169090041,0), (1442277900,97233462301912,0),
  (1445169600,110347878241537,1), (1445709515,111425124599666,1), (1465241400,53013253143787,1), (1466772300,8028744074287,1),
  (1469834100,44169211312162,0), (1482081300,62621594886787,1), (1482451115,41655461261291,0), (1494328500,81073978461412,1),
  (1505414615,13813107346916,1), (1506435215,71426762571041,0), (1511168400,90682320204412,1), (1514060100,103796736144037,1),
  (1523415600,109134703779037,0), (1523785415,41983018366166,1), (1538724600,37618069214662,0), (1546748915,14140664451791,0),
  (1553863500,69184868728912,1), (1580058900,84131178106912,1), (1582950600,97245594046537,1), (1587713400,111427603513162,1),
  (1592306100,102583561681537,1), (1592675915,84565441999916,1), (1593696515,16069611847166,1), (1603022400,39910968948787,1),
  (1611046715,112735353019166,0), (1619862300,49519310691787,1), (1634010215,84892999104791,1), (1638602915,28880734171166,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_3 : {xs : List Point // Path 126109485376875 (1193111015,39362561527166,0) xs} :=
  ⟨arc18_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_3_ok : Path 126109485376875 (1193111015,39362561527166,0) arc18_3 := checkedArc18_3.property

private def arc18_4 : List Point := [
  (1656973715,57050645190416,1), (1679937215,29208291276041,1), (1684160100,51812210425912,1), (1688752800,42968168594287,1),
  (1698308015,57378202295291,0), (1725494400,98325319318162,1), (1731477515,101234459114666,1), (1736070215,45222194181041,1),
  (1740803400,26808684753787,0), (1745226000,121048077000787,1), (1754441015,73392105200291,1), (1759033715,17379840266666,1),
  (1765297800,63713451903037,1), (1767198515,99960625929041,0), (1768189500,76827867842662,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_4 : {xs : List Point // Path 126109485376875 (1638602915,28880734171166,0) xs} :=
  ⟨arc18_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_4_ok : Path 126109485376875 (1638602915,28880734171166,0) arc18_4 := checkedArc18_4.property

private def cycle18 : Orbit := (126109485376875, 76827867842662, (arc18_0 ++ (arc18_1 ++ (arc18_2 ++ (arc18_3 ++ arc18_4)))))

set_option maxRecDepth 4096 in
private lemma cycle18_ok : OrbitValid cycle18 :=
  ⟨by decide, by decide, (joinPath arc18_0_ok (joinPath arc18_1_ok (joinPath arc18_2_ok (joinPath arc18_3_ok arc18_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc19_0 : List Point := [
  (1184946215,1475838553752518,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_0 : {xs : List Point // Path 2143861251406875 (0,1,0) xs} :=
  ⟨arc19_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_0_ok : Path 2143861251406875 (0,1,0) arc19_0 := checkedArc19_0.property

private def arc19_1 : List Point := [
  (1188348215,101251229016893,1), (1225089815,1120281382283018,0), (1249584215,1085014400658143,0), (1255707815,1612162968103643,0),
  (1607814815,1909148076523643,0), (1610536415,1667022717297893,0), (1613938415,292435392562268,1), (1629247415,1610306811176018,1),
  (1641154415,15043051711643,0), (1644556415,784316978382893,1), (1650680015,1311465545828393,1), (1653741815,1575039829551143,0),
  (1665989015,485475713035268,1), (1675174415,1276198564203518,1), (1678236215,1539772847926268,0), (1687081415,1824796056146018,1),
  (1699668815,1240931582578643,0), (1720761215,436390674282518,0), (1721101415,942090317231018,0), (1727225015,1469238884676518,1),
  (1736070215,1754262092896268,0), (1739472215,379674768160643,0), (1745595815,906823335606143,0), (1751719415,1433971903051643,0),
  (1754781215,1697546186774393,1), (1757843015,1961120470497143,0), (1778935415,1156579562201018,0), (1782337415,1925853488872268,1),
  (1788461015,309140804910893,1), (1797306215,594164013130643,1), (1797646415,1099863656079143,0), (1806831815,1890586507247393,0),
  (1809553415,1648461148021643,1), (1816017215,537448107008768,1), (1824862415,822471315228518,0), (1831326215,1855319525622518,1),
  (1849697015,1292903976552143,1), (1870789415,488363068256018,1), (1892562215,695221445856893,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_1 : {xs : List Point // Path 2143861251406875 (1184946215,1475838553752518,0) xs} :=
  ⟨arc19_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_1_ok : Path 2143861251406875 (1184946215,1475838553752518,0) arc19_1 := checkedArc19_1.property

private def arc19_2 : List Point := [
  (2250792815,1519355121722393,0), (2253514415,1277229762496643,1), (2256916415,2046503689167893,1), (2272225415,1220513856374768,1),
  (2287534415,394524023581643,1), (2290596215,658098307304393,0), (2293658015,921672591027143,0), (2296719815,1185246874749893,1),
  (2318152415,886405609402268,0), (2330059415,1435003101344768,1), (2336523215,323990060331893,1), (2339585015,587564344054643,1),
  (2351832215,1641861478945643,1), (2375986415,1100894854372268,0), (2379048215,1364469138095018,0), (2379388415,1870168781043518,0),
  (2382450215,2133743064766268,1), (2385512015,253456097082143,0), (2388573815,517030380804893,0), (2394357215,538479305301893,0),
  (2394697415,1044178948250393,1), (2410006415,218189115457268,1), (2421913415,766786607399768,1), (2428377215,1799634817793768,0),
  (2440284215,204371058329393,0), (2449809815,1500793552446143,0), (2452531415,1258668193220393,0), (2458995215,147655152207518,0),
  (2462057015,411229435930268,0), (2467840415,432678360427268,0), (2489613215,639536738028143,0), (2498458415,924559946247893,1),
  (2501520215,1188134229970643,1), (2541663815,832577058501143,1), (2553911015,1886874193392143,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_2 : {xs : List Point // Path 2143861251406875 (1892562215,695221445856893,1) xs} :=
  ⟨arc19_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_2_ok : Path 2143861251406875 (1892562215,695221445856893,1) arc19_2 := checkedArc19_2.property

private def arc19_3 : List Point := [
  (2893770815,1129562166921143,0), (2899554215,1151011091418143,1), (2933574215,268305352503143,0), (2939697815,795453919948643,1),
  (2942419415,553328560722893,1), (2951945015,1849751054839643,1), (2961130415,496612654601018,0), (2985624815,461345672976143,1),
  (2997872015,1515642807867143,0), (3006717215,1800666016086893,0), (3018964415,711101899571018,0), (3022026215,974676183293768,0),
  (3022366415,1480375826242268,1), (3028490015,2007524393687768,0), (3040737215,917960277171893,0), (3043799015,1181534560894643,0),
  (3049582415,1202983485391643,0), (3052644215,1466557769114393,0), (3068293415,1146267579269768,0), (3074417015,1673416146715268,0),
  (3083262215,1958439354935018,1), (3086664215,583852030199393,0), (3095509415,868875238419143,1), (3098571215,1132449522141893,1),
  (3101973215,1901723448813143,1), (3105035015,21436481129018,0), (3110818415,42885405626018,0), (3113880215,306459689348768,1),
  (3135653015,513318066949643,0), (3156745415,1852638410060393,1), (3178518215,2059496787661268,1), (3184641815,442784103699893,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_3 : {xs : List Point // Path 2143861251406875 (2553911015,1886874193392143,0) xs} :=
  ⟨arc19_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_3_ok : Path 2143861251406875 (2553911015,1886874193392143,0) arc19_3 := checkedArc19_3.property

private def arc19_4 : List Point := [
  (3536379000,1,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_4 : {xs : List Point // Path 2143861251406875 (3184641815,442784103699893,1) xs} :=
  ⟨arc19_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_4_ok : Path 2143861251406875 (3184641815,442784103699893,1) arc19_4 := checkedArc19_4.property

private def cycle19 : Orbit := (2143861251406875, 1, (arc19_0 ++ (arc19_1 ++ (arc19_2 ++ (arc19_3 ++ arc19_4)))))

set_option maxRecDepth 4096 in
private lemma cycle19_ok : OrbitValid cycle19 :=
  ⟨by decide, by decide, (joinPath arc19_0_ok (joinPath arc19_1_ok (joinPath arc19_2_ok (joinPath arc19_3_ok arc19_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc20_0 : List Point := [
  (36771215,407634521015668,0), (67389215,1140816507427543,0), (124202615,952932178420168,1), (159243215,1196501215256293,1),
  (281715215,1985367909496918,1), (283046400,695028612402926,0), (307910615,1064301594077668,1), (319788000,1285286515387676,0),
  (344282400,1678791784044176,0), (359961215,1238780345274418,1), (361292400,1475645720298551,0), (365715000,951178268415176,1),
  (381024000,125188435622051,0), (387147600,223564752786176,1), (390209400,1344683537071676,1), (402456600,1541436171399926,0),
  (405888215,1266622699188793,1), (408950015,268010272126543,0), (411642000,617070021442676,0), (437837400,1633419059146676,0),
  (456237815,804852103527418,0), (457569000,282961774470176,0), (463692600,381338091634301,0), (483764400,1299310812174176,0),
  (488187000,774843360290801,0), (494310600,873219677454926,1), (500804015,323694979955293,0), (518805000,1266724946111426,0),
  (524928600,1365101263275551,0), (528360215,2055489393429418,1), (529691400,965202565201676,1), (535815000,1063578882365801,0),
  (549792815,1496786158214293,0), (551124000,237589049572676,1), (560309400,1457084151022301,0), (574287215,2083331747343793,1),
  (575618400,631094318229176,0), (580410815,86106893219293,0), (586164600,205003183509926,0), (606236400,1122975904049801,1),
  (609327815,183039532773043,0), (611028815,819288879631168,0), (612360000,1221352221213926,1), (666141215,2139016455172543,1),
  (668833200,461152839522176,1), (670563815,1649403505596793,0), (672264815,141791601048043,0), (684512015,435064395612793,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_0 : {xs : List Point // Path 2143861251406875 (0,2103026761835801,0) xs} :=
  ⟨arc20_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_0_ok : Path 2143861251406875 (0,2103026761835801,0) arc20_0 := checkedArc20_0.property

private def arc20_1 : List Point := [
  (696759215,728337190177543,0), (699451200,953034425342801,0), (762417815,1705088213425543,0), (764118815,197476308876793,0),
  (793035815,294408948430543,0), (806984015,1223931089853418,1), (825354815,1663840281700543,1), (849849215,106524619423168,1),
  (884889815,350093656259293,1), (886590815,986343003117418,1), (917208815,1719524989529293,0), (962766000,895493560586426,1),
  (990692015,1335300505510918,1), (1030125600,1977633049391801,0), (1050197400,751744518524801,0), (1051558200,1250019533762801,0),
  (1069929000,1545148485255176,0), (1076052600,1643524802419301,0), (1077783215,1753348293543793,1), (1097485200,915911286790301,1),
  (1103978615,832281978124543,0), (1115856000,1211040238282676,1), (1121979600,1309416555446801,0), (1126742400,909517857372926,0),
  (1131165000,385050405489551,0), (1143412200,581803039817801,0), (1157360400,1401399443193551,1), (1184946215,1103693368875043,0),
  (1189339200,247694792845301,1), (1194102000,1991657346178301,0), (1195832615,887966685953293,0), (1198524600,1467189894294926,0),
  (1203287400,1067291196221051,1), (1207710000,542823744337676,0), (1209411000,1165667513385176,1), (1218596400,241301363427926,0),
  (1250575200,1231457964486551,0), (1255338000,831559266412676,0), (1257068615,210469407370168,1), (1264523400,2051054367862301,0),
  (1287686615,943651393782043,1), (1290378600,798973400349926,1), (1292109215,454038444206293,0), (1316574000,1815322438053926,1),
  (1322727215,1187220430618168,1), (1328850815,1333856827900543,1), (1348922615,266154115198918,0), (1383963215,509723152035043,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_1 : {xs : List Point // Path 2143861251406875 (684512015,435064395612793,0) xs} :=
  ⟨arc20_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_1_ok : Path 2143861251406875 (684512015,435064395612793,0) arc20_1 := checkedArc20_1.property

private def arc20_2 : List Point := [
  (1385664215,1145972498893168,1), (1390086815,656359549317418,1), (1410158615,1732518088022668,1), (1445199215,1976087124858793,0),
  (1471394615,1055020809439543,0), (1475817215,565407859863793,0), (1481940815,712044257146168,1), (1506435215,1298589846275668,1),
  (1508136215,1934839193133793,1), (1538754215,524159928138793,1), (1661226215,1313026622379418,1), (1665648815,823413672803668,0),
  (1688412600,761850261797426,0), (1691844215,2046208608791293,1), (1694536200,860226578961551,0), (1694906015,1047596181729043,1),
  (1714608000,1778199299501426,0), (1726884815,145916394220543,1), (1734339600,427742014824926,1), (1740463200,526118331989051,0),
  (1757502815,879098380632418,0), (1764957600,919623600645551,1), (1780266600,93633767852426,0), (1786760015,1103280889557793,1),
  (1810884600,585515353673051,0), (1814316215,691214051625043,1), (1821771000,283992972763301,0), (1832317200,2001763089450926,1),
  (1835748815,132510816409918,1), (1837080000,1601864391377051,1), (1841502600,1077396939493676,0), (1849356815,934783088461168,1),
  (1866366815,865692802821793,1), (1867698000,2093745977197676,1), (1872120600,1569278525314301,1), (1878614015,1158965597386543,1),
  (1893553200,841665009685301,1), (1893923015,453625964889043,0), (1896984815,1598874789233668,0), (1898316000,441766311611426,0),
  (1913625000,1759637730225176,1), (1928934000,933647897432051,0), (1955159015,1919989937712793,0), (1958220815,921377510650543,1),
  (1985407200,173448515740301,0), (2037827615,683789423914543,0), (2068445615,1416971410326418,0), (2080692815,1710244204891168,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_2 : {xs : List Point // Path 2143861251406875 (1383963215,509723152035043,0) xs} :=
  ⟨arc20_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_2_ok : Path 2143861251406875 (1383963215,509723152035043,0) arc20_2 := checkedArc20_2.property

private def arc20_3 : List Point := [
  (2111310815,299564939896168,0), (2141928815,1032746926308043,1), (2190917615,61976853160168,0), (2252153615,1528340825983918,0),
  (2256576215,1038727876408168,1), (2276648015,2114886415113418,0), (2287194215,1771909862820043,1), (2313389615,850843547400793,1),
  (2337514200,470433624160301,0), (2383441200,136325377187801,1), (2409666215,416915305653793,0), (2429368200,1946078381622176,1),
  (2435861615,1639710241641418,0), (2472233400,490851350364176,1), (2487542400,1808722768977926,0), (2502851400,982732936184801,1),
  (2533469400,1474614522005426,1), (2579396400,1140506275032926,0), (2610014400,1632387860853551,0), (2610384215,459194435671918,0),
  (2614806815,2113442737503043,1), (2628385200,1927516812345926,1), (2640632400,2124269446674176,1), (2655941400,1298279613881051,0),
  (2659373015,1632285613930918,1), (2702238215,514879143500668,1), (2732856215,1248061129912543,0), (2751227015,1687970321759668,0),
  (2753919000,728439437100176,0), (2767896815,1491630166748668,1), (2794092215,570563851329418,1), (2815155000,1712202608741426,1),
  (2843081015,1743655029588418,1), (2859750815,1547314874577418,0), (2885946215,626248559158168,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_3 : {xs : List Point // Path 2143861251406875 (2080692815,1710244204891168,0) xs} :=
  ⟨arc20_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_3_ok : Path 2143861251406875 (2080692815,1710244204891168,0) arc20_3 := checkedArc20_3.property

private def arc20_4 : List Point := [
  (2934935015,1799339737417168,1), (2947182215,2092612531981918,1), (2951604815,1602999582406168,1), (3008418215,1415115253398793,1),
  (3012840815,925502303823043,0), (3043458815,1658684290234918,0), (3057407015,444345180250918,1), (3104694815,981187011651793,1),
  (3115211400,101058395562926,0), (3130520400,1418929814176676,0), (3145829400,592939981383551,1), (3176447400,1084821567204176,1),
  (3237683400,2068584738845426,1), (3243807000,23099804602676,1), (3244176815,1700963420253043,0), (3252992400,1242594906052301,1),
  (3254693400,1865438675099801,1), (3268301400,416605073259176,0), (3285311400,213459009513551,0), (3305043000,1006862976243926,1),
  (3320352000,180873143450801,0), (3323783615,1463375333517043,1), (3331238400,2023212013947926,1), (3366648815,345968863086793,1),
  (3381588000,1164636315092051,1), (3396897000,338646482298926,1), (3415637615,1519060041345793,1), (3423092400,1354995520002926,0),
  (3453710400,1846877105823551,0), (3458133000,1322409653940176,0), (3458502815,401653570915543,1), (3469019400,1020887273030426,1),
  (3507491615,1574744749174543,0), (3514946400,686779026057926,1), (3536379000,2103026761835801,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_4 : {xs : List Point // Path 2143861251406875 (2885946215,626248559158168,1) xs} :=
  ⟨arc20_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_4_ok : Path 2143861251406875 (2885946215,626248559158168,1) arc20_4 := checkedArc20_4.property

private def cycle20 : Orbit := (2143861251406875, 2103026761835801, (arc20_0 ++ (arc20_1 ++ (arc20_2 ++ (arc20_3 ++ arc20_4)))))

set_option maxRecDepth 4096 in
private lemma cycle20_ok : OrbitValid cycle20 :=
  ⟨by decide, by decide, (joinPath arc20_0_ok (joinPath arc20_1_ok (joinPath arc20_2_ok (joinPath arc20_3_ok arc20_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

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

private def lifts : List ℕ := [1457199, 1458249, 1469589, 1477149, 1479039, 1587714, 1588554, 1589604, 1594329, 1598004, 1599054, 1600944, 1601889, 1605669, 1608504, 1609449, 1612179, 1616064, 1622574, 1622679, 1624569, 1627299, 1628349, 1630239, 1632129, 1633074, 1634019, 1640529, 1641579, 1643469, 1646199, 1646304, 1649139, 1649979, 1651974, 1654704, 1656699, 1662369, 1668879, 1675599, 1786164, 1787004, 1788054, 1792779, 1797504, 1798449, 1799394, 1800339, 1806954, 1810629, 1812624, 1813569, 1817349, 1824804, 1825749, 1825854, 1826799, 1827744, 1828689, 1830474, 1830579, 1835304, 1838979, 1840974, 1844649, 1847589, 1848429, 1850424, 1851369, 1853154, 1859874, 1862604, 1863549, 1875939, 1879719, 1984614, 1986399, 1996899, 1998789, 1999629, 2002569, 2005404, 2012964, 2016744, 2019474, 2023254, 2024199, 2024304, 2026194, 2029974, 2030919, 2032704, 2033649, 2038479, 2040369, 2043099, 2044149, 2046879, 2047824, 2048874, 2049819, 2051604, 2052549, 2059269, 2065779, 2072499, 2074389]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [1457199, 1458249, 1469589, 1477149, 1479039, 1587714, 1588554, 1589604, 1594329, 1598004, 1599054, 1600944, 1601889, 1605669, 1608504, 1609449]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows22 cycles batch0 [
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,0,34), (15,0,7), (6,0,6), (12,0,3), (18,0,143), (11,0,84), (5,0,7), (4,0,6), (8,0,1), (7,0,3), (17,0,157), (16,0,127), (10,0,7), (9,0,7), (13,0,2), (14,0,9), (20,0,76), (19,0,1), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,60,24), (15,6,17), (6,1,10), (12,154,159), (18,123,51), (11,93,170), (5,152,163), (4,43,56), (8,45,50), (7,11,16), (17,1,161), (16,126,56), (10,61,71), (9,49,60), (13,34,36), (14,170,185), (20,173,17), (19,0,2), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,31,67), (15,70,127), (6,78,123), (12,117,131), (18,29,173), (11,204,95), (5,62,105), (4,114,167), (8,83,101), (7,130,145), (17,151,65), (16,42,181), (10,1,55), (9,36,88), (13,87,93), (14,37,105), (20,45,134), (19,0,3), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,114,42), (6,29,81), (12,146,167), (18,40,189), (11,65,182), (5,6,77), (4,37,110), (8,180,5), (7,197,20), (17,9,182), (16,130,70), (10,36,108), (9,156,33), (13,192,10), (14,13,122), (20,176,30), (19,0,4), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,21,24), (15,126,59), (6,90,162), (12,112,134), (18,101,34), (11,90,205), (5,203,72), (4,10,96), (8,59,79), (7,17,45), (17,155,74), (16,44,188), (10,94,163), (9,96,170), (13,164,178), (14,54,188), (20,50,139), (19,0,5), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,59,34), (15,48,92), (6,74,104), (12,57,11), (18,107,88), (11,126,28), (5,184,13), (4,44,79), (8,8,156), (7,182,134), (17,199,194), (16,68,46), (10,17,60), (9,66,99), (13,22,89), (14,64,123), (20,64,169), (19,0,6), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,52,67), (15,54,100), (6,146,16), (12,42,170), (18,32,14), (11,59,181), (5,15,53), (4,195,26), (8,44,187), (7,193,144), (17,126,102), (16,51,38), (10,20,64), (9,134,180), (13,158,37), (14,163,15), (20,196,94), (19,0,7), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,43,56), (15,61,112), (6,149,20), (12,22,149), (18,155,144), (11,148,51), (5,167,4), (4,18,66), (8,78,39), (7,199,158), (17,129,105), (16,184,168), (10,80,118), (9,193,35), (13,189,69), (14,115,191), (20,158,33), (19,0,8), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,3,67), (15,12,79), (6,155,36), (12,20,151), (18,89,65), (11,192,113), (5,129,197), (4,172,27), (8,169,119), (7,156,103), (17,132,109), (16,186,170), (10,19,81), (9,112,178), (13,123,12), (14,30,116), (20,159,38), (19,0,9), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,39,24), (15,109,39), (6,159,49), (12,38,177), (18,103,86), (11,160,83), (5,144,14), (4,87,155), (8,16,170), (7,84,43), (17,137,113), (16,53,40), (10,112,169), (9,5,76), (13,47,113), (14,195,86), (20,198,98), (19,0,10), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,30,11), (15,119,46), (6,161,51), (12,17,155), (18,10,206), (11,24,168), (5,89,171), (4,115,200), (8,56,13), (7,94,49), (17,138,115), (16,187,172), (10,158,43), (9,54,113), (13,77,148), (14,147,49), (20,160,42), (19,0,11), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,15,29), (15,130,65), (6,59,127), (12,157,124), (18,62,52), (11,47,189), (5,75,161), (4,102,185), (8,126,82), (7,115,74), (17,38,27), (16,113,97), (10,21,104), (9,181,69), (13,58,120), (14,198,110), (20,14,142), (19,0,12), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,8,6), (15,52,146), (6,91,2), (12,53,16), (18,99,84), (11,56,201), (5,69,157), (4,90,174), (8,67,32), (7,18,183), (17,205,197), (16,72,54), (10,57,132), (9,51,120), (13,42,110), (14,5,134), (20,68,172), (19,0,13), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,44,42), (15,76,35), (6,67,150), (12,152,126), (18,201,192), (11,97,35), (5,43,138), (4,52,139), (8,15,177), (7,57,22), (17,39,32), (16,114,101), (10,160,69), (9,109,15), (13,188,78), (14,98,42), (20,16,143), (19,0,14), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,20,34), (15,18,138), (6,9,89), (12,13,161), (18,78,60), (11,124,63), (5,20,127), (4,11,118), (8,28,192), (7,188,163), (17,144,128), (16,2,176), (10,59,154), (9,105,22), (13,153,44), (14,177,126), (20,161,47), (19,0,15), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,12,11), (15,97,71), (6,42,129), (12,80,56), (18,108,98), (11,136,77), (5,12,120), (4,212,112), (8,162,127), (7,98,65), (17,87,73), (16,152,142), (10,85,182), (9,173,87), (13,137,35), (14,202,158), (20,193,97), (19,0,16), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows22_sound cycles_valid certificate0

private def batch1 : List ℕ := [1612179, 1616064, 1622574, 1622679, 1624569, 1627299, 1628349, 1630239, 1632129, 1633074, 1634019, 1640529, 1641579, 1643469, 1646199, 1646304]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows22 cycles batch1 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,58,61), (15,116,94), (6,15,106), (12,31,8), (18,93,83), (11,94,41), (5,39,159), (4,127,55), (8,68,41), (7,127,96), (17,148,133), (16,57,47), (10,137,66), (9,189,102), (13,70,147), (14,121,96), (20,202,103), (19,0,17), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,25,42), (15,58,53), (6,116,54), (12,46,25), (18,91,80), (11,200,159), (5,168,91), (4,128,67), (8,113,92), (7,60,38), (17,6,206), (16,74,64), (10,87,15), (9,34,159), (13,67,144), (14,155,150), (20,74,177), (19,0,18), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,36,61), (15,95,120), (6,55,22), (12,97,79), (18,181,174), (11,194,171), (5,165,104), (4,17,175), (8,175,158), (7,128,112), (17,95,88), (16,20,17), (10,67,13), (9,107,68), (13,126,33), (14,180,211), (20,32,149), (19,0,19), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,22,42), (6,29,154), (12,7,167), (18,66,58), (11,54,19), (5,108,66), (4,65,8), (8,75,65), (7,23,5), (17,153,150), (16,6,185), (10,91,44), (9,97,50), (13,176,76), (14,113,138), (20,162,52), (19,0,20), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,21,24), (15,32,59), (6,90,57), (12,145,134), (18,125,120), (11,71,50), (5,97,56), (4,47,208), (8,152,134), (7,46,31), (17,49,45), (16,116,112), (10,139,106), (9,32,187), (13,152,54), (14,159,203), (20,23,147), (19,0,21), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,66,6), (15,45,87), (6,63,38), (12,94,83), (18,113,111), (11,29,5), (5,124,88), (4,171,130), (8,60,48), (7,71,58), (17,98,93), (16,22,19), (10,4,165), (9,41,14), (13,81,166), (14,84,140), (20,34,151), (19,0,22), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,58,61), (15,50,94), (6,64,43), (12,70,62), (18,20,17), (11,117,96), (5,71,44), (4,209,177), (8,95,84), (7,81,73), (17,100,94), (16,155,153), (10,65,33), (9,95,67), (13,102,8), (14,43,99), (20,199,105), (19,0,23), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,40,11), (15,63,115), (6,134,117), (12,39,32), (18,79,76), (11,135,120), (5,55,34), (4,188,156), (8,174,167), (7,102,90), (17,13,11), (16,78,75), (10,119,98), (9,28,4), (13,86,177), (14,88,160), (20,77,180), (19,0,24), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,26,29), (15,74,134), (6,39,28), (12,2,173), (18,138,136), (11,153,141), (5,45,28), (4,160,142), (8,47,43), (7,121,116), (17,162,159), (16,7,5), (10,166,155), (9,148,128), (13,66,156), (14,137,6), (20,163,55), (19,0,25), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,17,6), (15,4,64), (6,70,58), (12,67,64), (18,157,156), (11,161,154), (5,37,22), (4,149,132), (8,180,179), (7,25,20), (17,106,104), (16,156,154), (10,2,184), (9,25,12), (13,57,142), (14,167,40), (20,200,106), (19,0,26), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,9,48), (15,86,144), (6,103,93), (12,142,139), (18,188,186), (11,174,163), (5,30,18), (4,136,125), (8,118,112), (7,143,138), (17,54,53), (16,119,117), (10,37,25), (9,91,79), (13,41,127), (14,193,58), (20,26,148), (19,0,27), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,23,67), (15,125,56), (6,48,56), (12,15,21), (18,70,74), (11,165,175), (5,25,36), (4,25,38), (8,176,178), (7,198,1), (17,167,169), (16,61,65), (10,10,22), (9,155,168), (13,103,20), (14,1,119), (20,207,108), (19,0,28), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,13,56), (15,132,67), (6,50,61), (12,174,1), (18,195,197), (11,34,42), (5,178,199), (4,62,72), (8,20,25), (7,7,14), (17,168,170), (16,9,11), (10,72,84), (9,21,31), (13,136,52), (14,172,78), (20,167,58), (19,0,29), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,66,6), (15,139,87), (6,122,138), (12,136,144), (18,43,47), (11,52,60), (5,162,188), (4,41,63), (8,87,94), (7,29,37), (17,61,64), (16,122,123), (10,122,138), (9,136,157), (13,112,29), (14,3,141), (20,29,152), (19,0,30), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,43,56), (15,2,112), (6,86,115), (12,84,93), (18,25,31), (11,1,22), (5,192,11), (4,165,201), (8,197,4), (7,54,67), (17,114,119), (16,25,29), (10,175,14), (9,150,186), (13,46,141), (14,145,80), (20,43,155), (19,0,31), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,41,67), (15,78,37), (6,53,79), (12,169,5), (18,128,132), (11,80,101), (5,137,173), (4,1,39), (8,98,106), (7,165,173), (17,171,174), (16,10,12), (10,8,45), (9,133,165), (13,85,185), (14,70,21), (20,168,59), (19,0,32), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows22_sound cycles_valid certificate1

private def batch2 : List ℕ := [1649139, 1649979, 1651974, 1654704, 1656699, 1662369, 1668879, 1675599, 1786164, 1787004, 1788054, 1792779, 1797504, 1798449, 1799394, 1800339]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows22 cycles batch2 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,19,61), (15,19,140), (6,164,31), (12,29,40), (18,205,2), (11,114,137), (5,109,158), (4,183,12), (8,107,124), (7,85,101), (17,26,31), (16,81,86), (10,99,133), (9,130,175), (13,56,154), (14,148,102), (20,85,186), (19,0,33), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,10,24), (15,24,143), (6,60,92), (12,12,26), (18,142,146), (11,48,70), (5,155,206), (4,119,168), (8,145,161), (7,92,110), (17,173,179), (16,66,73), (10,101,136), (9,24,65), (13,194,99), (14,33,205), (20,208,114), (19,0,34), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,63,56), (15,110,90), (6,94,140), (12,60,72), (18,81,90), (11,139,173), (5,90,143), (4,144,202), (8,122,138), (7,9,28), (17,118,127), (16,160,164), (10,173,34), (9,127,183), (13,21,115), (14,8,196), (20,204,107), (19,0,35), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,38,34), (15,128,118), (6,68,119), (12,10,28), (18,59,69), (11,98,133), (5,114,182), (4,71,126), (8,38,53), (7,41,56), (17,176,183), (16,67,76), (10,48,105), (9,141,11), (13,125,50), (14,149,130), (20,211,117), (19,0,36), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,23,67), (15,60,56), (6,101,160), (12,58,74), (18,5,12), (11,184,7), (5,57,122), (4,98,159), (8,6,36), (7,168,181), (17,122,135), (16,161,167), (10,127,185), (9,70,116), (13,151,71), (14,125,120), (20,205,110), (19,0,37), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,43,56), (15,91,112), (6,149,47), (12,130,149), (18,167,180), (11,30,78), (5,16,94), (4,34,113), (8,37,58), (7,12,44), (17,72,86), (16,125,133), (10,103,176), (9,64,135), (13,84,4), (14,55,83), (20,39,157), (19,0,38), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,57,6), (15,133,21), (6,84,12), (12,4,34), (18,54,68), (11,20,91), (5,10,110), (4,116,22), (8,80,116), (7,80,118), (17,186,192), (16,71,84), (10,82,172), (9,125,40), (13,157,80), (14,79,146), (20,213,128), (19,0,39), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,68,48), (15,16,84), (6,130,69), (12,52,86), (18,141,150), (11,167,23), (5,111,46), (4,94,14), (8,147,189), (7,147,187), (17,140,158), (16,163,173), (10,109,35), (9,179,103), (13,111,45), (14,190,62), (20,209,122), (19,0,40), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,22,11), (15,106,136), (6,21,88), (12,138,108), (18,196,48), (11,3,89), (5,81,185), (4,99,194), (8,174,133), (7,133,90), (17,110,184), (16,108,158), (10,93,170), (9,85,164), (13,133,116), (14,36,65), (20,111,18), (19,0,41), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,14,42), (15,113,142), (6,80,165), (12,123,89), (18,133,187), (11,162,21), (5,125,17), (4,46,131), (8,2,171), (7,142,104), (17,21,79), (16,91,147), (10,96,177), (9,153,57), (13,88,75), (14,118,169), (20,11,165), (19,0,42), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,7,29), (15,121,1), (6,82,3), (12,103,68), (18,46,105), (11,27,115), (5,73,174), (4,76,178), (8,47,17), (7,154,116), (17,23,81), (16,24,83), (10,143,49), (9,20,104), (13,109,98), (14,74,124), (20,188,125), (19,0,43), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,33,42), (15,68,124), (6,87,24), (12,101,71), (18,179,28), (11,76,172), (5,38,151), (4,23,133), (8,129,99), (7,91,64), (17,25,85), (16,26,85), (10,95,3), (9,132,56), (13,65,49), (14,204,56), (20,189,129), (19,0,44), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,63,56), (15,20,90), (6,94,40), (12,99,72), (18,112,166), (11,125,6), (5,213,131), (4,179,105), (8,20,194), (7,40,14), (17,28,91), (16,27,87), (10,40,159), (9,75,2), (13,6,183), (14,106,210), (20,190,135), (19,0,45), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,55,29), (15,99,23), (6,131,73), (12,166,147), (18,140,194), (11,138,17), (5,204,126), (4,164,97), (8,154,128), (7,157,132), (17,198,44), (16,182,41), (10,73,192), (9,124,73), (13,184,174), (14,127,24), (20,8,164), (19,0,46), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,46,6), (15,31,107), (6,4,111), (12,59,44), (18,159,13), (11,146,37), (5,198,119), (4,150,89), (8,87,69), (7,55,37), (17,175,7), (16,148,13), (10,97,30), (9,6,126), (13,173,162), (14,156,50), (20,62,201), (19,0,47), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,37,48), (15,111,41), (6,37,153), (12,132,115), (18,190,44), (11,156,46), (5,190,113), (4,138,81), (8,33,3), (7,174,153), (17,120,193), (16,111,165), (10,123,68), (9,72,9), (13,161,150), (14,181,76), (20,116,27), (19,0,48), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows22_sound cycles_valid certificate2

private def batch3 : List ℕ := [1806954, 1810629, 1812624, 1813569, 1817349, 1824804, 1825749, 1825854, 1826799, 1827744, 1828689, 1830474, 1830579, 1835304, 1838979, 1840974]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows22 cycles batch3 [
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,51,11), (15,72,27), (6,110,76), (12,92,77), (18,169,24), (11,213,127), (5,132,85), (4,70,29), (8,184,173), (7,137,123), (17,33,103), (16,28,90), (10,125,89), (9,115,92), (13,83,79), (14,131,67), (20,191,140), (19,0,49), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,20,34), (15,18,138), (6,118,89), (12,111,104), (18,183,42), (11,185,102), (5,147,116), (4,193,158), (8,38,23), (7,70,56), (17,35,108), (16,95,159), (10,16,178), (9,10,174), (13,193,181), (14,85,44), (20,20,174), (19,0,50), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,3,67), (15,104,79), (6,155,133), (12,160,151), (18,130,193), (11,61,193), (5,82,64), (4,2,196), (8,6,200), (7,191,181), (17,203,58), (16,186,50), (10,100,81), (9,112,100), (13,16,12), (14,61,38), (20,12,170), (19,0,51), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,64,42), (15,34,11), (6,25,8), (12,54,50), (18,152,11), (11,72,206), (5,78,60), (4,205,187), (8,144,135), (7,100,89), (17,185,20), (16,151,16), (10,128,113), (9,190,163), (13,5,1), (14,89,57), (20,66,206), (19,0,52), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,30,11), (15,51,46), (6,161,156), (12,158,155), (18,53,126), (11,118,40), (5,50,48), (4,157,151), (8,90,89), (7,139,136), (17,204,63), (16,187,52), (10,47,43), (9,54,48), (13,149,148), (14,194,179), (20,13,171), (19,0,53), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,22,42), (6,136,154), (12,105,110), (18,176,39), (11,121,57), (5,42,58), (4,33,57), (8,80,88), (7,109,118), (17,40,123), (16,98,166), (10,56,76), (9,192,19), (13,23,25), (14,27,52), (20,24,178), (19,0,54), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,28,48), (15,101,131), (6,7,27), (12,175,6), (18,202,64), (11,130,66), (5,32,54), (4,21,49), (8,26,34), (7,15,21), (17,2,69), (16,55,129), (10,83,102), (9,62,86), (13,9,11), (14,48,77), (20,78,1), (19,0,55), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,27,61), (15,28,49), (6,139,158), (12,82,88), (18,95,161), (11,197,143), (5,200,8), (4,68,92), (8,125,131), (7,120,129), (17,41,125), (16,31,104), (10,107,126), (9,44,71), (13,53,60), (14,197,18), (20,192,144), (19,0,56), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,20,34), (15,108,138), (6,9,30), (12,150,161), (18,121,191), (11,208,155), (5,191,5), (4,61,82), (8,66,70), (7,24,34), (17,3,71), (16,2,58), (10,131,154), (9,105,123), (13,38,44), (14,4,45), (20,19,175), (19,0,57), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,12,11), (15,38,71), (6,42,62), (12,48,56), (18,148,9), (11,210,164), (5,179,1), (4,51,74), (8,199,7), (7,141,150), (17,189,34), (16,152,21), (10,156,182), (9,173,8), (13,31,35), (14,34,68), (20,71,212), (19,0,58), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,4,56), (15,123,3), (6,71,97), (12,120,128), (18,170,37), (11,12,177), (5,172,209), (4,36,69), (8,132,146), (7,47,53), (17,146,202), (16,115,177), (10,183,23), (9,42,78), (13,15,24), (14,51,100), (20,124,48), (19,0,59), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,58,61), (15,50,94), (6,15,43), (12,171,8), (18,137,204), (11,176,128), (5,208,35), (4,176,3), (8,102,115), (7,170,179), (17,4,77), (16,57,131), (10,24,66), (9,189,30), (13,139,147), (14,173,20), (20,83,2), (19,0,60), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,57,6), (15,133,21), (6,145,12), (12,78,91), (18,16,97), (11,36,196), (5,154,201), (4,9,58), (8,10,29), (7,63,76), (17,42,134), (16,32,107), (10,54,90), (9,169,17), (13,182,195), (14,95,161), (20,195,145), (19,0,61), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,13), (3,16,18), (15,80,141), (6,152,32), (12,75,96), (18,154,19), (11,81,43), (5,112,175), (4,166,15), (8,93,109), (7,6,27), (17,46,141), (16,33,110), (10,186,52), (9,101,149), (13,119,130), (14,10,92), (20,197,146), (19,0,62), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,54,42), (15,26,98), (6,157,45), (12,98,118), (18,165,36), (11,49,13), (5,134,211), (4,80,143), (8,137,164), (7,152,175), (17,48,145), (16,103,171), (10,86,145), (9,176,47), (13,43,59), (14,175,59), (20,31,182), (19,0,63), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,114,42), (6,29,81), (12,146,167), (18,115,189), (11,140,116), (5,74,146), (4,106,180), (8,111,141), (7,66,87), (17,9,89), (16,6,70), (10,161,44), (9,97,162), (13,64,76), (14,152,53), (20,22,179), (19,0,64), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows22_sound cycles_valid certificate3

private def batch4 : List ℕ := [1844649, 1847589, 1848429, 1850424, 1851369, 1853154, 1859874, 1862604, 1863549, 1875939, 1879719, 1984614, 1986399, 1996899, 1998789, 1999629]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows22 cycles batch4 [
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,7,29), (15,55,1), (6,33,95), (12,165,14), (18,127,200), (11,107,87), (5,87,181), (4,16,107), (8,163,188), (7,200,30), (17,12,92), (16,59,137), (10,63,135), (9,172,63), (13,163,179), (14,104,32), (20,86,4), (19,0,65), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,49,34), (15,73,29), (6,96,19), (12,109,135), (18,96,171), (11,207,190), (5,24,115), (4,30,122), (8,74,103), (7,32,61), (17,160,10), (16,118,4), (10,162,70), (9,151,53), (13,172,191), (14,109,46), (20,133,54), (19,0,66), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,41,67), (15,78,37), (6,5,79), (12,90,121), (18,22,110), (11,147,134), (5,61,164), (4,184,75), (8,104,140), (7,39,72), (17,51,156), (16,105,174), (10,164,78), (9,38,121), (13,114,129), (14,206,144), (20,35,184), (19,0,67), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,26,29), (15,13,134), (6,39,126), (12,143,173), (18,172,50), (11,16,9), (5,2,103), (4,207,108), (8,81,120), (7,167,195), (17,15,101), (16,7,77), (10,62,155), (9,148,61), (13,132,156), (14,184,129), (20,25,181), (19,0,68), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,17,6), (15,93,64), (6,70,163), (12,37,64), (18,198,73), (11,31,18), (5,207,98), (4,199,101), (8,30,62), (7,69,106), (17,196,52), (16,156,35), (10,88,184), (9,25,114), (13,118,142), (14,209,165), (20,80,3), (19,0,69), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,2,11), (15,30,5), (6,11,98), (12,87,125), (18,158,33), (11,191,187), (5,29,140), (4,123,42), (8,196,40), (7,185,19), (17,55,163), (16,106,178), (10,117,31), (9,160,84), (13,68,82), (14,111,72), (20,37,185), (19,0,70), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,13,56), (15,66,67), (6,50,166), (12,137,1), (18,27,117), (11,122,129), (5,133,67), (4,103,32), (8,57,97), (7,48,97), (17,22,112), (16,9,82), (10,140,84), (9,21,138), (13,30,52), (14,213,2), (20,28,183), (19,0,71), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,59,34), (15,83,92), (6,26,142), (12,85,129), (18,15,106), (11,73,92), (5,160,96), (4,24,170), (8,166,14), (7,79,131), (17,62,172), (16,109,183), (10,5,146), (9,29,161), (13,138,165), (14,133,154), (20,40,187), (19,0,72), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,51,11), (15,10,27), (6,52,17), (12,153,23), (18,45,135), (11,86,103), (5,149,92), (4,7,161), (8,96,149), (7,189,36), (17,24,116), (16,63,149), (10,39,171), (9,94,37), (13,124,155), (14,164,187), (20,92,5), (19,0,73), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,14,42), (15,81,142), (6,141,128), (12,95,148), (18,77,163), (11,64,112), (5,9,210), (4,120,111), (8,182,49), (7,111,178), (17,177,37), (16,124,14), (10,41,27), (9,118,110), (13,28,61), (14,199,63), (20,141,61), (19,0,74), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,51,11), (15,102,27), (6,110,109), (12,24,77), (18,184,67), (11,109,157), (5,196,195), (4,86,85), (8,130,198), (7,151,8), (17,200,84), (16,162,48), (10,151,150), (9,195,194), (13,171,13), (14,75,189), (20,90,7), (19,0,75), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,53,56), (15,8,25), (6,124,75), (12,43,27), (18,87,6), (11,108,149), (5,205,141), (4,148,100), (8,132,114), (7,75,53), (17,8,164), (16,141,69), (10,157,110), (9,98,45), (13,74,159), (14,208,14), (20,153,112), (19,0,76), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,36,61), (15,95,120), (6,55,22), (12,97,79), (18,41,174), (11,53,99), (5,26,187), (4,88,40), (8,102,86), (7,194,179), (17,95,17), (16,88,17), (10,187,142), (9,46,1), (13,7,94), (14,107,132), (20,113,67), (19,0,77), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,17,6), (15,4,64), (6,70,58), (12,67,64), (18,18,156), (11,15,79), (5,99,84), (4,13,211), (8,111,108), (7,95,87), (17,106,30), (16,23,154), (10,134,124), (9,147,131), (13,107,19), (14,91,178), (20,60,10), (19,0,78), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,1,24), (15,14,82), (6,143,135), (12,36,33), (18,75,3), (11,38,105), (5,83,79), (4,203,197), (8,193,186), (7,117,114), (17,16,178), (16,144,79), (10,190,179), (9,90,83), (13,92,190), (14,139,26), (20,154,120), (19,0,79), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,63,56), (15,20,90), (6,44,40), (12,19,18), (18,4,147), (11,186,44), (5,128,121), (4,141,134), (8,31,27), (7,126,124), (17,165,68), (16,132,60), (10,195,188), (9,158,154), (13,40,128), (14,23,117), (20,63,21), (19,0,80), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows22_sound cycles_valid certificate4

private def batch5 : List ℕ := [2002569, 2005404, 2012964, 2016744, 2019474, 2023254, 2024199, 2024304, 2026194, 2029974, 2030919, 2032704, 2033649, 2038479, 2040369, 2043099]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows22 cycles batch5 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,36,61), (15,36,120), (6,112,120), (12,140,141), (18,182,118), (11,74,151), (5,59,63), (4,154,162), (8,136,139), (7,159,161), (17,59,201), (16,180,121), (10,114,116), (9,140,146), (13,51,140), (14,28,136), (20,109,69), (19,0,81), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,13,56), (15,132,67), (6,50,61), (12,174,1), (18,55,197), (11,106,183), (5,41,51), (4,121,135), (8,150,155), (7,78,83), (17,168,80), (16,62,11), (10,194,12), (9,137,152), (13,14,104), (14,94,16), (20,6,194), (19,0,82), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,19,61), (15,19,140), (6,164,31), (12,29,40), (18,63,2), (11,180,58), (5,193,21), (4,48,83), (8,46,61), (7,162,172), (17,26,188), (16,146,86), (10,32,77), (9,77,108), (13,106,27), (14,73,39), (20,156,132), (19,0,83), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,55,29), (15,40,23), (6,131,13), (12,133,147), (18,175,116), (11,211,111), (5,156,3), (4,210,59), (8,195,12), (7,192,4), (17,66,5), (16,182,128), (10,141,192), (9,124,188), (13,73,174), (14,176,151), (20,115,79), (19,0,84), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,10), (2,8,3), (3,30,11), (15,51,46), (6,99,156), (12,76,100), (18,160,104), (11,178,67), (5,186,40), (4,124,198), (8,96,117), (7,13,36), (17,121,47), (16,93,34), (10,6,74), (9,139,16), (13,187,97), (14,97,90), (20,123,91), (19,0,85), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,68,48), (15,75,84), (6,72,137), (12,9,30), (18,57,1), (11,209,119), (5,150,23), (4,91,163), (8,52,72), (7,50,77), (17,180,97), (16,135,80), (10,121,189), (9,18,89), (13,135,62), (14,201,212), (20,72,41), (19,0,86), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,60,24), (15,6,17), (6,108,10), (12,73,102), (18,94,26), (11,4,131), (5,142,19), (4,78,152), (8,183,11), (7,169,190), (17,124,50), (16,94,36), (10,148,28), (9,82,145), (13,121,48), (14,11,29), (20,126,93), (19,0,87), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,10), (2,0,21), (3,59,34), (15,83,92), (6,74,142), (12,164,11), (18,185,129), (11,85,198), (5,93,180), (4,117,204), (8,85,110), (7,62,86), (17,181,99), (16,68,15), (10,167,60), (9,66,129), (13,170,89), (14,153,174), (20,9,203), (19,0,88), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,43,56), (15,91,112), (6,149,47), (12,130,149), (18,30,180), (11,104,2), (5,80,170), (4,104,190), (8,165,191), (7,82,113), (17,72,14), (16,184,133), (10,38,118), (9,193,81), (13,146,69), (14,207,19), (20,118,87), (19,0,89), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,10,24), (15,117,143), (6,121,34), (12,55,81), (18,145,85), (11,142,55), (5,52,153), (4,64,153), (8,105,142), (7,122,160), (17,131,56), (16,30,169), (10,147,51), (9,59,144), (13,100,26), (14,82,128), (20,65,36), (19,0,90), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,3,67), (15,43,79), (6,155,66), (12,127,151), (18,164,114), (11,152,62), (5,49,145), (4,54,146), (8,51,76), (7,26,59), (17,76,19), (16,186,134), (10,168,81), (9,112,27), (13,91,12), (14,112,162), (20,119,89), (19,0,91), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,57,6), (15,133,21), (6,84,12), (12,4,34), (18,131,68), (11,100,14), (5,76,194), (4,192,93), (8,22,55), (7,149,180), (17,186,111), (16,136,84), (10,11,115), (9,74,171), (13,32,134), (14,17,69), (20,75,46), (19,0,92), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,47,48), (15,57,105), (6,125,46), (12,69,107), (18,153,102), (11,110,26), (5,70,189), (4,181,84), (8,157,190), (7,52,88), (17,136,60), (16,96,39), (10,46,144), (9,122,43), (13,18,122), (14,41,101), (20,130,96), (19,0,93), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,8,6), (15,88,146), (6,91,35), (12,156,16), (18,177,124), (11,11,158), (5,202,107), (4,169,95), (8,143,181), (7,105,146), (17,187,117), (16,72,18), (10,9,132), (9,51,167), (13,3,110), (14,87,182), (20,15,210), (19,0,94), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,60,24), (15,96,17), (6,1,102), (12,122,159), (18,21,178), (11,33,179), (5,183,102), (4,145,77), (8,21,64), (7,125,171), (17,83,29), (16,1,138), (10,75,193), (9,177,106), (13,169,96), (14,135,31), (20,121,95), (19,0,95), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,114,42), (6,136,81), (12,65,110), (18,8,162), (11,202,144), (5,212,139), (4,73,4), (8,123,172), (7,155,196), (17,142,67), (16,98,43), (10,130,76), (9,192,119), (13,95,25), (14,60,183), (20,136,100), (19,0,96), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows22_sound cycles_valid certificate5

private def batch6 : List ℕ := [2044149, 2046879, 2047824, 2048874, 2049819, 2051604, 2052549, 2059269, 2065779, 2072499, 2074389]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows22 cycles batch6 [
  [(0,0,0), (0,0,1), (1,2,10), (2,14,17), (3,27,61), (15,122,49), (6,139,85), (12,49,88), (18,139,82), (11,69,10), (5,148,86), (4,109,53), (8,168,19), (7,166,2), (17,143,70), (16,31,175), (10,174,126), (9,44,185), (13,117,60), (14,25,142), (20,70,44), (19,0,97), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,10), (2,20,9), (3,5,42), (15,135,77), (6,105,65), (12,172,41), (18,122,61), (11,25,188), (5,177,123), (4,31,191), (8,71,121), (7,184,33), (17,190,130), (16,139,89), (10,50,191), (9,58,13), (13,55,167), (14,166,81), (20,81,51), (19,0,98), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,13), (3,65,18), (15,62,9), (6,144,100), (12,63,113), (18,149,100), (11,39,199), (5,169,117), (4,20,182), (8,9,63), (7,93,148), (17,147,75), (16,99,45), (10,79,29), (9,111,80), (13,39,160), (14,192,114), (20,137,102), (19,0,99), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,57,6), (15,69,21), (6,145,107), (12,47,91), (18,56,7), (11,123,68), (5,106,68), (4,60,5), (8,54,100), (7,107,164), (17,149,78), (16,32,179), (10,129,90), (9,169,117), (13,72,195), (14,143,71), (20,73,49), (19,0,100), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,10), (2,18,19), (3,47,48), (15,145,105), (6,18,148), (12,119,163), (18,92,35), (11,132,82), (5,101,65), (4,50,213), (8,185,42), (7,10,68), (17,90,36), (16,3,145), (10,153,120), (9,39,3), (13,63,180), (14,171,103), (20,127,99), (19,0,101), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,10), (2,16,7), (3,32,56), (15,85,44), (6,114,83), (12,168,45), (18,49,203), (11,75,32), (5,136,100), (4,189,147), (8,160,18), (7,135,186), (17,191,139), (16,140,92), (10,181,152), (9,182,143), (13,186,108), (14,66,22), (20,84,53), (19,0,102), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,10), (2,2,11), (3,26,29), (15,13,134), (6,151,126), (12,61,116), (18,71,23), (11,88,45), (5,130,95), (4,173,137), (8,91,151), (7,42,99), (17,152,82), (16,102,49), (10,18,180), (9,52,26), (13,175,101), (14,93,47), (20,138,104), (19,0,103), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,10), (2,10,15), (3,35,6), (15,47,42), (6,29,23), (12,114,167), (18,151,109), (11,8,195), (5,33,27), (4,140,129), (8,159,24), (7,108,177), (17,96,43), (16,6,150), (10,53,44), (9,97,93), (13,131,76), (14,200,186), (20,131,101), (19,0,104), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,10), (2,4,1), (3,50,24), (15,89,103), (6,132,147), (12,162,51), (18,38,199), (11,212,203), (5,31,47), (4,28,45), (8,16,77), (7,176,43), (17,195,154), (16,143,100), (10,26,42), (9,166,184), (13,17,143), (14,7,35), (20,88,57), (19,0,105), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,10), (2,12,5), (3,62,67), (15,129,15), (6,14,41), (12,35,106), (18,119,72), (11,150,145), (5,135,176), (4,206,35), (8,73,153), (7,35,119), (17,166,107), (16,37,8), (10,58,92), (9,23,55), (13,168,105), (14,108,168), (20,82,56), (19,0,106), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,10), (2,6,13), (3,45,18), (15,137,33), (6,77,113), (12,176,66), (18,168,134), (11,166,169), (5,118,166), (4,186,19), (8,148,35), (7,51,140), (17,57,18), (16,157,120), (10,111,149), (9,142,191), (13,145,90), (14,157,12), (20,166,150), (19,0,107), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows22_sound cycles_valid certificate6

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows rows0 (append_rows rows1 rows2)) (append_rows (append_rows rows3 rows4) (append_rows rows5 rows6)))

end PascalColumnTwentyTwo

open PascalColumnTwentyTwo

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := allRows
