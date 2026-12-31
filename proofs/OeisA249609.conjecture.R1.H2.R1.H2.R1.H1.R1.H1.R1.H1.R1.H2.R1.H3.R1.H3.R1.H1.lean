import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389527
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24958e24bfe0cb03c328c2980747dba7078d1f05/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.lean

/-!
# Even digit weight in column 22 for 112 residues of 3240 r + 209

The absolute coefficients of the falling factorial sum to 22!, below
2^90. Write its value in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 22! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 2352 nonzero starting fractions
lie on 25 cycles. The kernel checks all 3810 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece carries its validity proof. I adapted
the division verifier from PR 386609. The cycle tables and references
below are specific to these 112 residues.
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
  | r :: rs, ws :: wss => checkRow22 orbs (3240 * r + 209 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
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


private def cycle0 : Orbit := (11, 6, [
  (9,3,1), (10,6,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle0 : {o : Orbit // OrbitValid o} :=
  ⟨cycle0, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle0_ok : OrbitValid cycle0 := checkedCycle0.property

private def cycle1 : Orbit := (3556553, 513782, [
  (360,3423689,1), (479,2945577,1), (720,2777043,1), (1080,2130397,1),
  (1440,1483751,1), (1800,837105,0), (2160,190459,1), (2520,3100366,1),
  (2880,2453720,0), (3240,1807074,1), (3600,1160428,0), (3960,513782,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (10082827755, 2200922606, [
  (6480,9664834061,1), (6599,2027036953,0), (7560,5867405426,0), (14040,3248489126,0),
  (14159,3860278363,0), (15120,9533888246,0), (21600,6914971946,1), (21719,5693519773,1),
  (22680,3117543311,1), (29160,498627011,0), (29279,7526761183,0), (30240,6784026131,1),
  (36720,4165109831,0), (36839,9360002593,0), (37800,367681196,1), (44280,7831592651,0),
  (44399,1110416248,1), (45360,4034164016,0), (51840,1415247716,1), (51959,2943657658,0),
  (52920,7700646836,1), (59400,5081730536,1), (59519,4776899068,0), (60480,1284301901,1),
  (66960,8748213356,1), (67079,6610140478,1), (68040,4950784721,0), (74520,2331868421,0),
  (74639,8443381888,0), (75600,8617267541,0), (82080,5998351241,0), (82199,193795543,0),
  (83160,2200922606,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property


private def arc3_0 : List Point := [
  (453420,177544080793,1), (588719,102931286459,1), (718200,59940716068,0), (967500,160974398818,1),
  (1062000,292660857568,1), (1134000,136360338193,1), (1799219,5363816459,1), (1852200,203033088568,1),
  (2082719,202893504584,0), (2422919,152500103834,1), (2535419,94013935709,0), (2706419,350029791959,0),
  (2823599,101132015909,0), (3107099,298661704034,0), (4236419,201333215084,1), (4915199,97364608034,1),
  (6825719,137149027709,1), (7109219,334678715834,0), (7242419,276928253834,0), (7525919,115171658834,1),
  (7643099,225560165909,1), (8158320,63934267168,1), (9055919,325761365084,0), (9056700,79888721068,0),
  (9132419,156647708834,0), (9292320,207026639668,0), (9339419,164004770084,0), (10092420,315970397668,1),
  (10868699,293338944284,0), (11152199,131582349284,0), (11226420,99776487043,1), (11551500,179120170693,1),
  (11608200,42560276068,0), (11740500,83206805068,0), (11835000,214893263818,1), (12569699,41371940534,0),
  (12874500,226299177568,1), (12908700,161038587943,0), (13139219,2253112709,0), (14103000,141791725693,1),
  (14163599,98021312159,1), (14175000,344777489443,0), (14840219,109572392084,1), (15309000,128583578818,1),
  (15369419,190865450084,0), (15576419,198222511334,1), (16443000,271675951318,1), (16786919,100655041334,0)
]

set_option maxRecDepth 4096 in
private def checkedArc3_0 : {xs : List Point // Path 359286283125 (0,352554248818,0) xs} :=
  ⟨arc3_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_0_ok : Path 359286283125 (0,352554248818,0) arc3_0 := checkedArc3_0.property

private def arc3_1 : List Point := [
  (17389199,165800090534,0), (17577000,55482040693,1), (19376219,36470853959,1), (19866719,241357603334,0),
  (19999919,183607141334,0), (20283419,21850546334,0), (21606419,225083191334,0), (21889919,63326596334,0),
  (22096919,70683657584,0), (23133420,165101265793,1), (23467320,199249880293,1), (23515200,107885054818,1),
  (23909699,38261236784,1), (24365700,215204334193,0), (24550920,343966731418,0), (24601320,342342252793,0),
  (24649200,250977427318,1), (24876000,64024131943,1), (24884820,18829062793,1), (25666200,333682646068,1),
  (25684920,127772820793,0), (25896719,268218283334,1), (25915500,75430045693,0), (25949700,10169456068,0),
  (26103719,275575344584,1), (26637599,166456794659,1), (27083700,153261828568,1), (27216000,193908357568,0),
  (27333000,254295511318,1), (28126919,97544337584,0), (28729199,162689386784,1), (29484000,120806819443,0),
  (29767500,156579912568,0), (31740599,129128349659,0), (32946419,221972487584,0), (35249699,35150533034,1),
  (35374320,264574659043,1), (35422200,173209833568,0), (36272700,280529112943,1), (36791820,84153841543,0),
  (36953219,67577891459,1), (37236719,265107579584,1), (37573200,39721141693,0), (37856700,75494234818,0),
  (37925820,227246214043,1), (37977599,163346090909,0), (38654219,174897170834,1), (38725920,336189972043,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_1 : {xs : List Point // Path 359286283125 (16786919,100655041334,0) xs} :=
  ⟨arc3_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_1_ok : Path 359286283125 (16786919,100655041334,0) arc3_1 := checkedArc3_1.property

private def arc3_2 : List Point := [
  (39051000,56247372568,1), (39240000,319620290068,1), (39390419,263547290084,0), (39466919,94433633834,1),
  (39673919,101790695084,0), (40185000,199339745068,0), (40374000,103426379443,1), (40540500,78812318818,0),
  (41391000,186131598193,0), (43473719,299325320834,1), (43964219,144925787084,1), (44097419,87175325084,0),
  (44209919,28689156959,1), (44214599,197563832159,0), (44493419,226218845084,0), (45703919,128651375084,1),
  (45910919,136008436334,0), (47329200,238534612318,0), (47723699,103586015534,0), (48007199,301115703659,0),
  (48463200,22340701693,1), (48500219,71824248959,1), (48916919,211603475084,0), (49549320,256797899668,0),
  (49597200,165433074193,0), (49710719,333543062084,1), (49832820,292570992793,1), (49917719,340900123334,1),
  (49994219,171786467084,1), (50334419,121393066334,1), (50446919,62906898209,1), (50632920,42228467668,0),
  (50730419,260436586334,1), (50731200,308525446693,0), (50958000,121572151318,0), (50966820,76377082168,1),
  (51147000,25658785693,0), (52092000,264664523818,1), (52281000,168751158193,1), (52447500,144137097568,1),
  (52826699,66257570534,1), (53226000,48470613193,0), (53298000,251456376943,0), (53415000,311843530693,0),
  (54244199,335333444909,1), (54715500,71035559443,0), (54813719,296214617084,0), (55153919,245821216334,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_2 : {xs : List Point // Path 359286283125 (38725920,336189972043,1) xs} :=
  ⟨arc3_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_2_ok : Path 359286283125 (38725920,336189972043,1) arc3_2 := checkedArc3_2.property

private def arc3_3 : List Point := [
  (55437419,84064621334,0), (55849500,214127931943,0), (56760419,287297266334,1), (56967419,294654327584,0),
  (57043919,125540671334,1), (58780199,262231906784,1), (60605820,214803399043,0), (60767219,132902670209,0),
  (61456320,322122678418,1), (61504200,230757852943,1), (61674419,118282362584,0), (62638200,14563942318,0),
  (63280919,159758412584,0), (63771419,5358878834,1), (63772200,157656314818,1), (63904500,198302843818,0),
  (63999000,329989302568,0), (65322000,17882026318,0), (65416500,149568485068,0), (65488500,352554248818,0)
]

set_option maxRecDepth 4096 in
private def checkedArc3_3 : {xs : List Point // Path 359286283125 (55153919,245821216334,1) xs} :=
  ⟨arc3_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_3_ok : Path 359286283125 (55153919,245821216334,1) arc3_3 := checkedArc3_3.property

private def cycle3 : Orbit := (359286283125, 352554248818, (arc3_0 ++ (arc3_1 ++ (arc3_2 ++ arc3_3))))

set_option maxRecDepth 4096 in
private lemma cycle3_ok : OrbitValid cycle3 :=
  ⟨by decide, by decide, (joinPath arc3_0_ok (joinPath arc3_1_ok (joinPath arc3_2_ok arc3_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc4_0 : List Point := [
  (283500,67664478268,0), (1945739,352372859609,0), (2739539,115026163484,1), (2859239,30760655234,0),
  (5733000,236333748268,1), (7559039,239454313484,1), (7842539,77697718484,1), (8466239,224834005859,1),
  (13097700,103748641768,1), (14079539,111915459734,0), (14458500,59887718893,1), (14703239,259051747109,0),
  (17640000,301658527018,1), (20436239,61867692734,0), (20600039,343662889109,1), (21042000,12363078268,1),
  (23587200,349494238018,0), (23870700,25981048018,0), (24721200,133300327393,1), (25004700,169073420518,1),
  (25136039,270561350984,0), (25419539,108804755984,1), (25759739,58411355234,0), (26138700,312165793018,0),
  (26365500,125212497643,1), (26837039,18594347234,0), (27240239,131858527109,0), (27499500,268304870143,0),
  (28633500,52110959518,1), (30681000,150789395143,0), (31656539,143022497234,0), (36911700,234398199268,1),
  (37893539,177240238484,0), (38045700,18204288643,0), (38177039,15483643484,1), (38296739,290504418359,1),
  (38517239,324376525859,0), (43722000,359206546393,0), (49233539,174129534734,0), (49857239,321265822109,0),
  (49952700,83529067393,1), (50770739,358939900859,1), (51086700,226621439893,1), (52220700,10427529268,0),
  (52447500,182760517018,0), (53581500,325852889518,0), (54999000,145432072018,1), (55470539,208347275984,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_0 : {xs : List Point // Path 359286283125 (0,31891385143,0) xs} :=
  ⟨arc4_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_0_ok : Path 359286283125 (0,31891385143,0) arc4_0 := checkedArc4_0.property

private def arc4_1 : List Point := [
  (55590239,124081767734,1), (56094239,355483563359,1), (57046500,244110507643,1), (59314500,171008969518,1),
  (60913739,120625430234,0), (61197239,318155118359,1), (61991039,80808422234,1), (62110739,355829197109,0),
  (62993700,291946218643,1), (64127700,75752308018,0), (65261700,218844680518,0), (65488500,31891385143,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_1 : {xs : List Point // Path 359286283125 (55470539,208347275984,1) xs} :=
  ⟨arc4_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_1_ok : Path 359286283125 (55470539,208347275984,1) arc4_1 := checkedArc4_1.property

private def cycle4 : Orbit := (359286283125, 31891385143, (arc4_0 ++ arc4_1))

set_option maxRecDepth 4096 in
private lemma cycle4_ok : OrbitValid cycle4 :=
  ⟨by decide, by decide, (joinPath arc4_0_ok arc4_1_ok rfl), by decide +kernel⟩


private def arc5_0 : List Point := [
  (139500,201592413331,0), (479819,330249987953,1), (780959,146400483653,0), (1117919,239837136578,1),
  (1247159,162437889653,1), (2198459,340819468028,1), (2268000,340635933331,1), (2634419,122766047828,1),
  (2664659,356856874028,0), (3484800,256962940081,0), (3862919,291262500953,1), (5015819,233818171703,0),
  (5185800,4995936331,0), (5280419,126395202203,1), (5389319,250828289828,1), (5653919,143405320328,0),
  (5783159,66006073403,1), (6008580,48656391631,0), (6523319,47077194203,1), (6734459,244387651778,1),
  (7170419,26334231578,1), (7567319,224486060453,0), (7868459,40636556153,1), (8361000,301134933331,1),
  (8398919,194830684703,1), (8739000,45538775206,1), (8772419,211840802828,0), (8843580,107759762881,0),
  (9285959,235055540528,0), (10189919,46973504078,1), (10629000,204703117081,0), (11007000,308393242081,1),
  (11111580,11327946631,1), (12039300,3020886331,1), (12476819,145064362328,1), (12606300,158556073831,1),
  (12897000,108271300831,1), (13275000,211961425831,0), (14352419,292817852828,0), (14752980,100017566881,0),
  (14874300,62124257581,0), (15592500,43563725206,0), (15859919,106076875328,0), (16242300,163641827581,0),
  (17065080,207302282881,1), (17293500,150883004581,0), (17406659,223096612778,0), (18357959,42191908028,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_0 : {xs : List Point // Path 359286283125 (0,77781466456,0) xs} :=
  ⟨arc5_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_0_ok : Path 359286283125 (0,77781466456,0) arc5_0 := checkedArc5_0.property

private def arc5_1 : List Point := [
  (19261919,213396154703,1), (19333080,110870466631,0), (20778419,96325065953,0), (21175319,294476894828,1),
  (21345300,126313382581,0), (21476459,110627390528,0), (21685500,4062725206,1), (21813419,204064043453,1),
  (23764500,215072129581,0), (25711319,198045078578,1), (25809480,258663458131,1), (25975919,90622109078,0),
  (26012459,14195574278,1), (26599500,274175500831,1), (27298800,322287718831,0), (27429959,208614558653,1),
  (27631800,328089428206,0), (27865919,349847421578,0), (27896159,224651964653,1), (28350000,309528895831,0),
  (29566800,225855902581,1), (29899800,231657611956,1), (30511919,353476575953,1), (30548459,277050041153,0),
  (30618000,213097079581,0), (30885419,11200410953,1), (31834800,129424086331,1), (32401919,253415605328,1),
  (32886000,116665263331,0), (33819419,88548306578,0), (34030980,358205978131,0), (34102800,32992270081,0),
  (34254000,218182833331,0), (34358580,280403821006,0), (34443000,270027895831,0), (34783319,5181446078,0),
  (34925580,76652725381,1), (35047919,257044759703,0), (35154000,20233447081,1), (35156819,22191564203,1),
  (35853300,68345665081,1), (36298980,261774161881,0), (36420300,223880852581,1), (36968159,31788332153,0),
  (37089000,277286204581,1), (37193580,339507192256,0), (37278000,329131267081,1), (37334819,355135617953,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_1 : {xs : List Point // Path 359286283125 (18357959,42191908028,1) xs} :=
  ⟨arc5_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_1_ok : Path 359286283125 (18357959,42191908028,1) arc5_1 := checkedArc5_1.property

private def arc5_2 : List Point := [
  (38355419,351402773453,0), (39053459,6418814903,1), (39357000,180854388331,0), (39406500,108888503956,1),
  (39546000,232699450831,0), (39583919,160612943453,1), (39692819,285046031078,0), (39957419,177623061578,0),
  (40736819,103168614203,0), (41107500,216207783331,1), (41473919,60551972828,0), (42891419,254970957203,1),
  (43942500,275311154581,0), (44119919,64181127203,1), (45159300,191638161331,0), (46009919,323406439703,0),
  (46040159,198210982778,0), (46210500,178879338331,1), (46406819,162271985453,0), (46780319,179282103578,0),
  (46860300,298957440706,0), (47427300,95206345081,0), (47683080,342617896006,0), (48125459,172841465528,1),
  (48197819,14414804828,1), (49623480,323988236881,0), (49951080,246186079756,0), (50035500,235810154581,1),
  (50413500,339500279581,1), (50446919,179178413453,1), (50518080,42434984131,1), (50942819,65840169203,1),
  (51580919,334713600953,0), (51963419,62107324703,0), (52012800,189663111331,0), (52303500,139378338331,0),
  (52624919,152836184078,0), (52681500,243068463331,0), (54432000,278421858331,1), (54982919,82746597203,1),
  (55648800,194748865081,1), (56116919,238281784703,0), (56471580,238409320381,1), (56499419,324961791578,0),
  (56896319,163827337328,1), (57534419,73414485953,0), (57916800,98317048831,0), (58172580,345728599756,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_2 : {xs : List Point // Path 359286283125 (37334819,355135617953,1) xs} :=
  ⟨arc5_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_2_ok : Path 359286283125 (37334819,355135617953,1) arc5_2 := checkedArc5_2.property

private def arc5_3 : List Point := [
  (58968000,85558225831,0), (59535000,241093413331,1), (60014819,232262819828,0), (60112980,327098940631,0),
  (60184800,1885232581,0), (60279419,124839850328,0), (60388319,249272937953,0), (60525000,238920858331,1),
  (60903000,342610983331,0), (61092000,35169762706,0), (61432319,67395521078,1), (61733459,242832299903,1),
  (62947980,26916028756,1), (63171000,246179167081,0), (63617159,94002407153,1), (64550819,135831003578,0),
  (64815419,28408034078,0), (65188919,45418152203,1), (65215980,289770495631,1), (65488500,77781466456,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_3 : {xs : List Point // Path 359286283125 (58172580,345728599756,1) xs} :=
  ⟨arc5_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_3_ok : Path 359286283125 (58172580,345728599756,1) arc5_3 := checkedArc5_3.property

private def cycle5 : Orbit := (359286283125, 77781466456, (arc5_0 ++ (arc5_1 ++ (arc5_2 ++ arc5_3))))

set_option maxRecDepth 4096 in
private lemma cycle5_ok : OrbitValid cycle5 :=
  ⟨by decide, by decide, (joinPath arc5_0_ok (joinPath arc5_1_ok (joinPath arc5_2_ok arc5_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc6_0 : List Point := [
  (126000,196566569431,0), (567000,317538381931,1), (641639,167919970103,1), (2796239,319722313103,0),
  (5177639,71488153853,0), (7174739,321450481853,1), (7881300,24510088681,0), (8448300,180045276181,1),
  (9713639,334342620728,1), (10149300,287364555556,1), (10293239,30599681228,0), (10716300,83613459931,0),
  (11710739,225018665603,1), (11868239,126858680603,1), (12265139,325010509478,0), (12984300,346467926806,1),
  (13450500,258780644431,0), (16246739,128586849353,0), (16404239,30426864353,0), (20254500,328771478806,0),
  (21205800,86724163681,0), (21337139,132146876978,0), (23473800,349578630556,0), (25318739,295009499978,0),
  (25741800,253146814306,1), (25873139,35715060728,1), (26452739,91258404353,1), (26775000,320994719431,1),
  (28917000,189999528181,0), (30409139,298569527603,1), (31311000,128131086931,0), (34530300,148938238681,1),
  (34945139,202137711353,1), (36798300,52506422431,1), (37099739,353940054353,0), (38517239,189072755603,0),
  (39406500,193110231931,0), (39532500,227673606931,1), (41674500,96678415681,1), (43053239,92640939353,1),
  (44509500,155781786931,1), (46014239,259236406853,0), (46568639,359228250728,1), (50707739,64644605603,0),
  (51104639,262796434478,0), (52125239,259063589978,0), (52390800,18288681181,0), (52522139,97929135728,1)
]

set_option maxRecDepth 4096 in
private def checkedArc6_0 : {xs : List Point // Path 359286283125 (0,162003194431,0) xs} :=
  ⟨arc6_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_0_ok : Path 359286283125 (0,162003194431,0) arc6_0 := checkedArc6_0.property

private def arc6_1 : List Point := [
  (52731000,255324306931,0), (54999000,158892490681,0), (55125000,193455865681,0), (57267000,62460674431,1),
  (60176639,69932801978,0), (60612300,117831201181,1), (61197239,66199957478,0), (61594139,264351786353,0),
  (62880300,21399384931,0), (64712639,332787268853,0), (65148300,284253851806,0), (65488500,162003194431,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_1 : {xs : List Point // Path 359286283125 (52522139,97929135728,1) xs} :=
  ⟨arc6_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_1_ok : Path 359286283125 (52522139,97929135728,1) arc6_1 := checkedArc6_1.property

private def cycle6 : Orbit := (359286283125, 162003194431, (arc6_0 ++ arc6_1))

set_option maxRecDepth 4096 in
private lemma cycle6_ok : OrbitValid cycle6 :=
  ⟨by decide, by decide, (joinPath arc6_0_ok arc6_1_ok rfl), by decide +kernel⟩


private def arc7_0 : List Point := [
  (22680,93366153224,1), (29160,342817930799,1), (51959,733788695812,0), (68040,780831681974,0),
  (74520,1030283459549,1), (97200,315319309649,1), (113400,409600296449,1), (119880,659052074024,1),
  (119999,720039385237,1), (136080,753333060824,0), (158760,38368910924,1), (165240,287820688499,0),
  (187920,631553452874,1), (210600,975286217249,0), (210719,348807999712,0), (233280,260322067349,1),
  (272160,698335818524,0), (278640,947787596099,0), (278759,335058689137,0), (317520,327104432999,1),
  (340200,670837197374,1), (346680,920288974949,0), (362880,1014569961749,0), (369360,205324825049,1),
  (369479,1022524217887,1), (414720,892790353799,1), (437519,1008774907312,1), (498960,959572719449,0),
  (505440,150327582749,0), (521640,244608569549,0), (528120,494060347124,0), (528239,637543521787,0),
  (544320,588341333924,0), (596160,466561725974,0), (596279,623794211212,0), (612360,560842712774,1),
  (635040,904575477149,1), (657720,189611327249,1), (664200,439063104824,1), (686880,782795869199,0),
  (686999,252562825687,0), (709560,67831719299,1), (725760,162112706099,0), (732240,411564483674,0),
  (748440,505845470474,1), (754920,755297248049,0), (755039,238813515112,1), (777600,40333098149,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_0 : {xs : List Point // Path 1058696914275 (0,808330303124,0) xs} :=
  ⟨arc7_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_0_ok : Path 1058696914275 (0,808330303124,0) arc7_0 := checkedArc7_0.property

private def arc7_1 : List Point := [
  (793800,134614084949,0), (800280,384065862524,0), (816480,478346849324,0), (822960,727798626899,0),
  (845759,926279043862,0), (868320,356567241374,1), (891000,700300005749,0), (913799,912529733287,1),
  (959040,672801384599,0), (981720,1016534148974,0), (1004400,301569999074,1), (1004519,541298347762,0),
  (1027080,645302763449,1), (1043280,739583750249,1), (1065960,24619600349,0), (1072440,274071377924,1),
  (1072559,527549037187,0), (1088640,368352364724,1), (1095120,617804142299,0), (1111320,712085129099,1),
  (1117800,961536906674,0), (1140480,246572756774,0), (1156680,340853743574,0), (1163279,156317651662,1),
  (1185840,934038285524,1), (1202040,1028319272324,1), (1224720,313355122424,0), (1231319,142568341087,1),
  (1253880,906539664374,1), (1276560,191575514474,1), (1292760,285856501274,1), (1299240,535308278849,0),
  (1315440,629589265649,0), (1321920,879041043224,1), (1322039,830033869837,0), (1383480,602090644499,0),
  (1390079,816284559262,0), (1406160,945823408874,1), (1412640,136578272174,0), (1428840,230859258974,0),
  (1435320,480311036549,0), (1451520,574592023349,1), (1458000,824043800924,1), (1474200,918324787724,0),
  (1480680,109079651024,0), (1480799,445053173737,0), (1519560,547093402199,0), (1526040,796545179774,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_1 : {xs : List Point // Path 1058696914275 (777600,40333098149,0) xs} :=
  ⟨arc7_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_1_ok : Path 1058696914275 (777600,40333098149,0) arc7_1 := checkedArc7_1.property

private def arc7_2 : List Point := [
  (1548720,81581029874,1), (1548839,431303863162,0), (1564920,175862016674,0), (1587600,519594781049,0),
  (1594080,769046558624,1), (1610280,863327545424,1), (1639559,60072477637,0), (1655640,492096159899,0),
  (1662120,741547937474,0), (1678320,835828924274,0), (1684800,26583787574,0), (1701000,120864774374,0),
  (1707480,370316551949,1), (1707599,46323167062,0), (1730160,714049316324,0), (1746360,808330303124,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_2 : {xs : List Point // Path 1058696914275 (1526040,796545179774,0) xs} :=
  ⟨arc7_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_2_ok : Path 1058696914275 (1526040,796545179774,0) arc7_2 := checkedArc7_2.property

private def cycle7 : Orbit := (1058696914275, 808330303124, (arc7_0 ++ (arc7_1 ++ arc7_2)))

set_option maxRecDepth 4096 in
private lemma cycle7_ok : OrbitValid cycle7 :=
  ⟨by decide, by decide, (joinPath arc7_0_ok (joinPath arc7_1_ok arc7_2_ok rfl) rfl), by decide +kernel⟩


private def arc8_0 : List Point := [
  (631919,666534283412,1), (2332800,336904992649,0), (2682839,742337689937,0), (3288600,1046101009024,1),
  (4033800,411561882649,0), (4204019,744924017912,0), (4989600,42899049649,1), (5103000,766448741899,1),
  (6075000,501150150649,0), (6391019,176998390412,0), (7654500,878434076899,0), (7785839,854323024937,0),
  (7921919,210593990912,1), (8626500,613135485649,0), (9987300,672860997649,0), (10429679,665974356737,0),
  (12888839,966308359937,1), (13024919,322579325912,1), (13494600,416183499649,1), (15309000,136531232524,0),
  (16281000,949091490649,0), (16597019,400969060412,1), (17641800,1008817002649,0), (18492419,1058482955912,0),
  (19342800,5615043274,0), (21700019,512954395412,1), (22064519,59013841037,1), (23697479,957136227737,1),
  (25782419,602542663412,1), (26252100,976110174649,1), (26487000,319173981274,0), (26666939,190809915062,1),
  (27167519,170999176037,1), (28290179,1057923029237,0), (28803600,10236660274,0), (29038500,431159316274,0),
  (30618000,808443242524,1), (30885419,714527998412,0), (31249919,260587444037,1), (31590000,543144651274,1),
  (33393179,92049514862,1), (33906600,234207330274,1), (35607600,308864220274,1), (35988419,826513333412,0),
  (36352919,372572779037,0), (36454979,159240715862,1), (36693000,767115321274,0), (38272500,66540398149,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_0 : {xs : List Point // Path 1077858849375 (0,542478071899,0) xs} :=
  ⟨arc8_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_0_ok : Path 1077858849375 (0,542478071899,0) arc8_0 := checkedArc8_0.property

private def arc8_1 : List Point := [
  (39009600,458178000274,1), (39560519,904903067912,0), (43375500,290511068149,1), (43506839,560361520562,0),
  (44007419,540550781537,0), (44347500,25212476899,0), (44527439,582758587562,1), (44857800,47609543899,1),
  (45028019,562947848537,0), (46558919,596543449037,0), (48478500,514481738149,0), (49110419,652536116537,0),
  (50811300,308908658899,0), (52002000,361168481899,1), (53581500,738452408149,1), (54315479,551189388362,1),
  (54733439,806729257562,0), (55914300,532879328899,1), (57105000,585139151899,1), (58571100,238873385899,0),
  (61367339,952310193062,1), (62208000,809109821899,1), (62888519,954896521037,0), (64419419,988492121537,1),
  (64759500,921095156899,1), (66970919,1044484789037,0), (67627019,442963561037,0), (69627600,724143170899,0),
  (71223300,126932489524,1), (71573339,98422013687,1), (71709419,532551829037,0), (72179100,836128505899,0),
  (72593939,120819080687,0), (74965500,291177647524,0), (75475800,313574714524,0), (76812419,644537164037,1),
  (79096500,780446908774,1), (79728419,246589277162,0), (80068500,515148317524,1), (81429300,574873829524,1),
  (82385100,206210996524,0), (83130300,649530719524,1), (84423179,134044015487,0), (84936600,318196331524,0),
  (85351439,400782418187,0), (85852019,380971679162,1), (87723000,851104322524,1), (89934419,470559947162,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_1 : {xs : List Point // Path 1077858849375 (38272500,66540398149,1) xs} :=
  ⟨arc8_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_1_ok : Path 1077858849375 (38272500,66540398149,1) arc8_1 := checkedArc8_1.property

private def arc8_2 : List Point := [
  (90274500,963089657524,1), (90454439,512767753187,1), (90955019,492957014162,1), (92485919,526552614662,1),
  (92591100,654152336524,0), (94405500,374500069399,1), (94536839,602356021187,1), (94672919,1036485836537,0),
  (95037419,582545282162,1), (95377500,109201478149,0), (99639839,714341356187,0), (99775919,70612322162,1),
  (100242479,481198553987,1), (100245600,990108341524,1), (100660439,736738423187,0), (102060000,710456074399,0),
  (103032000,445157483149,0), (103712519,772920351662,0), (106093800,579539885149,1), (107163000,934426744399,1),
  (107294339,882319358687,1), (107794919,862508619662,0), (107900100,248205497149,1), (108815519,884905686662,1),
  (109714500,1046412079399,0), (110346419,918501287162,0), (110448479,705169223987,1), (110686500,781113488149,1),
  (112047300,840839000149,1), (112397339,994304693687,1), (112533419,350575659662,0), (112897919,974493954662,0),
  (113003100,472176167149,1), (113417939,1016701760687,0), (115041179,805956025487,0), (115554600,584161502149,1),
  (115789500,1005084158149,0), (116299800,1027481225149,0), (117369000,304509235024,0), (117636419,462560994662,0),
  (118341000,39210643774,0), (118520939,50828246312,1), (119021519,31017507287,0), (119701800,98936155774,1),
  (120144179,917941360487,1), (120892500,151195978774,0), (123103919,120605775287,1), (125023500,640465240024,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_2 : {xs : List Point // Path 1077858849375 (89934419,470559947162,1) xs} :=
  ⟨arc8_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_2_ok : Path 1077858849375 (89934419,470559947162,1) arc8_2 := checkedArc8_2.property

private def arc8_3 : List Point := [
  (125655419,176598442787,0), (125995500,375166648774,1), (127842419,686531664662,1), (128206919,232591110287,0),
  (128308979,19259047112,0), (128312100,66229327774,1), (130013100,140886217774,1), (130126500,864435910024,0),
  (130350179,64053181112,0), (130393919,742524332162,0), (131098500,599137318774,0), (131608800,621534385774,0),
  (132901679,120045848612,1), (133650000,711122653774,0), (135360839,420379851812,0), (136201500,823107988774,1),
  (136381439,442776918812,0), (137667600,476842222774,1), (138518100,514170667774,1), (140332500,234518400649,0),
  (140599919,966495002162,1), (141304500,1047078658774,0), (143107679,344016518612,1), (145435500,458489070649,0),
  (147987000,570474405649,1), (148210679,456001853612,0), (148724100,962112007774,0), (149138939,722740256312,0),
  (149275019,79011222287,0), (151170419,736525117787,1), (151272479,523193054612,1), (151510500,417161149399,1),
  (153721919,792517785287,1), (153827100,108223828399,0), (154378019,190996557287,1), (154742519,814914852287,1),
  (156375479,635178389612,0), (158324339,924313859312,1), (159344939,946710926312,1), (161716500,865102489399,0),
  (164948519,1038885522287,1), (165628800,1036813336399,0), (166819500,11214310024,1), (168530339,70425679937,1),
  (169030919,50614940912,1), (169136100,780135838399,0), (170837100,854792728399,0), (171582419,106607608412,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_3 : {xs : List Point // Path 1077858849375 (125023500,640465240024,0) xs} :=
  ⟨arc8_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_3_ok : Path 1077858849375 (125023500,640465240024,0) arc8_3 := checkedArc8_3.property

private def arc8_4 : List Point := [
  (171922500,235184980024,1), (173502000,612468906274,0), (175834800,406895827024,1), (176277179,1071921196112,1),
  (177025500,459155650024,0), (177205439,260800749437,1), (177706019,240990010412,1), (178605000,836439576274,0),
  (179342100,150218329024,1), (180937800,630866497024,1), (181287839,350389017437,0), (181423919,784518832787,1),
  (181788419,330578278412,0), (182128500,683126320024,0), (182308439,372786084437,0), (182809019,352975345412,1),
  (183931679,162040349237,0), (184996019,862908567287,1), (186146100,448845889024,1), (186390839,462374352437,1),
  (187231500,907096990024,0), (193914000,430492736899,1), (194137679,386011019237,0), (194651100,822130339024,1),
  (196246800,224919657649,0), (196465500,542478071899,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_4 : {xs : List Point // Path 1077858849375 (171582419,106607608412,0) xs} :=
  ⟨arc8_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_4_ok : Path 1077858849375 (171582419,106607608412,0) arc8_4 := checkedArc8_4.property

private def cycle8 : Orbit := (1077858849375, 542478071899, (arc8_0 ++ (arc8_1 ++ (arc8_2 ++ (arc8_3 ++ arc8_4)))))

set_option maxRecDepth 4096 in
private lemma cycle8_ok : OrbitValid cycle8 :=
  ⟨by decide, by decide, (joinPath arc8_0_ok (joinPath arc8_1_ok (joinPath arc8_2_ok (joinPath arc8_3_ok arc8_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc9_0 : List Point := [
  (2818919,1702798697762,0), (4872420,445901377399,1), (9525600,451666548349,1), (13183560,2153479243624,1),
  (13660920,574995583024,0), (14782500,1884901081849,0), (15096359,870415850312,1), (16483619,360218959262,1),
  (16801139,1732474811537,1), (18763920,337026746149,1), (19885500,1646932244974,1), (25812659,1105585053812,1),
  (27199919,595388162762,0), (29241000,2827444318099,1), (30295739,232182392912,1), (32956859,1262364522812,1),
  (33777119,1304317547387,1), (34344119,752167631762,0), (34661639,2124423484037,1), (35040600,2495398912099,0),
  (38272500,2021327660599,0), (39106919,1934546127137,0), (41873760,384422020999,0), (42748020,2775507415774,0),
  (43869600,851836366474,0), (45060419,987336835262,1), (53595659,3152428121312,0), (56400419,2878644715262,0),
  (56967419,2326494799637,1), (61662060,1509563567374,1), (62139420,3164656454899,0), (67388760,2428154384749,0),
  (68263020,1585663231399,0), (69384600,2895568730224,1), (70065119,1536064976762,1), (70382639,2908320829037,0),
  (72491760,2190185547874,0), (73366020,1347694394524,0), (74487600,2657599893349,0), (81648000,1615380821224,1),
  (86538359,2438210540312,0), (87358619,2480163564887,0), (87925619,1928013649262,0), (101533500,1073007403099,0),
  (104398859,2830159212812,1), (105514920,2758709615524,1), (106636500,835038566224,1), (107163000,425536636849,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_0 : {xs : List Point // Path 3233576548125 (0,2189305663099,0) xs} :=
  ⟨arc9_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_0_ok : Path 3233576548125 (0,2189305663099,0) arc9_0 := checkedArc9_0.property

private def arc9_1 : List Point := [
  (107177159,1094697590687,1), (109981919,820914184637,1), (112266000,187567799974,1), (112760100,2489621890849,0),
  (116688600,1921474070224,0), (116741520,941747555149,0), (117863100,2251653053974,0), (123646619,2711910994262,0),
  (123964139,850590298412,0), (130552560,3147349091749,0), (134362919,2947080197762,1), (141824639,1242538970912,1),
  (142898159,1878594935687,0), (146269919,1052661614012,0), (146610000,587737618099,0), (150538500,19589797474,1),
  (150836159,615649213187,1), (155014020,773769552649,0), (155641500,3015197508724,0), (159685139,1634487643412,1),
  (160758659,2270543608187,0), (164130419,1444610286512,0), (170083919,497400994637,0), (173928060,2741402252374,1),
  (175840859,1164377354687,1), (176661119,1206330379262,0), (177228119,654180463637,1), (178619159,2662492280687,1),
  (179654760,426416521624,1), (181423919,2388708874637,1), (189985500,181790778724,1), (190682100,87714209599,1),
  (193701359,1556326027187,1), (193914000,2847219506224,1), (195785100,3083321920849,1), (199017000,2609250669349,0),
  (211561859,1948274699687,0), (212200560,2573424249874,0), (212949119,1438077808637,0), (213266639,2810333660912,1),
  (217144919,3172606219637,1), (217303560,2335455412999,1), (217780920,756971752399,0), (218902500,2066877251224,1),
  (223030260,20469682249,1), (226761239,1310041242287,0), (229007520,2173586240149,0), (229404420,2909578747399,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_1 : {xs : List Point // Path 3233576548125 (107163000,425536636849,0) xs} :=
  ⟨arc9_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_1_ok : Path 3233576548125 (107163000,425536636849,0) arc9_1 := checkedArc9_1.property

private def arc9_2 : List Point := [
  (230809619,1830026481137,0), (233361000,3009420487474,0), (235005419,330978344012,1), (235232100,11946353974,1),
  (240138659,2575392575687,1), (241525919,2065195684637,1), (242392500,2203303829974,0), (248987639,360654457787,0),
  (252865919,722927016512,0), (257999159,2967341248187,0), (261156420,351024913024,0), (272383020,1767639400774,1),
  (273010500,775490808724,0), (273504600,3077544899599,1), (275859659,125713372562,1), (277246919,2849093029637,1),
  (277882920,2265663071149,1), (284708639,1144551802787,0), (286194060,739664389249,0), (302251500,1413629463724,1),
  (307354500,1175660626849,0), (308051100,1081584057724,0), (312967919,399413826512,0), (316063739,36208056662,1),
  (318724859,1066390186562,1), (319545119,1108343211137,1), (320112119,556193295512,1), (324307919,2290721706512,1),
  (331168500,65139388099,1), (336271500,3060747099349,0), (336585359,1458338859062,1), (337972619,948141968012,0),
  (340399260,1014339530374,0), (342168419,2682670379012,0), (342395100,1481753875849,0), (342735419,2130520463387,0),
  (345627000,1007682624349,1), (347301659,1693508062562,1), (348688919,1183311171512,0), (349555500,439534803724,1),
  (350730000,769713787474,0), (355266119,1892240556137,1), (356150639,2712346492787,1), (360028919,3074619051512,1),
  (360595919,2522469135887,0), (372306359,2242236204062,1), (373422420,1582863598024,0), (374544000,2892769096849,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_2 : {xs : List Point // Path 3233576548125 (229404420,2909578747399,0) xs} :=
  ⟨arc9_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_2_ok : Path 3233576548125 (229404420,2909578747399,0) arc9_2 := checkedArc9_2.property

private def arc9_3 : List Point := [
  (377889419,232991175887,1), (378048060,2923378421749,0), (379647000,2654800259974,1), (384649020,2999478085774,0),
  (388877760,370423854124,1), (389752020,2761509248899,1), (390148920,263925208024,1), (390873600,837838199599,1),
  (391554119,2123987985512,0), (405366239,1995951419162,0), (408027359,3026133549062,1), (409414619,2515936658012,1),
  (413610419,1016888520887,0), (418743659,27726204437,0), (421900920,938947921774,0), (423022500,2248853420599,1),
  (423226739,2387900091662,0), (426708119,226458698012,0), (427150260,202445851624,1), (428024520,2593531246399,0),
  (428421420,95947205524,0), (429146100,669860197099,0), (431470919,1408837193387,1), (432037919,856687277762,0),
  (433127520,2355562409524,1), (434249100,431891360224,1), (436604159,419674876937,0), (437481000,3191396656849,1),
  (437991419,3143054534012,1), (438177600,3097320087724,1), (441087239,2779848764162,1), (445135619,66257454887,0),
  (446526659,2074569271937,0), (448537500,1059009236224,1), (449331419,1800785865887,0), (449898419,1248635950262,0),
  (462996000,2001552472474,0), (467758919,1640584622762,1), (470525760,3030075560374,0), (472027500,1195435814974,1),
  (472521600,263913357724,1), (476503020,1949615570149,1), (476808239,330169561037,0), (485052419,2584683210887,1),
  (490791420,2576733446149,0), (496040760,1840231375999,0), (497329859,1752300363437,0), (498150119,1794253388012,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_3 : {xs : List Point // Path 3233576548125 (374544000,2892769096849,0) xs} :=
  ⟨arc9_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_3_ok : Path 3233576548125 (374544000,2892769096849,0) arc9_3 := checkedArc9_3.property

private def arc9_4 : List Point := [
  (498717119,1242103472387,0), (503139600,2069676884599,0), (506371500,1595605633099,0), (507517920,1257795056149,1),
  (510300000,1027457812474,0), (512529239,1114066906037,0), (515190359,2144249035937,1), (521340419,2816430640262,0),
  (525906659,2379418239437,0), (527293919,1869221348387,0), (534755639,164680121537,0), (535288500,247115557474,1),
  (535829159,800736086312,1), (544519260,1196315699749,0), (545154419,2261170020887,0), (545393520,353824546399,1),
  (546515100,1663730045224,0), (550443600,1095582224599,1), (550893420,851848216774,0), (552616139,556628794037,0),
  (557061419,366751437137,1), (563014919,2653118693387,1), (569592119,128471529887,1), (570476639,948577466537,1),
  (574921919,758700109637,1), (575262000,3233391157474,1), (582791760,1028337697249,0), (584293500,2427274499974,1),
  (586632359,478467177812,0), (587894760,790368860374,0), (588769020,3181454255149,0), (589396500,2189305663099,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_4 : {xs : List Point // Path 3233576548125 (498150119,1794253388012,1) xs} :=
  ⟨arc9_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_4_ok : Path 3233576548125 (498150119,1794253388012,1) arc9_4 := checkedArc9_4.property

private def cycle9 : Orbit := (3233576548125, 2189305663099, (arc9_0 ++ (arc9_1 ++ (arc9_2 ++ (arc9_3 ++ arc9_4)))))

set_option maxRecDepth 4096 in
private lemma cycle9_ok : OrbitValid cycle9 :=
  ⟨by decide, by decide, (joinPath arc9_0_ok (joinPath arc9_1_ok (joinPath arc9_2_ok (joinPath arc9_3_ok arc9_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc10_0 : List Point := [
  (4536000,2945126365651,0), (8266860,3103647828751,1), (14401919,2962852501613,1), (15479100,923479998526,1),
  (16443000,2487852914401,0), (17860500,2125455927526,1), (18442620,407269080226,1), (19504919,1017107305988,1),
  (20015100,1057240259776,1), (20679419,1313512934738,1), (21870119,1614006916988,0), (26127360,2417737651876,1),
  (26380620,2258137811476,1), (33339600,237569821651,1), (33453119,1303603121363,1), (35721000,1439545750651,0),
  (36303120,2954935451476,0), (37875600,371330082901,0), (39066419,2720217609113,1), (39875220,1524322796851,0),
  (44169419,774472413488,1), (44781660,3210344967376,1), (46981739,837495271463,0), (47037359,1282675491563,0),
  (52084739,2125326623963,0), (53557859,2928237775313,1), (53581500,753635573776,0), (55736100,2918996454151,1),
  (57735720,838412619976,1), (58660859,982492579688,0), (62346359,1912593000938,1), (63763859,2270323932188,0),
  (69157919,613604590988,0), (71442000,67725396901,1), (75451619,2201929925738,0), (75596220,152502443101,1),
  (78189419,2892861667238,1), (87034619,1891526130113,0), (92137619,3179357482613,1), (92647919,74564069738,0),
  (93838500,2749152029401,1), (95460239,137586927713,1), (97750919,1362395422238,0), (102853919,2650226774738,0),
  (105721859,3158429852813,1), (105745500,2291878578151,0), (111699000,2063241852526,1), (111732059,1441632453188,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_0 : {xs : List Point // Path 3233576548125 (0,2811366104401,0) xs} :=
  ⟨arc10_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_0_ok : Path 3233576548125 (0,2811366104401,0) arc10_0 := checkedArc10_0.property

private def arc10_1 : List Point := [
  (122739419,1201527599738,1), (123129839,653341609463,1), (123606000,1605968401276,0), (125023500,1243571414401,1),
  (125605620,2758961115226,0), (128232839,1941172961963,0), (129177720,1328348460601,0), (132945419,543613756613,0),
  (133290360,1535853138751,1), (138048419,1831445109113,1), (140502600,2589261856651,0), (140616119,2479449138863,0),
  (141466500,920058224401,1), (143466120,2073050938351,0), (145038600,2723022117901,0), (147038220,642438283726,1),
  (151150860,849942961876,0), (151332419,1950318430988,1), (154144739,2013341288963,1), (159247739,67596093338,0),
  (160210559,741724109438,1), (160744500,3105327608776,0), (164406359,1800607665938,1), (164898720,3190104654976,0),
  (165280500,5511321901,0), (165313559,2029555461938,0), (169805160,1642550277376,0), (170416559,83810266313,1),
  (170926859,212593401563,0), (176029859,1500424754063,1), (181423919,3077281960988,0), (183141000,2553177693151,1),
  (186526919,1131536765363,1), (186917339,583350775088,1), (187665660,956640100501,1), (194197619,3067372147613,1),
  (198620100,665291587276,1), (199300619,1121626951988,0), (201001500,1867267516276,0), (204403619,2409458304488,1),
  (204732360,2025788979376,1), (209506619,463713108863,1), (210016919,592496244113,1), (212908500,1409994065026,1),
  (218862000,1181357339401,1), (218895059,2617478470688,0), (222846120,1180278962101,1), (223035239,3231181807088,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_1 : {xs : List Point // Path 3233576548125 (111732059,1441632453188,1) xs} :=
  ⟨arc10_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_1_ok : Path 3233576548125 (111732059,1441632453188,1) arc10_1 := checkedArc10_1.property

private def arc10_2 : List Point := [
  (223998059,671733275063,1), (228138239,1285436611463,0), (229611359,2088347762813,0), (232186500,361686901276,0),
  (240453360,653968625626,1), (240498839,1171273783838,1), (245211419,3007291126613,1), (248629500,38173711276,1),
  (249139919,765140302238,0), (250314419,1061545930988,1), (252201600,1841137604776,1), (255417419,2349377283488,0),
  (257985119,2997381313238,0), (258313860,3201634996876,1), (258567120,3042035156476,0), (259159619,60210393863,0),
  (260520419,403632087863,0), (263088119,1051636117613,1), (265526100,1021467166651,1), (267907500,2223443095651,1),
  (268191119,2339467470113,1), (268489620,505256248351,1), (272443500,2357203356901,1), (276616739,585528267713,0),
  (276968160,760665764251,1), (277579559,1259656283813,0), (282682559,2547487636313,1), (283386600,335556989776,1),
  (287785559,601742440688,1), (290304000,1671293180026,1), (303895919,1649468939738,1), (305783100,3016983622276,0),
  (309389339,2389114301963,1), (311895360,1143904466251,1), (314101919,991555096613,0), (316669619,1639559126363,0),
  (317844119,1935964755113,0), (322947119,3223796107613,0), (325643220,250489611226,1), (329755860,457994289376,1),
  (330009120,298394448976,0), (336264059,3135410645063,0), (337932000,3075775923151,1), (339349500,2713378936276,1),
  (339931620,995192088976,0), (340404239,515537433338,0), (341367059,1189665449438,0), (341504100,1645163268526,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_2 : {xs : List Point // Path 3233576548125 (223035239,3231181807088,0) xs} :=
  ⟨arc10_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_2_ok : Path 3233576548125 (223035239,3231181807088,0) arc10_2 := checkedArc10_2.property

private def arc10_3 : List Point := [
  (343503720,2798155982476,0), (346470059,2477496801938,1), (347616360,3005660660626,0), (352764839,401374605713,1),
  (357867839,1689205958213,0), (359364600,959253091651,0), (361364220,2112245805601,1), (367683419,1579478105363,0),
  (371425619,2523887763863,0), (379266419,1269074309738,1), (379606500,1475318843776,0), (383590620,1474240466476,1),
  (384131160,3112357799251,0), (385560119,2857399644488,1), (391513500,1018045392526,0), (392931000,655648405651,0),
  (393985739,1103460442088,1), (397467000,789408666901,0), (401991660,2426447622376,0), (409374000,332135215651,0),
  (411373620,1485127929601,1), (411449339,2277128966963,1), (421264919,2167401114113,1), (429234120,799217752726,0),
  (432847919,1856997318488,1), (437172120,2650086483976,0), (437950919,3144828670988,1), (439141619,211746105113,1),
  (446512500,1831494423151,1), (447094620,113307575851,1), (450666720,1916271469351,1), (452409419,326531073488,0),
  (453633059,419766271313,1), (457512419,1614362425988,0), (458736059,1707597623813,0), (464373000,1145584246276,1),
  (466527600,77368578526,1), (468527220,1230361292476,0), (468909000,1279344507526,0), (472639860,1437865970626,1),
  (473433660,2916383463001,0), (477106859,3110213944688,1), (479852100,2491274688526,0), (480816000,822071056276,1),
  (486387720,544451115601,0), (486429419,2444920327238,1), (491532419,499175131613,0), (496635419,1787006484113,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_3 : {xs : List Point // Path 3233576548125 (341504100,1645163268526,1) xs} :=
  ⟨arc10_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_3_ok : Path 3233576548125 (341504100,1645163268526,1) arc10_3 := checkedArc10_3.property

private def arc10_4 : List Point := [
  (498676500,136160879401,1), (499000619,2383906095113,1), (500094000,3007340440651,1), (504103619,438160899488,1),
  (505990919,914454082238,1), (516196919,256540239113,1), (516537000,2683827250651,0), (519064859,764743317188,0),
  (520109100,1253214596026,1), (524112239,1607394449588,0), (525585359,2410305600938,0), (526474620,2454112147726,0),
  (529270859,106829474063,0), (533433600,433544157901,1), (537969600,567304419151,1), (544081860,1927801811251,1),
  (550216919,2374929492863,0), (555319919,429184297238,0), (555830100,3114970790401,0), (557829720,1034386956226,1),
  (561942360,1241891634376,0), (564675419,2790208443488,1), (571536000,263699733151,1), (573690600,2429060613526,1),
  (575690220,348476779351,1), (577693739,2195317458338,1), (580596660,2034498949876,0), (582796739,249572262713,1),
  (582852359,694752482813,0), (587015100,1609390175401,1), (589372859,2340314766563,1), (589396500,2811366104401,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_4 : {xs : List Point // Path 3233576548125 (496635419,1787006484113,0) xs} :=
  ⟨arc10_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_4_ok : Path 3233576548125 (496635419,1787006484113,0) arc10_4 := checkedArc10_4.property

private def cycle10 : Orbit := (3233576548125, 2811366104401, (arc10_0 ++ (arc10_1 ++ (arc10_2 ++ (arc10_3 ++ arc10_4)))))

set_option maxRecDepth 4096 in
private lemma cycle10_ok : OrbitValid cycle10 :=
  ⟨by decide, by decide, (joinPath arc10_0_ok (joinPath arc10_1_ok (joinPath arc10_2_ok (joinPath arc10_3_ok arc10_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc11_0 : List Point := [
  (1841400,12714840806153,1), (2818919,4395579009064,0), (3145500,9180459205403,0), (3353400,8617007066153,0),
  (3996000,6875427726653,0), (4976039,10502519523739,1), (7071419,12645165354064,1), (8375519,10877974553689,1),
  (9042419,632812501564,1), (9355500,6362235672278,0), (9398639,4509437678989,0), (11650500,142309459778,0),
  (12174419,5730070917814,0), (12501000,11849443022903,1), (14501639,11606508284614,0), (16030019,505332899314,1),
  (17037000,13568106844778,1), (17277419,12827141523439,1), (19305000,7421356234778,1), (20155500,5116324756028,0),
  (21006000,2811293277278,1), (21799919,11369406494689,0), (22366919,10601062668439,1), (26222519,5376324649939,1),
  (26236019,687309068689,1), (26365500,2298101222903,0), (26759279,8385536505589,1), (29511000,7785308573528,0),
  (30475019,13625910994939,0), (31155419,12703898403439,1), (31511639,2568358538989,1), (32192039,1646345947489,1),
  (34287419,3788991777814,1), (34870500,7272116519153,1), (34897500,7198940916653,1), (35578019,6710816558689,0),
  (36598500,2588877959153,1), (36614639,9665429144614,0), (37664579,12290610303214,0), (39376919,1562912922814,1),
  (40681019,13807887164314,0), (43246019,5661324364939,1), (43375500,12246131815403,0), (43402500,12172956212903,0),
  (43769279,13359551801839,1), (44226000,9941100336653,1), (44479919,8659983528439,1), (45103500,7562893255403,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_0 : {xs : List Point // Path 14012165041875 (0,3693251854778,0) xs} :=
  ⟨arc11_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_0_ok : Path 14012165041875 (0,3693251854778,0) arc11_0 := checkedArc11_0.property

private def arc11_1 : List Point := [
  (48335519,3435245509939,1), (51907500,3134806467278,1), (52758000,829774988528,0), (53581500,12610084154153,0),
  (54459000,10231877072903,0), (57045539,662326661239,0), (57691019,4769737418689,0), (58227779,7778949274339,0),
  (60385500,8181997366028,0), (60412500,8108821763528,0), (61236000,5876965887278,1), (61503419,8944983243439,1),
  (62113500,3498758806028,1), (62148539,7759397266864,0), (63660539,1039758716239,1), (64880579,3434436726964,1),
  (65882279,11418472661839,0), (66401039,1996818569989,1), (66592919,6718904388439,0), (68083139,9058841913364,0),
  (69768000,10777805581028,0), (69983579,10531507332589,1), (70591500,8545949704778,1), (70618500,8472774102278,1),
  (74236079,4768928635714,1), (75381419,8821740123439,0), (78246000,1812831437903,1), (78273000,1739655835403,1),
  (78513419,13918998539689,0), (79123500,13446789398528,1), (79804019,2828658278689,1), (79817519,12151807739314,0),
  (79974000,11141757919778,0), (80484419,1906645687189,1), (80824500,8836726441028,1), (80840639,5783270864614,0),
  (84483000,12933597344153,1), (85773539,13110844618114,0), (86993579,1493357586964,0), (87601500,4481815255403,0),
  (88479000,2103608174153,0), (88514039,55739429989,0), (88705919,4777825248439,0), (88719419,88809667189,0),
  (89329500,13810741737278,1), (90820800,5098287611903,0), (93098279,2562299085589,1), (93838500,1590416119778,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_1 : {xs : List Point // Path 14012165041875 (45103500,7562893255403,1) xs} :=
  ⟨arc11_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_1_ok : Path 14012165041875 (45103500,7562893255403,1) arc11_1 := checkedArc11_1.property

private def arc11_2 : List Point := [
  (96106500,9455830551653,0), (96133500,9382654949153,1), (96349079,2827849495714,1), (97350779,10811885430589,0),
  (97494419,6880660983439,0), (98531039,9835273569364,1), (101917019,887579138689,0), (102343500,6564431416028,0),
  (102453779,3896790994339,0), (102597419,13977731589064,0), (102953639,3842191724614,0), (103164419,13209387762814,0),
  (103712400,2854428369278,1), (103788000,2649536682278,1), (104638500,344505203528,0), (105729419,5062824963439,0),
  (106339500,9746607287903,0), (107020019,7984649744314,1), (107830800,1034153162528,0), (110627039,12126825331864,0),
  (110818919,2836746108439,0), (110832419,12159895569064,1), (111894300,4033390028153,1), (112123019,1069555308064,0),
  (112217400,7828443665528,1), (112309139,5176683633364,1), (113595300,13435492112528,1), (113967000,3086664623528,0),
  (114844500,708457542278,1), (115211279,621219945589,1), (115921919,9933816714064,1), (116335800,6008168458778,0),
  (117412139,12273754238989,1), (118940519,1172578853689,0), (119463779,8870806290589,1), (120060900,583096181153,1),
  (120399300,9007405324403,0), (121648500,10292535796028,1), (124840800,10982183755028,0), (125691300,8677152276278,0),
  (127008000,9779343741653,1), (127715400,7862142956153,1), (128709000,5169280784153,0), (128904300,13981420620653,0),
  (129133019,6043570604314,0), (129669779,9052782459964,0), (129813419,5121558012814,0), (129999539,9228686338114,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_2 : {xs : List Point // Path 14012165041875 (93838500,1590416119778,1) xs} :=
  ⟨arc11_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_2_ok : Path 14012165041875 (93838500,1590416119778,1) arc11_2 := checkedArc11_2.property

private def arc11_3 : List Point := [
  (130605300,9371357663153,0), (134422139,3235604493364,1), (135102539,2313591901864,1), (136220400,12836158252403,0),
  (137070900,10531126773653,0), (137324279,12692305847464,1), (137409300,4943270875028,0), (138034919,7992737574064,0),
  (138259800,2638239396278,1), (138582900,6433293033653,0), (139433400,4128261554903,0), (142300919,11553308337814,1),
  (143551800,2307986348153,1), (144868500,3410177813528,0), (145678079,6042761821339,1), (146426400,13200110591153,0),
  (146679779,14632714339,0), (146764800,7612254692528,0), (147615300,5307223213778,0), (147938400,9102276851153,0),
  (148465800,3002191735028,1), (151926419,3180478872814,0), (154080900,6466992324278,0), (154224000,6079161631028,0),
  (154419300,879136425653,1), (154853039,8244667051864,1), (154931400,4161960845528,1), (155058419,8277737289064,0),
  (155269800,12586269988778,0), (155592900,2369158584278,0), (156120300,10281238510028,0), (156349019,11199562069939,1),
  (156535139,1294525353364,0), (156970800,7976207031278,1), (157293900,11771260668653,0), (157821300,5671175552528,0),
  (160147919,6051658434064,1), (160161419,1362642852814,0), (161638139,8391595958989,1), (163774800,3548120243153,1),
  (164625300,1243088764403,1), (164740500,5601594541028,1), (165798900,2733110923028,1), (168936419,8154494169064,1),
  (172602900,12317189176778,0), (173359019,2161412324314,0), (173372519,11484561784939,1), (173453400,10012157698028,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_3 : {xs : List Point // Path 14012165041875 (129999539,9228686338114,0) xs} :=
  ⟨arc11_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_3_ok : Path 14012165041875 (129999539,9228686338114,0) arc11_3 := checkedArc11_3.property

private def arc11_4 : List Point := [
  (173895779,5170624179964,1), (173980800,3912072581903,1), (174225539,5346528058114,1), (174303900,7707126219278,1),
  (178462019,9258482929939,0), (178648139,13365611255239,0), (179328539,12443598663739,1), (180589500,4684010999153,0),
  (180784800,13496150835653,0), (181423919,574079452189,1), (181635300,11191119356903,0), (181750500,1537460091653,0),
  (182069039,13400658517489,0), (182260919,4110579294064,1), (182601000,13244593654778,0), (183336300,6581056399403,1),
  (183394919,2573891641564,0), (183751139,6450516818989,0), (186526919,7671150057814,0), (186927300,10860866308778,1),
  (187960500,12731401600403,1), (189904079,2160603541339,0), (190140300,2152969611278,1), (190382519,2446412039314,1),
  (190463400,5948023248653,1), (191106000,4206443909153,0), (191616419,5445071202814,1), (196152419,13310485634689,0),
  (196465500,3693251854778,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_4 : {xs : List Point // Path 14012165041875 (173453400,10012157698028,1) xs} :=
  ⟨arc11_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_4_ok : Path 14012165041875 (173453400,10012157698028,1) arc11_4 := checkedArc11_4.property

private def cycle11 : Orbit := (14012165041875, 3693251854778, (arc11_0 ++ (arc11_1 ++ (arc11_2 ++ (arc11_3 ++ arc11_4)))))

set_option maxRecDepth 4096 in
private lemma cycle11_ok : OrbitValid cycle11 :=
  ⟨by decide, by decide, (joinPath arc11_0_ok (joinPath arc11_1_ok (joinPath arc11_2_ok (joinPath arc11_3_ok arc11_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc12_0 : List Point := [
  (780419,9134459723087,0), (837000,9862208708749,0), (1347419,8750287809962,0), (1653419,6096388436837,1),
  (1971000,8325521056249,1), (3790080,12888802979449,1), (4519919,4932639600587,0), (4803419,11746636164962,1),
  (5103000,11421041609374,1), (5599919,12875080982462,0), (6511680,9200752613449,1), (9252180,10157812467199,0),
  (10192500,11196700617499,1), (11080919,4490697474962,1), (14728500,5049950007499,0), (15238919,6344158459337,1),
  (16089419,12773983110587,0), (16259400,2975421676624,0), (16272900,10296833274124,0), (16962419,9735911824337,1),
  (17860500,8145470560624,0), (18411419,2526510249962,1), (19269180,5925181564699,0), (20058419,10084779718712,0),
  (20364419,7430880345587,1), (20800080,3850653233824,1), (20908919,2502439328087,1), (21695040,13358307915349,1),
  (22113000,2382891863749,1), (22663919,6651303422462,0), (24084000,6384441916249,1), (24931919,5114615769962,0),
  (25903080,10947723839449,1), (25947540,7595729218474,1), (26578919,12672885238712,0), (27216000,9479962469374,0),
  (27429419,5090544848087,0), (31050540,680634782224,0), (31365180,8216733327199,1), (32319000,2564868033124,1),
  (33949919,7678650368087,0), (34161419,2753418806837,1), (34822919,4640579081837,1), (34981740,24172600849,0),
  (35673419,11070403733087,0), (36841500,3108870867499,0), (37408500,2340527041249,0), (37689419,3476830245587,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_0 : {xs : List Point // Path 14012165041875 (0,4323971003749,0) xs} :=
  ⟨arc12_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_0_ok : Path 14012165041875 (0,4323971003749,0) arc12_0 := checkedArc12_0.property

private def arc12_1 : List Point := [
  (38372400,1034342536624,1), (39052919,4221103149962,1), (39619919,3836931236837,0), (41037419,9882583974962,0),
  (42792419,19283027462,0), (43475400,8131413142249,1), (43808040,11417228775349,1), (45951419,1882372380587,1),
  (46197000,4443362776249,0), (48016080,9006644699449,1), (48060540,5654650078474,0), (48578400,1216318705999,1),
  (49329000,7538883329374,0), (50131919,8280102469337,1), (50737680,5318594333449,0), (52660919,9013142276837,1),
  (53119080,2091550263199,0), (54078419,1046629973087,1), (54384419,12404895641837,0), (54418500,7314542337499,1),
  (54573419,2935394976212,0), (55395900,13329769430374,0), (55840680,12415664939074,0), (57250919,11241146805587,0),
  (58101419,3658806414962,0), (58266540,5836626247849,1), (59521500,399447901249,1), (60598919,3634735493087,1),
  (63811919,10799204679962,0), (64662419,3216864289337,0), (65588400,6190334002249,0), (65921040,9476149635349,1),
  (68914919,7341657461837,1), (70129080,7065565559449,0), (71142419,8835017454962,0), (72222419,2765293794962,1),
  (73639919,8810946533087,1), (73945919,6157047159962,1), (75232080,150471123199,1), (75276540,10810641544099,0),
  (75591180,4334575047199,1), (76545000,12694874794999,1), (76812419,4993298323712,1), (79207740,10154179362724,0),
  (81634500,12470533803124,1), (83373419,4551356198087,0), (87531419,6404817182462,0), (87553919,10949086286837,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_1 : {xs : List Point // Path 14012165041875 (37689419,3476830245587,0) xs} :=
  ⟨arc12_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_1_ok : Path 14012165041875 (37689419,3476830245587,0) arc12_1 := checkedArc12_1.property

private def arc12_2 : List Point := [
  (87742919,1479585621212,1), (88404419,3366745896212,0), (89853419,10169509363712,1), (90423000,561204496249,1),
  (90703919,2587168973087,1), (92350919,10145438441837,1), (92656919,7491539068712,0), (92804400,11346325467874,1),
  (93555000,3656725049374,0), (94963680,1436436053449,1), (95526000,7658275101874,1), (96373919,12757614883712,0),
  (98020919,6303719310587,0), (100066680,8533506659074,1), (101989919,3614515918712,1), (102492540,1954467967849,0),
  (102807180,9490566512824,0), (102934919,12315672758087,0), (103747500,10529454663124,1), (103761000,3838701218749,1),
  (105391919,1309484439962,1), (106242419,7739309091212,0), (106700580,13556048933824,1), (107115419,4701237804962,1),
  (109814400,2308175722249,0), (109827900,9629587319749,0), (110494919,11864102263712,0), (112536000,12632290398124,1),
  (113329919,9943242698087,1), (114917400,9405246327874,1), (117393419,9525371494337,0), (117639000,5717195961874,0),
  (118206000,4948852135624,1), (119458080,10280477885074,1), (120700919,4949007827462,0), (120771000,8812716514999,0),
  (121551419,11378832478712,1), (122179680,6592427519074,1), (122424419,8340761192462,0), (123433740,6272021082724,1),
  (124953419,9073800999962,0), (125164919,4148569438712,0), (125520419,8689629086837,1), (125826419,6035729713712,0),
  (125860500,8588375523124,0), (125874000,1897622078749,1), (126370919,1107288696212,0), (126676919,12465554364962,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_2 : {xs : List Point // Path 14012165041875 (87553919,10949086286837,1) xs} :=
  ⟨arc12_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_2_ok : Path 14012165041875 (87553919,10949086286837,1) arc12_2 := checkedArc12_2.property

private def arc12_3 : List Point := [
  (126837900,591437574124,1), (128976419,11685977441837,1), (130963500,1673281086874,0), (132040919,11277734606837,0),
  (136954919,3277523012462,0), (139623419,1358268174962,0), (140262419,12713324387462,1), (141135419,9675253101212,1),
  (141296400,9023000088499,1), (141571080,8339398745074,1), (143664419,10408292908712,1), (144514919,2825952518087,1),
  (144855000,10873187427499,1), (145081919,2441780604962,0), (147687419,13020469350587,0), (148254419,12636297437462,1),
  (148950900,12662523475999,1), (149104919,5053957046837,0), (149395680,11748418984699,1), (150649740,11428012548349,0),
  (150751919,12612226515587,0), (150926580,9673890653824,1), (151821540,5169380293474,0), (153076500,13744366988749,0),
  (155593919,6884951837462,0), (155752740,4512918112099,0), (156029580,2758796217574,0), (156444419,13314776488712,0),
  (157342500,1291034847499,1), (158973419,35651254337,1), (159143400,5523088047874,1), (159156900,12844499645374,1),
  (159184919,9122584734962,0), (159823919,6465475905587,0), (159846419,11009745009962,1), (160005240,12762504457099,0),
  (162712919,9845996173712,0), (163395900,13772674392874,0), (163563419,2263655783087,0), (166968000,8932108287499,1),
  (167815919,6388448955587,1), (168498900,6857579956624,1), (168831540,10143395589724,0), (170100000,12027628840624,0),
  (172762740,9486933408349,0), (173039580,7732811513824,1), (173431919,11257515032462,1), (173601900,13954650562249,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_3 : {xs : List Point // Path 14012165041875 (126676919,12465554364962,0) xs} :=
  ⟨arc12_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_3_ok : Path 14012165041875 (126676919,12465554364962,0) arc12_3 := checkedArc12_3.property

private def arc12_4 : List Point := [
  (174249180,10764399698449,0), (174282419,3675174641837,1), (174376919,5946506829962,0), (175155419,637103355587,0),
  (175189500,11803287848749,0), (175203000,5112534404374,0), (175227419,12376331481212,0), (176166900,3806349899749,1),
  (176833919,8952483553712,1), (177895919,10457076643712,0), (178557419,12344236918712,1), (179101919,7415795901212,1),
  (179352180,3849305262199,0), (180864180,11141831753449,0), (181256400,3582008907874,1), (181423919,11180488082462,1),
  (182118240,10821425317099,0), (182274419,3598147691837,1), (183290040,4562793062224,0), (183604680,12098891607199,0),
  (183978000,13906123583749,0), (189685919,9586030217462,1), (190611900,4916500816624,0), (190944540,8202316449724,1),
  (193938419,13710823389962,0), (194716919,8401419915587,1), (195152580,5791732373824,1), (196395419,2704635071837,1),
  (196465500,4323971003749,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_4 : {xs : List Point // Path 14012165041875 (173601900,13954650562249,1) xs} :=
  ⟨arc12_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_4_ok : Path 14012165041875 (173601900,13954650562249,1) arc12_4 := checkedArc12_4.property

private def cycle12 : Orbit := (14012165041875, 4323971003749, (arc12_0 ++ (arc12_1 ++ (arc12_2 ++ (arc12_3 ++ arc12_4)))))

set_option maxRecDepth 4096 in
private lemma cycle12_ok : OrbitValid cycle12 :=
  ⟨by decide, by decide, (joinPath arc12_0_ok (joinPath arc12_1_ok (joinPath arc12_2_ok (joinPath arc12_3_ok arc12_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc13_0 : List Point := [
  (1433700,15681682997212,0), (1530900,3482347223587,1), (1603919,21427544578556,1), (12456180,14436965998687,0),
  (14157299,16164793760231,1), (14555819,16798417450931,0), (17219099,6884009122106,1), (18944399,19469827617356,0),
  (20485019,18843482973431,0), (24567419,14876402481056,1), (27629219,5595617842931,1), (33582600,22560382199587,1),
  (34253399,23509698577481,0), (36741600,17021374225087,0), (39803400,23681702024212,0), (40182599,332867024606,0),
  (40581119,966490715306,0), (43244399,16273979461856,1), (47666880,2754095924812,0), (49197780,18695208362062,1),
  (50728680,9414423723937,0), (52974000,22705963135087,0), (54504900,13425178496962,1), (58553399,20313850421981,1),
  (63340499,23618884279106,0), (63544619,19637245693181,1), (66606419,10356461055056,1), (68793300,10877512125712,1),
  (70324200,1596727487587,1), (71855100,17537839924837,0), (71952300,5338504151212,0), (85939380,22953450725437,0),
  (88077780,6787034459437,1), (88184700,11023093061212,1), (89608680,22728146896687,0), (89715600,1742308423087,0),
  (90906419,7160612899556,0), (94988819,3193532407181,0), (104004000,24416539127212,1), (110603999,13871894026106,1),
  (111002519,14505517716806,1), (116931719,16550583239306,1), (123395400,24562120062712,0), (128595600,15056031595837,0),
  (130700099,21216798843356,0), (133966019,7954375619306,1), (136629299,23261864365856,1), (155000099,18020950687856,1)
]

set_option maxRecDepth 4096 in
private def checkedArc13_0 : {xs : List Point // Path 25221897075375 (0,12763131861712,0) xs} :=
  ⟨arc13_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_0_ok : Path 25221897075375 (0,12763131861712,0) arc13_0 := checkedArc13_0.property

private def arc13_1 : List Point := [
  (158266019,4758527463806,1), (159213600,5993618360962,0), (162275400,12653946160087,1), (162348419,791446971431,0),
  (163806300,3373161521962,1), (165410219,16732559408681,0), (173200680,23608564935187,0), (174731580,14327780297062,1),
  (177963599,11469808590356,1), (181025399,2189023952231,1), (184291319,14148497803556,1), (192178980,6241105951312,1),
  (192796200,15790868698837,0), (195858000,22451196497962,1), (195955200,10251860724337,1), (197486100,971076086212,0),
  (199017000,16912188523462,0), (199600319,18188368763681,0), (200547900,7631403885337,1), (203988899,20859778930106,0),
  (205349580,5265367062187,0), (206880480,21206479499437,1), (207449219,12212617982681,0), (208411380,11925694861312,1),
  (208775999,24164812787231,0), (209942280,2644910223187,0), (213718500,6655664996212,1), (214399019,19571387650931,0),
  (217460819,10290603012806,1), (229537800,20049111062212,1), (231068700,10768326424087,1), (232696800,14510103087712,1),
  (233075999,20968964631731,0), (242091180,9523609425562,0), (245867400,13534364198587,1), (247291380,17520958687,0),
  (247398300,4253579560462,0), (248929200,20194691997712,1), (251650919,11746412367806,1), (253376219,24332230863056,0),
  (254712719,2465627729681,0), (258795119,23720444312681,0), (263217600,17647025626462,1), (271747019,19091317185056,0),
  (274410299,9176908856231,1), (276135599,21762727351481,1), (277676219,21136382707556,1), (278832780,13781851788937,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_1 : {xs : List Point // Path 25221897075375 (155000099,18020950687856,1) xs} :=
  ⟨arc13_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_1_ok : Path 25221897075375 (155000099,18020950687856,1) arc13_1 := checkedArc13_1.property

private def arc13_2 : List Point := [
  (279197399,12481942713356,1), (280738019,11855598069431,1), (280971180,22837332598312,0), (281078100,1851494124712,0),
  (282609000,17792606561962,1), (297373799,2625766758731,0), (297772319,3259390449431,1), (300834119,19200502886681,1),
  (310845719,17278487916806,1), (319243680,17814790323562,1), (319958100,15165217297462,1), (320774580,8534005685437,0),
  (322072319,63542293931,1), (323593499,16630999375106,0), (323797619,12649360789181,1), (326154719,21318358876931,1),
  (326859419,3368576151056,0), (333945180,7558266796312,0), (348097619,9453512633681,0), (349822919,22039331128931,1),
  (351499500,3707651052337,1), (352180019,5486432141306,0), (352884719,12758546490806,0), (352923480,15412704887812,0),
  (353540700,24962467635337,0), (353637900,12763131861712,0)
]

set_option maxRecDepth 4096 in
private def checkedArc13_2 : {xs : List Point // Path 25221897075375 (278832780,13781851788937,0) xs} :=
  ⟨arc13_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc13_2_ok : Path 25221897075375 (278832780,13781851788937,0) arc13_2 := checkedArc13_2.property

private def cycle13 : Orbit := (25221897075375, 12763131861712, (arc13_0 ++ (arc13_1 ++ arc13_2)))

set_option maxRecDepth 4096 in
private lemma cycle13_ok : OrbitValid cycle13 :=
  ⟨by decide, by decide, (joinPath arc13_0_ok (joinPath arc13_1_ok arc13_2_ok rfl) rfl), by decide +kernel⟩

private def cycle14 : Orbit := (25221897075375, 19930705234672, [
  (1530900,10649920596547,0), (14730779,16969371063761,0), (36741600,24188947598047,1), (40756079,1137444328136,0),
  (63719579,19808199306011,1), (71952300,12506077524172,1), (78076019,8799854233286,1), (92806679,19917385007636,0),
  (111993840,22541456677972,0), (127064700,6282492531547,1), (128595600,22223604968797,0), (133188419,18299010274661,1),
  (148735440,1577801965972,1), (159213600,13161191733922,0), (163228079,8234514933761,1), (174522719,6506954499161,0),
  (177584519,22448066936411,0), (179353440,17737285806472,0), (189253379,17624485273511,0), (197486100,8138649459172,1),
  (199017000,24079761896422,1), (200548019,15896924838911,1), (226573319,64998103286,0), (232696800,21677676460672,0),
  (253551179,24503184475886,1), (256612979,15222399837761,0), (267907619,13494839403161,1), (269676540,25052727815347,1),
  (271207440,15771943177222,1), (271921979,19262270797886,1), (287809200,15454091468047,0), (296994719,13604025104786,1),
  (297947279,3430344062261,1), (301009079,19371456499511,0), (304887240,13369857741472,0), (321489000,13052006032297,0),
  (323019900,3771221394172,1), (323972579,12820314402011,0), (338567040,10967772305722,1), (340097940,1686987667597,1),
  (353059679,12929500103636,1), (353637900,19930705234672,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle14 : {o : Orbit // OrbitValid o} :=
  ⟨cycle14, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle14_ok : OrbitValid cycle14 := checkedCycle14.property


private def arc15_0 : List Point := [
  (6334319,1468421429591,0), (33244139,10419222613916,0), (47668619,14898262729466,1), (58078739,13609871450291,1),
  (62331239,10528408315541,0), (66679200,2577480831157,1), (70727580,12785130758632,1), (73693919,24288233069216,0),
  (76755719,15007448431091,1), (84104039,22999841790041,0), (88792200,14248219160407,0), (99719219,8456306333591,0),
  (100359000,175395395407,1), (102781019,24397418770841,1), (102876480,19663829961007,0), (104407380,10383045322882,0),
  (110129339,7167915054416,0), (113191139,23109027491666,1), (124002900,2565349086532,0), (125533800,18506461523782,0),
  (127064700,9225676885657,0), (138087180,7980959887132,1), (139618080,23922072324382,0), (141148980,14641287686257,1),
  (159213600,16104376088032,0), (160744500,6823591449907,1), (170140619,21995333335091,1), (173297880,21519986888632,0),
  (174828780,12239202250507,1), (180550739,20706942055916,1), (196165919,6163406599466,1), (197050439,5724237444041,1),
  (221885039,8914886280416,0), (223075739,15114207783791,1), (224361900,5088751968532,0), (227423700,11749079767657,1),
  (240562019,10312463261216,0), (249101039,24504178123541,1), (250972139,9024071982041,0), (251067600,14139033458782,0),
  (259572600,18627778970032,0), (262090080,12894316460257,0), (263525519,3761321163716,0), (263620980,3613531822132,1),
  (264165300,16007322131032,0), (265151880,19554644259382,0), (284747400,11736948023032,1), (289550819,13151291503466,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_0 : {xs : List Point // Path 25221897075375 (0,22873889588782,0) xs} :=
  ⟨arc15_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_0_ok : Path 25221897075375 (0,22873889588782,0) arc15_0 := checkedArc15_0.property

private def arc15_1 : List Point := [
  (292612619,3870506865341,1), (294783300,6944908896157,0), (296558939,19372450147166,1), (297300780,1211446386382,1),
  (298831680,17152558823632,0), (300362580,7871774185507,0), (307921619,7910377825466,0), (318331739,6621986546291,1),
  (319522439,12821308049666,0), (333946919,17300348165216,0), (344357039,16011956886041,1), (353637900,22873889588782,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_1 : {xs : List Point // Path 25221897075375 (289550819,13151291503466,1) xs} :=
  ⟨arc15_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_1_ok : Path 25221897075375 (289550819,13151291503466,1) arc15_1 := checkedArc15_1.property

private def cycle15 : Orbit := (25221897075375, 22873889588782, (arc15_0 ++ arc15_1))

set_option maxRecDepth 4096 in
private lemma cycle15_ok : OrbitValid cycle15 :=
  ⟨by decide, by decide, (joinPath arc15_0_ok arc15_1_ok rfl), by decide +kernel⟩


private def arc16_0 : List Point := [
  (2600219,36147430458829,0), (7192919,27194202925579,1), (7533000,15724675145558,0), (11736900,30249839674433,0),
  (13554540,35217962409008,0), (14847419,40296487120579,1), (18903780,36351298437833,0), (22501919,11362276189954,1),
  (22842000,26097316799933,1), (22963500,23844278512433,0), (25563719,33417787918204,0), (27045900,40622481328808,0),
  (28333919,41362347541204,1), (30156419,24464560384954,1), (35769719,22863170094454,0), (37810919,37566844579954,0),
  (38151000,36469958454308,1), (45465419,8632633649329,0), (46364519,17110990035829,1), (50009400,35163196247558,0),
  (53119919,21734917844329,0), (57542400,21584307799433,0), (60774419,34837202039329,1), (66387719,33235811748829,1),
  (76982519,27483631690204,0), (82445040,18840107165258,1), (88160400,293095982558,0), (91392419,3173348568079,1),
  (92291519,11651704954579,1), (97005719,1571958277579,1), (97754040,29212748819633,1), (103469400,10665737636933,1),
  (103590900,8412699349433,0), (104634180,10365101451083,0), (104660219,14674242472579,0), (106701419,29377916958079,0),
  (107600519,37856273344579,0), (111123900,36870306026933,0), (119943180,20737743105458,0), (122010419,13545990222454,1),
  (122909519,22024346608954,0), (129732840,41538601358633,1), (142906680,15278458024208,1), (144973919,10816347681829,0),
  (145041840,9874747887383,0), (149396400,41783662600058,1), (150561180,41483026414208,0), (150587219,9214957391329,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_0 : {xs : List Point // Path 42036495125625 (0,29303563593683,0) xs} :=
  ⟨arc16_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_0_ok : Path 42036495125625 (0,29303563593683,0) arc16_0 := checkedArc16_0.property

private def arc16_1 : List Point := [
  (152628419,23918631876829,0), (158215680,25651099678583,0), (158460419,11882208102454,1), (158630519,27119679351454,0),
  (160282919,37020916071829,0), (165870180,9819172942958,1), (165896219,35419525781329,0), (166285019,40221963546454,0),
  (167937419,8086705141204,0), (173524680,36023741332958,1), (173694780,24462188705333,0), (176491019,29667345722704,1),
  (178483500,40473434180558,0), (181205219,19587599045704,1), (181423919,9152565561829,1), (183314340,14788104460508,0),
  (188833680,4359887861708,1), (189078419,22254849756829,0), (190900919,5357062600579,0), (190968840,40992672850508,1),
  (196658280,19002903624083,0), (196732919,35357133951829,1), (198623340,25160746114883,1), (206209919,31561630990579,1),
  (207109019,40039987377079,0), (212041919,19525207216204,1), (214326000,6374566252433,0), (219451680,25105171170458,1),
  (219696419,32627491411204,1), (221586840,19701461033633,0), (222418019,24208060641454,1), (224410500,29554864018058,1),
  (225575280,29254227832208,1), (227276280,39748186932833,1), (232235219,8851005052579,0), (235005419,16795564675579,0),
  (236827919,41934272644954,0), (239719500,39927505672433,0), (242585280,8084333461583,0), (244822500,29372887848683,1),
  (244944000,27119849561183,0), (247544219,35055573442579,0), (252136919,26102345909329,0), (252598500,11287922825558,1),
  (257894280,18456975115958,0), (260131500,39745529503058,1), (263847780,34167584405333,0), (267445919,10270419173704,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_1 : {xs : List Point // Path 42036495125625 (150587219,9214957391329,0) xs} :=
  ⟨arc16_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_1_ok : Path 42036495125625 (150587219,9214957391329,0) arc16_1 := checkedArc16_1.property

private def arc16_2 : List Point := [
  (271502280,18335657669708,1), (275440500,8081676031808,0), (275562000,5828637744308,1), (282754919,36474987563704,1),
  (283216500,32033206134308,1), (288586919,24438563789329,1), (290749500,18454317686183,0), (290871000,16201279398683,1),
  (294465780,12876372588458,0), (298063919,20643060828079,0), (298404000,2622390950558,1), (298525500,369352663058,0),
  (304425540,22115678214008,1), (310262400,1315628743808,1), (311550419,21708921248704,1), (313834500,10741994317433,0),
  (316434719,26866645820704,1), (321027419,17913418287454,0), (325083780,33621655897208,0), (325449900,13941308685683,1),
  (326859419,5876994513079,0), (327389040,16656393132758,1), (328681919,31015702482454,1), (329022000,23367674259308,1),
  (329581019,39494058868954,0), (331743719,11034719085079,1), (335043540,824466397133,1), (340392780,1957802425958,0),
  (340758900,24313950340058,1), (343990919,15183775746829,1), (344452500,31487277626183,0), (348534900,6228985316933,1),
  (356189400,32433553706933,0), (357258719,26684669651329,1), (360199019,7830205397704,1), (365661540,21569749705883,0),
  (371376900,3022738523183,0), (374608919,25556417401204,1), (375508019,34034773787704,1), (379031400,29227306913183,1),
  (380222219,23955027110704,1), (383162519,5100562857079,1), (386685900,13395380177558,0), (387876719,37057311305704,1),
  (390258000,22821745751183,0), (390817019,18202847052079,1), (394340400,39599948567558,0), (395531219,8123100375079,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_2 : {xs : List Point // Path 42036495125625 (267445919,10270419173704,1) xs} :=
  ⟨arc16_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_2_ok : Path 42036495125625 (267445919,10270419173704,1) arc16_2 := checkedArc16_2.property

private def arc16_3 : List Point := [
  (395920019,12925538140204,0), (397640340,33895602244883,0), (398471519,31305131247079,0), (406126019,2370920316454,0),
  (409649400,7936095096308,1), (411229019,39130106530204,0), (412949340,2231748773633,0), (417303900,34140663486308,1),
  (424958400,18308736750683,0), (425079900,16055698463183,0), (426123180,18008100564833,0), (426367919,8060708545579,1),
  (426538019,23298179794579,1), (428190419,33199416514954,0), (428258340,12604390428008,0), (429089519,41677772901454,0),
  (433803719,31598026224454,1), (441432180,28380742219208,1), (443499419,17367489779329,0), (444398519,25845846165829,0),
  (449112719,15766099488829,1), (456741180,38753383873583,1), (456985919,18433350199954,1), (457156019,33670821448954,1),
  (459707519,10013919430204,0), (461700000,1166581595558,1), (472050180,7089530402333,1), (472294919,2601423464329,1),
  (474117419,27740131433704,0), (474185340,1685820265508,0), (477009000,11539223249933,0), (479949419,15703707659329,0),
  (480119519,30941178908329,0), (481839840,27890388655508,1), (487529280,5900619429083,1), (487603919,28805991854329,1),
  (489426419,11908204698079,0), (490325519,20386561084579,0), (495183780,32105187819083,1), (495258419,41908276049329,0),
  (499972500,6079938168683,1), (502668180,27834813711083,0), (502912919,12974065118704,0), (507627000,32284506558683,0),
  (512457840,6599176838633,1), (513289019,17656918543954,0), (515281500,16452579823058,1), (518221919,39178633508704,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_3 : {xs : List Point // Path 42036495125625 (395531219,8123100375079,1) xs} :=
  ⟨arc16_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_3_ok : Path 42036495125625 (395531219,8123100375079,1) arc16_3 := checkedArc16_3.property

private def arc16_4 : List Point := [
  (520943519,30759202738954,0), (522936000,620653087433,0), (525876419,10244422578079,1), (535353419,6448919616829,0),
  (543075840,27344460147383,0), (545899500,37197863131808,1), (551124000,24390207020558,0), (553724219,12672504609454,0),
  (556494419,20617064232454,0), (558778500,8558280284933,0), (559216019,12197633462704,1), (561208500,5534009660558,0),
  (562373280,5233373474708,1), (565971419,16821561271204,1), (566311500,37015886962433,0), (571803419,4785137496829,1),
  (573625919,29923845466204,1), (574087500,18930921939308,1), (576517500,15906651314933,0), (577682280,15606015129083,0),
  (579457919,17887421691829,0), (581620500,5352033491183,0), (581742000,3098995203683,0), (584342219,23045146263829,1),
  (587642040,24845320754633,0), (588934919,14091918730579,0), (589396500,29303563593683,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_4 : {xs : List Point // Path 42036495125625 (518221919,39178633508704,0) xs} :=
  ⟨arc16_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_4_ok : Path 42036495125625 (518221919,39178633508704,0) arc16_4 := checkedArc16_4.property

private def cycle16 : Orbit := (42036495125625, 29303563593683, (arc16_0 ++ (arc16_1 ++ (arc16_2 ++ (arc16_3 ++ arc16_4)))))

set_option maxRecDepth 4096 in
private lemma cycle16_ok : OrbitValid cycle16 :=
  ⟨by decide, by decide, (joinPath arc16_0_ok (joinPath arc16_1_ok (joinPath arc16_2_ok (joinPath arc16_3_ok arc16_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc17_0 : List Point := [
  (4519919,50184033786608,0), (10886400,22802081972266,0), (11728919,9600903891608,1), (15130919,52831909257233,1),
  (21092400,7334107575391,1), (28333919,22976263437233,1), (30111480,12273635536066,0), (30526319,52057818035483,1),
  (45927000,845490623266,1), (50938319,36589843638608,0), (56133000,40348317544516,0), (56295119,20721980868233,1),
  (56647080,49016023949566,1), (77682240,32975363067166,1), (86167919,43282937517233,1), (91270919,25673243588483,1),
  (94672919,13933447635983,0), (98820000,33677635545766,0), (101088119,31060404781358,0), (101881919,28321119059108,1),
  (102060000,53198634735766,0), (110512080,43727827574566,0), (112780080,46398366743941,0), (122634119,11679165066983,1),
  (123314400,29536977784141,1), (132586319,29688747369233,1), (139303919,9124966217858,1), (144406919,46486073607233,0),
  (159715919,48627793139108,0), (163117919,36887997186608,1), (169241400,42387294975391,0), (174544319,49810334576108,0),
  (174639240,23456609592166,1), (176320919,7032351366608,1), (181423919,44393458755983,1), (187839119,6549614583233,0),
  (193407480,39640051776691,0), (195777000,24158882070766,1), (198925319,20645931567983,0), (204282000,20430703626391,0),
  (222778080,38492513163316,0), (226054919,39584977337858,1), (239334480,52490368967941,1), (242659919,52960336883483,1),
  (249868919,12377206988483,0), (251910000,21541224865141,0), (255150000,41062224055141,1), (260415000,17813046420766,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_0 : {xs : List Point // Path 54970801318125 (0,42965974750141,0) xs} :=
  ⟨arc17_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_0_ok : Path 54970801318125 (0,42965974750141,0) arc17_0 := checkedArc17_0.property

private def arc17_1 : List Point := [
  (262116000,6073250468266,0), (265264319,11603115766733,1), (265356000,25594249658266,1), (276242400,5430356880391,0),
  (286448400,44933183801641,1), (296884440,40965827789791,1), (297111240,2753320784041,0), (305596919,686515716608,1),
  (311283000,38444566849516,0), (315414119,6073676909483,1), (316207919,3334391187233,0), (322003080,31644298857691,1),
  (322331400,30250884294766,0), (331603319,2560299965483,0), (332537400,14782909897891,0), (352015319,42063126886733,0),
  (357372119,26195264116358,1), (378136080,29026641652066,0), (383405400,35414430326641,0), (390646919,37016424812858,1),
  (397942319,48488285482358,1), (402630480,24885983890441,1), (409150440,35730513378541,0), (413505000,5676635740141,1),
  (423711000,45179462661391,1), (440380919,14598249465983,0), (444803400,9547595486641,0), (449744400,17328798724141,0),
  (455689919,16739968997858,1), (458763480,22268326684816,1), (460792919,54101076387233,0), (464194919,42361280434733,1),
  (469638000,3058978534516,1), (474579000,10840181772016,0), (479590319,41587189212983,0), (484693319,23977495284233,1),
  (484785000,50343008693266,1), (500002319,26119214816108,1), (505877400,14711141518516,0), (506719919,5555433664733,0),
  (514819919,48280283091608,0), (514896480,19650669479191,0), (517266000,4169499773266,1), (522028919,7697153196608,1),
  (530533919,33318464633483,0), (541960319,46240802022983,0), (543736919,3462818813483,1), (545842919,35460184165358,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_1 : {xs : List Point // Path 54970801318125 (260415000,17813046420766,1) xs} :=
  ⟨arc17_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_1_ok : Path 54970801318125 (260415000,17813046420766,1) arc17_1 := checkedArc17_1.property

private def arc17_2 : List Point := [
  (550152119,20589775958858,0), (551966400,39531668932891,0), (561238319,34686092943608,1), (562467240,40352397010291,1),
  (576639000,21072841757641,1), (593470919,36015444784733,1), (595297080,51104861517691,0), (597565080,53775400687066,1),
  (597893400,52381986124141,0), (604972919,12029696940983,0), (608779919,38157164316608,0), (611388119,29156654086358,0),
  (611853480,10131916004191,1), (612181919,26417368364108,1), (616491119,11546960157608,1), (628579440,5508471095416,0),
  (632680319,8033583213608,0), (632934000,30425394775141,0), (638037119,47136521761358,1), (651430080,48487204312066,0),
  (653698080,51157743481441,1), (654706919,44582322912233,0), (667986480,7514258798566,1), (669630240,15365669138416,0),
  (670015919,46724042444108,0), (678192480,47017085719816,0), (678520919,17374552562858,1), (680562000,31535916013891,1),
  (683802000,51056915203891,1), (689067000,27807737569516,0), (689947319,30296889952358,1), (696826919,24880014132233,1),
  (697357080,6366720185191,0), (698139119,4645863888233,0), (714328319,1132486944233,1), (715557240,28215986329666,0),
  (736695000,28918258808266,1), (741457919,20071532714108,0), (745200000,25190080363891,0), (750655080,41638990006441,1),
  (761869919,4603558317233,0), (780667319,47060472461108,0), (781669440,48342861732916,1), (792828000,26300601602641,0),
  (815896919,53753566339733,1), (816994080,23553358403941,0), (817322400,22159943841016,1), (819298919,42013770387233,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_2 : {xs : List Point // Path 54970801318125 (545842919,35460184165358,1) xs} :=
  ⟨arc17_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_2_ok : Path 54970801318125 (545842919,35460184165358,1) arc17_2 := checkedArc17_2.property

private def arc17_3 : List Point := [
  (820999919,36143872410983,1), (823105919,13170436444733,1), (824401919,24404076458483,1), (830817119,41531033603858,1),
  (837802440,45725204527291,0), (837934319,14352977881733,0), (846126119,43672753135733,0), (847006319,38017656659858,1),
  (851229119,26063059206983,1), (862315319,40159376191733,0), (863249400,35010261032266,1), (870859080,18265162028941,0),
  (873455400,19542286635391,0), (877209480,47730992230441,1), (883729440,3604720400416,1), (887415480,32263017833566,1),
  (889444919,4127620643483,0), (893935440,43107547321666,0), (898290000,13053669683266,0), (904273319,5310162080483,0),
  (911152919,54864087578483,0), (912465119,34629937334483,1), (924780240,13461918443416,0), (928654319,31116560390483,1),
  (933342480,45113335024816,1), (934986240,52964745364666,0), (939114119,52609805009483,0), (943548480,29645360627941,0),
  (954423000,10436012477641,1), (955783919,50055606160358,0), (956124000,53667017843266,0), (959364000,18217215715141,1),
  (965509319,13877040207983,1), (972388919,8460164387858,0), (976195919,34587631763483,0), (978804119,25587121533233,0),
  (979597919,22847835810983,1), (980913240,10844261237791,1), (991119240,50347088159041,1), (1002051000,11546533716391,0),
  (1005291000,31067532906391,0), (1010302319,24215464121108,1), (1012257000,51049360637641,1), (1015405319,6605770192358,1),
  (1015497000,15599558509516,0), (1020762119,45708708740108,1), (1022122919,41012790359108,1), (1026217080,8799290517691,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_3 : {xs : List Point // Path 54970801318125 (819298919,42013770387233,0) xs} :=
  ⟨arc17_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_3_ok : Path 54970801318125 (819298919,42013770387233,0) arc17_3 := checkedArc17_3.property

private def arc17_4 : List Point := [
  (1026545400,7405875954766,1), (1037431919,43154509890983,0), (1047025440,30971136641041,0), (1047252240,47729430953416,0),
  (1050634919,13298864070983,1), (1051380000,917259002641,0), (1059139919,38920175507858,0), (1060452119,18686025263858,1),
  (1071630000,12981901303891,1), (1072472400,20256193146016,0), (1076641319,15172648319858,1), (1080082080,3511094142691,0),
  (1082678400,4788218749141,1), (1087101119,36665892938858,1), (1108873919,16502000160983,0), (1118599319,35294235526733,0),
  (1120375919,47487053635358,1), (1124182919,18643719692858,1), (1127584919,6903923740358,0), (1133546400,25419739177891,1),
  (1138811400,2170561543516,0), (1144209240,38210677478416,0), (1148337119,45232771066358,0), (1152771480,14891292741691,1),
  (1154415240,22742703081541,0), (1163392319,45632659439858,0), (1165347000,38912949957016,1), (1173852000,35184771512641,0),
  (1178793000,42965974750141,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_4 : {xs : List Point // Path 54970801318125 (1026217080,8799290517691,0) xs} :=
  ⟨arc17_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_4_ok : Path 54970801318125 (1026217080,8799290517691,0) arc17_4 := checkedArc17_4.property

private def cycle17 : Orbit := (54970801318125, 42965974750141, (arc17_0 ++ (arc17_1 ++ (arc17_2 ++ (arc17_3 ++ arc17_4)))))

set_option maxRecDepth 4096 in
private lemma cycle17_ok : OrbitValid cycle17 :=
  ⟨by decide, by decide, (joinPath arc17_0_ok (joinPath arc17_1_ok (joinPath arc17_2_ok (joinPath arc17_3_ok arc17_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc18_0 : List Point := [
  (874919,59162372533577,1), (1117919,51796670439827,1), (1701000,59459034113104,1), (2575919,7602457877327,1),
  (2916000,65204281746229,0), (4082400,10373995360354,0), (4276919,35444811791702,0), (4519919,28079109697952,0),
  (4617000,41486721004354,0), (5025240,26266234197829,1), (6318000,17769160262479,0), (7678919,11727251049827,1),
  (8087040,31215986004829,1), (8427240,58233381284704,0), (9622919,32203902870452,1), (10128240,34515820542829,0),
  (11080919,67411958878577,1), (11323919,60046256784827,0), (11489040,63183133091704,1), (11907000,75958206803104,0),
  (12781919,15852044222327,0), (13190040,39465572349829,0), (14482919,43694398136702,0), (16183919,71536752051077,1),
  (17032680,70128499119304,1), (19828919,40453489215452,1), (19926000,66235480039354,1), (21286919,75661545223577,0),
  (21695040,280037211079,1), (23230919,16735928473577,1), (23396040,55964745039829,1), (23836680,54660524722429,1),
  (25537680,30942963980554,1), (26218080,5575485969679,0), (26632919,72420636302327,1), (27238680,7225403238679,1),
  (27919080,61260193798429,1), (28090919,28226423739827,1), (28431000,27049944900604,0), (28939680,62910111067429,1),
  (30034919,48703075560452,0), (30132000,3332384158729,1), (30812400,57367174718479,1), (31735919,76545429474827,1),
  (33022080,69509780143429,1), (33193919,32351216912327,1), (34042680,71159697412429,0), (34723080,45792219401554,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_0 : {xs : List Point // Path 79402268570625 (0,3774326284354,0) xs} :=
  ⟨arc18_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_0_ok : Path 79402268570625 (0,3774326284354,0) arc18_0 := checkedArc18_0.property

private def arc18_1 : List Point := [
  (34894919,60193570826702,1), (35235000,11581970503729,0), (35915400,65616761063479,0), (36424080,22074658659679,0),
  (36595919,8633656170452,0), (36838919,1267954076702,0), (36936000,67266678332479,1), (37616400,41899200321604,1),
  (38296919,36476010084827,0), (38539919,29110307991077,0), (39045240,28328630784079,0), (39317400,18181639579729,1),
  (39997919,64318363999202,0), (40240919,56952661905452,1), (40824000,69771017044354,1), (41504400,44403539033479,1),
  (41698919,12758449342952,0), (42039000,75516264677479,1), (43228080,6606684262804,0), (43399919,40600803257327,0),
  (43740000,51798703935604,1), (44226000,22335895560604,1), (44420400,26431225924729,1), (45343919,61077455077952,1),
  (45927000,78020603389354,0), (46121400,2713665182854,1), (46801919,16883242515452,0), (47550240,68545364215954,0),
  (48502919,44725596429827,1), (49329000,30585481905604,1), (50446919,65202248250452,1), (50544000,36330729538729,0),
  (51030000,6867921163729,1), (51904919,21008035687952,0), (52147919,13642333594202,1), (52245000,12613168796854,0),
  (52313040,49777555281079,1), (53605919,48850389602327,1), (53848919,41484687508577,1), (55549919,69327041422952,1),
  (57007919,25132828860452,0), (57250919,17767126766702,1), (57416040,58027141626079,0), (58708919,52975182774827,0),
  (58951919,45609480681077,0), (60652919,73451834595452,0), (62110919,29257622032952,0), (62353919,21891919939202,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_1 : {xs : List Point // Path 79402268570625 (34723080,45792219401554,0) xs} :=
  ⟨arc18_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_1_ok : Path 79402268570625 (34723080,45792219401554,0) arc18_1 := checkedArc18_1.property

private def arc18_2 : List Point := [
  (62959680,64972507653679,1), (63811919,57099975947327,0), (64054919,49734273853577,1), (64660680,41254946911804,1),
  (65512919,5540061291077,0), (65853000,61079488573729,1), (67456919,26016713111702,1), (68062680,73222093998679,0),
  (68914919,61224769119827,0), (69323040,50808753574204,0), (70615919,9664854463577,0), (70858919,2299152369827,0),
  (71464680,25786972514929,0), (72559919,30141506284202,1), (72657000,45611514176854,1), (73823400,70183496361604,1),
  (74017919,65349562292327,0), (74260919,57983860198577,0), (75718919,13789647636077,1), (75961919,6423945542327,1),
  (76567680,34036558859929,0), (77419919,41632001550452,1), (78440400,28493622510979,0), (78949080,64353788677804,0),
  (79120919,69474355464827,0), (79947000,680731404979,0), (80141400,4776061769104,0), (80650080,40636227935929,0),
  (80821919,17914440808577,0), (81842400,60460769597854,1), (83543400,36743208855979,0), (84029400,7280400480979,0),
  (84223919,73599148637327,0), (84972240,23172639318454,1), (85244400,13025648114104,1), (85730400,62965108309729,1),
  (86167919,14673531887327,1), (86673240,78857347147204,1), (86751000,64615025578729,0), (87625919,49881587895452,0),
  (87868919,42515885801702,0), (88452000,40897464836854,0), (89132400,15529986825979,0), (89667000,46642712469979,0),
  (90153000,17179904094979,0), (90833400,71214694654729,0), (91027919,26164027153577,0), (91270919,18798325059827,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_2 : {xs : List Point // Path 79402268570625 (62353919,21891919939202,0) xs} :=
  ⟨arc18_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_2_ok : Path 79402268570625 (62353919,21891919939202,0) arc18_2 := checkedArc18_2.property

private def arc18_3 : List Point := [
  (91368000,22925151728104,1), (91436040,60089538212329,1), (91854000,72864611923729,1), (92048400,76959942287854,1),
  (92728919,54006381067952,0), (92971919,46640678974202,0), (93555000,49147051181854,0), (95178240,39671812008454,0),
  (96130919,30288820326077,0), (96373919,22923118232327,0), (97831919,58131174240452,1), (98172000,7457177331229,0),
  (99532919,6571259584202,0), (99941040,20904003073579,1), (101642040,76588710902329,0), (102934919,62255967412952,1),
  (103177919,54890265319202,0), (106745040,5436028676704,1), (108037919,66380760585452,0), (108446040,61120736505454,1),
  (109738919,14820845929202,0), (109981919,7455143835452,1), (111682919,35297497749827,0), (111780000,55923497108104,1),
  (113383919,63139851664202,0), (113481000,32205936366229,0), (113989680,68066102533054,0), (114841919,18945639101702,0),
  (115084919,11579937007952,0), (115182000,8488375624354,1), (115690680,44348541791179,1), (116542919,46787993016077,1),
  (118072080,74665771609054,0), (118243919,74630346930452,1), (118486919,67264644836702,0), (118584000,40455522711229,0),
  (119773080,50948210867179,0), (120285000,16737961969354,1), (120793680,52598128136179,1), (120965400,70772752529104,0),
  (121451400,41309944154104,1), (121474080,27230650125304,1), (121888919,43547084094827,1), (121986000,72422669798104,1),
  (123346919,78755140102952,0), (124195680,5163006652429,0), (124876080,59197797212179,1), (125047919,27195225446702,0)
]

set_option maxRecDepth 4096 in
private def checkedArc18_3 : {xs : List Point // Path 79402268570625 (91270919,18798325059827,0) xs} :=
  ⟨arc18_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_3_ok : Path 79402268570625 (91270919,18798325059827,0) arc18_3 := checkedArc18_3.property

private def arc18_4 : List Point := [
  (126577080,35480236470304,0), (126991919,47671877267327,1), (127575000,51209447768104,1), (127769400,55304778132229,1),
  (128278080,11762675728429,1), (128692919,75514231181702,0), (128790000,56954695401229,0), (130150919,31320018619202,1),
  (130977000,3774326284354,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_4 : {xs : List Point // Path 79402268570625 (125047919,27195225446702,0) xs} :=
  ⟨arc18_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_4_ok : Path 79402268570625 (125047919,27195225446702,0) arc18_4 := checkedArc18_4.property

private def cycle18 : Orbit := (79402268570625, 3774326284354, (arc18_0 ++ (arc18_1 ++ (arc18_2 ++ (arc18_3 ++ arc18_4)))))

set_option maxRecDepth 4096 in
private lemma cycle18_ok : OrbitValid cycle18 :=
  ⟨by decide, by decide, (joinPath arc18_0_ok (joinPath arc18_1_ok (joinPath arc18_2_ok (joinPath arc18_3_ok arc18_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc19_0 : List Point := [
  (6755519,65047167831046,1), (8286419,17442201922546,0), (11178000,70908722775692,0), (13024919,2208196886296,0),
  (13729500,122407978708817,1), (15309000,28178985100067,0), (18084179,116320773314146,0), (35988419,44790620520046,1),
  (41796000,58352367088817,1), (43092000,42474224183192,0), (57105000,115128931933817,1), (60346739,80431259879371,1),
  (73710000,29917868496317,0), (77517000,22685037891317,0), (87723000,102572576246942,0), (89019000,86694433341317,0),
  (98609519,109267376989171,0), (103032000,33239655715067,0), (118341000,90016220560067,1), (127842419,89010829678171,0),
  (129237239,82069045403746,1), (138753000,123681811894442,0), (148959000,77459864873192,1), (149275019,53088733843546,0),
  (164268000,8126944341317,1), (169371000,111125456207567,1), (193914000,102061309866317,0), (200679239,46401716206246,1),
  (218165519,54726519367921,0), (239841000,20172033647567,0), (244944000,123170545513817,1), (264092519,13781881258546,0),
  (273982500,78733698058817,1), (275562000,110614189826942,1), (290871000,41281269295067,1), (292533239,90621925364371,0),
  (306180000,98057834140067,1), (306311339,40505688318496,1), (323753879,111443811974896,0), (328009500,118297628089442,1),
  (336798000,85501478453192,1), (338460239,49677287254996,1), (343318500,48964707557567,0), (358627500,105741272402567,1),
  (379890000,30463797004442,1), (389245500,93184916715692,1), (398165339,84725897476621,0), (415607879,29554535756146,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_0 : {xs : List Point // Path 126109485376875 (0,97511905631942,0) xs} :=
  ⟨arc19_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_0_ok : Path 126109485376875 (0,97511905631942,0) arc19_0 := checkedArc19_0.property

private def arc19_1 : List Point := [
  (424521000,90562149068192,0), (425817000,74684006162567,0), (429624000,67451175557567,0), (439830000,21229228536317,0),
  (444092339,43781259367246,0), (444933000,124227740402567,1), (460242000,54894819870692,1), (467055839,86363683000996,0),
  (475551000,111671384715692,1), (485757000,65449437694442,1), (490019339,2836621257871,1), (490860000,42338464183817,1),
  (500094000,102607238374442,1), (507461879,73774744914271,1), (512982839,45419044891621,0), (530425379,116357168548021,0),
  (535946339,88001468525371,0), (566433000,54383553490067,0), (586116000,73335071700692,1), (597051000,41827197803192,0),
  (601425000,4002151168817,0), (604836839,89639254049746,0), (612991919,3793989219421,1), (627669000,29270842116317,1),
  (628300919,32182271641921,1), (638098679,4951357656646,0), (650763839,48694615940371,0), (658918919,88958836486921,0),
  (668206379,119632739596771,1), (674227919,117347118909421,0), (680116500,36954280378817,0), (684025679,90116204924146,0),
  (701929919,18586052130046,1), (714133379,78688101487396,0), (720154919,76402480800046,0), (730701000,91108077576317,1),
  (746010000,21775157044442,0), (760060379,37743463378021,0), (764551019,83062808599171,0), (766081919,35457842690671,1),
  (766422000,55440748378817,1), (770820419,20223837654421,1), (776628000,9218801357567,0), (781731000,112217313223817,0),
  (785578500,21728940874442,0), (787514519,125645232232921,1), (791937000,65995366202567,0), (792253019,110411227196671,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_1 : {xs : List Point // Path 126109485376875 (415607879,29554535756146,0) xs} :=
  ⟨arc19_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_1_ok : Path 126109485376875 (415607879,29554535756146,0) arc19_1 := checkedArc19_1.property

private def arc19_2 : List Point := [
  (793783919,62806261288171,0), (796699919,92234407535671,0), (797040000,42884392691942,1), (810478019,42118170489796,0),
  (812008919,120622689958171,0), (812349000,99660957536942,0), (816196500,9172585187567,1), (816747419,105388684921921,0),
  (831060000,98993711582567,0), (831505500,65949150032567,1), (846814500,122725714877567,0), (856405019,1173532380421,0),
  (861678000,86437355895692,0), (862123500,53392794345692,0), (862674419,64444046812546,0), (879368519,43755956014171,1),
  (885637919,107026470446296,1), (887922000,111706046843192,1), (890697179,95029561497271,1), (892296000,73881000208817,0),
  (902332019,86338379647921,0), (903231000,42373126311317,1), (906754500,113491146409442,0), (925295519,2811317904796,0),
  (932959739,59140048062496,0), (933849000,29816770624442,0), (936624179,54084923387896,0), (955923239,101722471696246,1),
  (964467000,17260414937567,1), (998924519,115324583769796,0), (1001605500,94276773731942,1), (1004401739,23472718864996,1),
  (1017149519,47031527062921,0), (1021888019,31797522026671,0), (1050328739,108637566132496,1), (1063076519,6086888953546,1),
  (1091758500,22274869382567,1), (1093014000,89652268221317,0), (1108323000,20319347689442,1), (1122376500,9718513695692,0),
  (1136705519,118600154818546,1), (1137685500,66495078540692,1), (1142182739,26748289913746,0), (1152549000,30206719558817,0),
  (1152994500,123271643385692,0), (1168303500,53938722853817,1), (1182316500,483945227567,1), (1183167000,17650363871942,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_2 : {xs : List Point // Path 126109485376875 (792253019,110411227196671,1) xs} :=
  ⟨arc19_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_2_ok : Path 126109485376875 (792253019,110411227196671,1) arc19_2 := checkedArc19_2.property

private def arc19_3 : List Point := [
  (1197625500,57260510072567,1), (1209411000,42919054819442,0), (1211073239,28386075438121,0), (1212934500,114037074917567,0),
  (1224851339,104379323769121,0), (1228243500,44704154385692,1), (1229094000,61870573030067,0), (1234036739,70968499071871,1),
  (1244403000,118647137875067,1), (1277167500,107379057926942,0), (1288220879,8263323939271,1), (1303816500,56749243691942,1),
  (1316705339,22490047550371,1), (1340169419,91142550519421,0), (1348854239,31661646486871,1), (1357111379,9901109463646,1),
  (1362632339,107654894817871,0), (1370787419,21809629987546,1), (1380074879,52483533097396,1), (1380361500,88413097163192,0),
  (1403038379,95065956731146,0), (1408559339,66710256708496,1), (1414503000,20865276197567,0), (1416714419,106974477255046,1),
  (1428556500,10264442203817,1), (1443865500,67041007048817,0), (1445121000,8308920510692,0), (1454486339,25765618599121,0),
  (1457878500,13586229422567,1), (1462641419,66029839145671,1), (1474483500,54484651361942,1), (1475739000,121862050200692,1),
  (1489347000,18196292380067,1), (1489792500,111261216206942,1), (1503805500,57806438580692,1), (1505101500,41928295675067,0),
  (1505652419,121766540165671,0), (1517855879,55759104146146,1), (1519114500,114583003425692,1), (1523877419,53473483458796,1),
  (1531531919,67667624670046,1), (1535274000,62416501538192,0), (1535719500,29371939988192,1), (1549732500,102026647738817,0),
  (1550583000,119193066383192,1), (1554495419,110250048303796,1), (1563782879,14814466036771,0), (1565892000,49860145851317,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_3 : {xs : List Point // Path 126109485376875 (1183167000,17650363871942,0) xs} :=
  ⟨arc19_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_3_ok : Path 126109485376875 (1183167000,17650363871942,0) arc19_3 := checkedArc19_3.property

private def arc19_4 : List Point := [
  (1566337500,16815584301317,0), (1577458919,26722986560671,1), (1591237019,102716234891671,1), (1597506419,39877263946921,0),
  (1600422419,69305410194421,0), (1602565679,27880354997896,1), (1615731419,97693692616921,1), (1625305500,114071737045067,0),
  (1638694919,14166630873796,0), (1643433419,125042111214421,0), (1644828239,118100326939996,1), (1666396919,41515049471296,0),
  (1669312919,70943195718796,1), (1684621919,99331478141296,0), (1689360419,84097473105046,1), (1690755239,77155688830621,0),
  (1694419679,72100564156021,0), (1701850500,19626105139442,1), (1706054519,63409382306671,0), (1712323919,570411361921,0),
  (1715239919,29998557609421,0), (1717159500,76402669984442,0), (1717383179,114682987789771,1), (1729018019,105991805940421,0),
  (1730548919,58386840031921,1), (1736682239,36211050721246,1), (1756720019,7230739161046,1), (1766610000,65631413863817,1),
  (1768189500,97511905631942,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_4 : {xs : List Point // Path 126109485376875 (1565892000,49860145851317,1) xs} :=
  ⟨arc19_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_4_ok : Path 126109485376875 (1565892000,49860145851317,1) arc19_4 := checkedArc19_4.property

private def cycle19 : Orbit := (126109485376875, 97511905631942, (arc19_0 ++ (arc19_1 ++ (arc19_2 ++ (arc19_3 ++ arc19_4)))))

set_option maxRecDepth 4096 in
private lemma cycle19_ok : OrbitValid cycle19 :=
  ⟨by decide, by decide, (joinPath arc19_0_ok (joinPath arc19_1_ok (joinPath arc19_2_ok (joinPath arc19_3_ok arc19_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc20_0 : List Point := [
  (18225000,88005371715739,1), (21432600,27896043311614,0), (22963500,30734871553864,0), (30386459,7281407151257,0),
  (45927000,73317295187614,1), (48945060,35676304450264,1), (61464539,43969767084482,1), (64916759,109357906426007,1),
  (66606419,39929549503082,0), (79461000,75449016028864,0), (87115500,89643157240114,0), (91854000,32372657078239,0),
  (94872060,120841151717764,0), (97841520,105129155943289,1), (106931459,78252113207507,1), (110079000,6116095496989,1),
  (114817500,74955080711989,0), (119434619,80903650420832,1), (133042500,48698519130739,1), (135496919,103803184953707,1),
  (140799060,79896513608389,1), (145664039,122037543746357,1), (146820600,74247973310989,0), (153318539,3025128975107,0),
  (156006000,91280942764489,0), (171229259,11758020917882,1), (171315000,119669225186989,1), (189695520,23239879724539,1),
  (194278500,36142163443864,0), (203473620,48789333904789,0), (218006759,125189833161632,1), (219696419,55761476238707,1),
  (224896500,92918728288864,1), (227350919,62858546844332,1), (228104100,32809399884739,1), (229863539,73995835031357,1),
  (235622520,108404726992039,1), (240205500,121307010711364,1), (251067600,75391823518489,1), (255428759,89825797579757,1),
  (261638100,34941120725989,1), (270823500,51974090179489,0), (272524619,96735577156457,1), (280179119,103832647762082,0),
  (284601600,77523544359739,1), (286132500,80362372601989,1), (288586919,119635111689332,1), (295327620,93009543062914,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_0 : {xs : List Point // Path 126109485376875 (0,114261933296989,0) xs} :=
  ⟨arc20_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_0_ok : Path 126109485376875 (0,114261933296989,0) arc20_0 := checkedArc20_0.property

private def arc20_1 : List Point := [
  (298754039,11759985105107,0), (330528600,36578906250364,1), (332059500,39417734492614,0), (341254620,52064904953539,0),
  (349069619,41596797835832,1), (363197520,50718281300164,1), (364218120,94647328587289,1), (365885100,36084970933489,0),
  (372786419,71593402974332,0), (380440919,78690473579957,1), (387181620,11120266844164,0), (400864259,98560653709757,0),
  (408518759,105657724315382,1), (409124520,9773643190789,0), (410145120,53702690477914,1), (416173259,112754794921007,0),
  (422382600,80799115408489,1), (433108620,96285114111664,0), (455051520,94938490458289,0), (456985919,23551694259332,0),
  (485063759,50518944994757,0), (492718259,57616015600382,1), (501999120,97922899636039,1), (502159619,57428724571457,0),
  (509814119,64525795177082,1), (533530919,94522400315582,0), (546905520,13049214239539,0), (547926120,56978261526664,0),
  (578704619,2289945250832,1), (586359119,9387015856457,0), (608233860,21882510811639,0), (615796020,14686999763914,1),
  (645808259,73447942336007,0), (654160860,107047358079139,0), (668959560,50416374169639,1), (670558619,87454792518332,0),
  (686620919,110354327051207,1), (720431939,80449923171857,0), (734832000,89695150431364,1), (737850060,52054159694014,0),
  (739449119,25218942592082,0), (747103619,32316013197707,0), (760813560,94636583327764,1), (770820419,62312618336207,0),
  (783777060,11109521584639,1), (795825119,1423392063332,0), (798898259,89279869071632,1), (804631439,32408214456857,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_1 : {xs : List Point // Path 126109485376875 (295327620,93009543062914,0) xs} :=
  ⟨arc20_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_1_ok : Path 126109485376875 (295327620,93009543062914,0) arc20_1 := checkedArc20_1.property

private def arc20_2 : List Point := [
  (823648619,103286719253957,1), (826686000,7805874212614,0), (847365419,7173839015582,1), (860832360,111960714652264,0),
  (872613000,92970721480114,0), (887946419,36792626964332,1), (895576500,9443659736989,0), (898594560,97912154376514,0),
  (900193619,48147939933332,0), (901564020,82200158602039,1), (906759360,71016076542889,0), (918540000,52026083370739,0),
  (936765000,25769521789489,0), (941503500,94608507004489,1), (944521560,56967516267139,0), (947491020,41255520492664,0),
  (950066939,41143070586857,0), (952074000,54157804211989,1), (957721439,48240141192482,0), (964491419,107763333020582,1),
  (965375939,55337211798107,1), (982692000,110934369056989,0), (985899600,50825040652864,0), (998001000,13213166102614,0),
  (1010394000,96246292528864,1), (1026611939,112113776643107,0), (1033114619,95323095460832,0), (1033357500,12719230785739,1),
  (1039345020,85475729650789,0), (1043928000,98378013370114,0), (1060938119,71076937274582,1), (1066551419,34244960593082,0),
  (1088324100,54594547018489,1), (1089855000,57433375260739,0), (1103156939,56974997322482,1), (1108235520,87113515175164,1),
  (1111287600,97176970652239,0), (1117314119,47281386745832,0), (1117581419,123595259756207,1), (1118465939,71169138533732,0),
  (1120473000,114209940105739,0), (1121237759,79877766987257,1), (1122013620,112662969355414,0), (1125211500,56939439943864,1),
  (1125235919,4582844984957,1), (1131199020,3586453432039,1), (1134251100,13649908909114,0), (1135782000,16488737151364,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_2 : {xs : List Point // Path 126109485376875 (804631439,32408214456857,0) xs} :=
  ⟨arc20_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_2_ok : Path 126109485376875 (804631439,32408214456857,0) arc20_2 := checkedArc20_2.property

private def arc20_3 : List Point := [
  (1143096419,105215666649332,1), (1146644100,96683035335364,1), (1150750919,112312737254957,1), (1158405419,119409807860582,1),
  (1170906959,55869044374382,1), (1180178100,98814756176614,0), (1187356439,8933288607482,0), (1194126419,68456480435582,0),
  (1201780919,75553551041207,0), (1203141600,15287694433489,1), (1209435419,82650621646832,1), (1213867620,30773693136664,1),
  (1215534600,98320820859739,0), (1219641419,50076887328707,1), (1226105100,57870118067239,0), (1227295919,57173957934332,1),
  (1246016520,90389086223914,0), (1247451959,730265053757,0), (1249068600,100452541700989,1), (1255106459,7827335659382,1),
  (1259794620,115938540404164,1), (1261461600,57376182750364,0), (1262749619,56016242875832,0), (1263901439,79903994663732,0),
  (1271555939,87001065269357,1), (1278058619,70210384087082,0), (1285980419,27511842326207,0), (1296186419,121047593384957,0),
  (1303840919,2035178613707,0), (1305721620,74993902294789,1), (1340922600,18563265482239,0), (1351648620,34049264185414,1),
  (1362525419,98482548382457,0), (1362729539,115486401648857,0), (1380385919,73005884669957,0), (1386849600,103728112749739,0),
  (1400541959,16562191789382,0), (1408196459,23659262395007,0), (1419518520,117867487799539,0), (1431415919,36246698456207,1),
  (1442482020,34340426056414,0), (1456930919,17867105349332,1), (1464585419,24964175954957,1), (1472682060,27487376828389,1),
  (1477086959,87532897845632,0), (1484741459,94629968451257,0), (1492395959,101727039056882,1), (1500039119,23806460896457,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_3 : {xs : List Point // Path 126109485376875 (1135782000,16488737151364,1) xs} :=
  ⟨arc20_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_3_ok : Path 126109485376875 (1135782000,16488737151364,1) arc20_3 := checkedArc20_3.property

private def arc20_4 : List Point := [
  (1508845439,54791283289982,1), (1511617259,63499911743507,1), (1513306919,120181040197457,1), (1515615419,114314475118082,0),
  (1561286459,39491189130632,1), (1564536060,71707585986514,0), (1572700860,44811508152889,0), (1576584119,94777166952707,1),
  (1585390439,125761989346232,1), (1592160419,59175695797457,1), (1617675419,40796102690582,1), (1637831459,110461895186882,1),
  (1645485959,117558965792507,0), (1656390060,115927795144639,1), (1660783619,46735458237707,1), (1663942500,113118083089489,0),
  (1664554860,89031717311014,1), (1672361759,86428909084757,0), (1674051419,17000552161832,0), (1679353560,32400733401514,1),
  (1680016259,93525979690382,0), (1687518360,5504655567889,1), (1694560500,43785162557614,1), (1699299000,112624147772614,1),
  (1722030959,62420186471882,1), (1740487500,2840524448239,1), (1750596419,87971258218082,1), (1753109039,99108546405107,1),
  (1756408860,7142441092264,0), (1756561259,38387200369757,0), (1760763539,106205617010732,0), (1768189500,114261933296989,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_4 : {xs : List Point // Path 126109485376875 (1500039119,23806460896457,0) xs} :=
  ⟨arc20_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_4_ok : Path 126109485376875 (1500039119,23806460896457,0) arc20_4 := checkedArc20_4.property

private def cycle20 : Orbit := (126109485376875, 114261933296989, (arc20_0 ++ (arc20_1 ++ (arc20_2 ++ (arc20_3 ++ arc20_4)))))

set_option maxRecDepth 4096 in
private lemma cycle20_ok : OrbitValid cycle20 :=
  ⟨by decide, by decide, (joinPath arc20_0_ok (joinPath arc20_1_ok (joinPath arc20_2_ok (joinPath arc20_3_ok arc20_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc21_0 : List Point := [
  (8991000,101081687966377,1), (42683760,23057701125577,0), (45358380,6422537355352,1), (65647260,116411476014952,1),
  (82391699,14340977593001,1), (82644419,117156820047326,1), (98755319,82446165568826,1), (102558960,99257189115202,0),
  (104485259,24792995519351,0), (105607919,100778964803576,0), (123821460,92281435955827,1), (131463000,10457555617627,0),
  (144220500,6272103722002,1), (144682319,49690455081326,0), (150412259,118146770408726,0), (150805919,28508428966076,0),
  (163407780,58491985285852,0), (173769419,12130573722326,0), (182152919,88222609116701,1), (197461919,35267543828576,0),
  (203428260,45986698466827,1), (211069800,90272303505502,0), (213572819,556889350076,1), (213689459,67411814386976,0),
  (219302759,69013204677476,0), (228079919,55466898629201,1), (237289500,91038336523252,1), (252321599,120141922467626,1),
  (255893699,86767493004251,1), (260253000,58282626035752,0), (262916280,623563424602,1), (266692500,41757456750127,1),
  (269244000,66142263446377,0), (282579959,18278248655726,1), (284565960,115210433297077,0), (285879780,93977338313977,1),
  (290302380,77393243411602,1), (292207500,33386552958877,0), (325900260,81472051494952,0), (329119319,84291923858201,1),
  (333541800,125757656533627,1), (357953699,70025685421751,1), (375046319,51536213370701,1), (398009819,35158358126951,0),
  (404133419,13976332011701,0), (404473500,97442164578877,1), (407037960,24586300948327,0), (420973319,18780502883201,0)
]

set_option maxRecDepth 4096 in
private def checkedArc21_0 : {xs : List Point // Path 126109485376875 (0,93222050555752,0) xs} :=
  ⟨arc21_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_0_ok : Path 126109485376875 (0,93222050555752,0) arc21_0 := checkedArc21_0.property

private def arc21_1 : List Point := [
  (426367919,84193136794826,0), (427437000,64686454091377,0), (429988500,89071260787627,0), (448372260,116957404523077,1),
  (448937759,31344137616851,1), (463681260,11047273946827,1), (471322800,55332878985502,0), (472294919,51437426307326,1),
  (480678419,1419976324826,0), (485283960,99803117623327,0), (494286300,22577168498002,0), (495258419,35059571063576,1),
  (497542500,56098912003252,0), (503641919,111151606457951,0), (526605419,94773751214201,1), (535178459,90340811728226,1),
  (543469500,116696976405127,0), (544818960,80271008777077,0), (549568919,78395895970451,1), (550847099,33339289675751,0),
  (586153260,46532626974952,1), (593794800,90818232013627,0), (596774099,583579188251,1), (609103800,111017586814252,1),
  (609116760,13776916487452,1), (642978000,58828554543877,1), (646028460,122732114964577,0), (650608319,107220921199451,1),
  (656479199,109332538006751,0), (656731919,86038895084201,0), (658287000,79027909344502,1), (678572759,119784555933101,1),
  (687690000,29747029571377,1), (690254460,83000651317702,0), (696535319,74465210711951,1), (702406199,76576827519251,0),
  (702999000,49946384372002,0), (706877280,81966911135227,0), (709827300,16719268950502,1), (711299880,65382816232852,1),
  (725136300,36918623751127,1), (725622419,36905329352951,1), (726608880,85582171033477,1), (731575800,20393454465502,1),
  (742462319,41709500224451,0), (747463259,70650990201851,1), (754539300,113747229354877,0), (770820419,90744278892326,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_1 : {xs : List Point // Path 126109485376875 (420973319,18780502883201,0) xs} :=
  ⟨arc21_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_1_ok : Path 126109485376875 (420973319,18780502883201,0) arc21_1 := checkedArc21_1.property

private def arc21_2 : List Point := [
  (787776959,36293889423851,0), (793783919,74366423648576,0), (803445599,105401852748251,0), (825471000,85431737400127,0),
  (826409099,89023997504501,1), (835677000,56861478808252,1), (849080880,121067524061602,0), (849372599,72646142260751,1),
  (869369760,104946977344327,1), (872044380,88311813574102,0), (872336099,56268287017001,0), (875908199,22893857553626,0),
  (909077699,55285615702376,0), (941503500,11332774337002,0), (947943000,120917090428252,1), (955004699,22529905214876,1),
  (967130280,47027486615227,1), (970080300,107889329807377,1), (971552880,30443391712852,1), (972097319,4040433163826,0),
  (973458000,112546186637002,0), (977968199,6152049971126,1), (978220919,108967892425451,0), (994331819,74257237946951,1),
  (1000061759,16604067897476,1), (1014792300,78807804834877,1), (1017295319,57879382703201,1), (1018024319,97394208053201,1),
  (1023418919,36697356587951,1), (1023895199,99505824860501,1), (1024147919,76212181937951,1), (1045988759,109957842786851,1),
  (1046382419,20319501344201,0), (1054765919,96411536738576,0), (1063975500,46818127365127,1), (1069345919,3941646100451,0),
  (1089602280,82512839643352,0), (1100692919,63655826251076,1), (1105543199,111334275869876,0), (1107861300,37464552259252,1),
  (1108687500,17736602392627,1), (1109333880,86128099541602,1), (1115272919,97295420989826,0), (1124934599,2221364712626,0),
  (1132297380,53372389054102,0), (1137264300,114293157863002,1), (1152586260,37251842336827,1), (1155192959,26467176277601,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_2 : {xs : List Point // Path 126109485376875 (770820419,90744278892326,1) xs} :=
  ⟨arc21_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_2_ok : Path 126109485376875 (770820419,90744278892326,1) arc21_2 := checkedArc21_2.property

private def arc21_3 : List Point := [
  (1169583419,14522260519826,1), (1230819419,54920970121076,1), (1231159500,53221955420752,0), (1233711000,77606762117002,1),
  (1252660259,88666630969976,1), (1253296800,40194194799877,0), (1254769380,88857742082227,0), (1270622819,43347285748826,0),
  (1275045300,43868380314877,1), (1276746419,22165259633576,1), (1290367260,92936550165577,0), (1293586319,26969430505076,0),
  (1298008800,11112669827377,0), (1315820819,97186235288201,1), (1321944419,76004209172951,1), (1324228500,11878702845127,1),
  (1327278960,75782263265827,1), (1344907919,59626353929201,1), (1347192000,105232477734502,1), (1356183000,113092115145127,1),
  (1367477759,6777354751226,0), (1368114300,2525127739252,0), (1368940500,108906663249502,0), (1371504960,36050799618952,0),
  (1372818780,14817704635852,1), (1377533099,74283927785126,1), (1381105199,40909498321751,0), (1404068699,24531643078001,0),
  (1412826300,99553088143627,1), (1412839260,2312417816827,0), (1415513880,111786739423477,0), (1422181919,86584823592326,1),
  (1423460099,41528217297626,1), (1426787460,17913841404577,0), (1435789800,66797377656127,0), (1446423599,25150362053876,1),
  (1449750960,111267616293952,1), (1449995699,117885417967376,1), (1462009500,67563410673877,1), (1476681959,49396173618851,0),
  (1484973000,34807700186377,0), (1491412500,18282530900752,0), (1492350599,118504136943251,1), (1493964000,42667337597002,1),
  (1509285960,91735507447702,1), (1515022380,53918317562227,0), (1523221319,115409848821326,1), (1528858800,25454125080502,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_3 : {xs : List Point // Path 126109485376875 (1155192959,26467176277601,1) xs} :=
  ⟨arc21_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_3_ok : Path 126109485376875 (1155192959,26467176277601,1) arc21_3 := checkedArc21_3.property

private def arc21_4 : List Point := [
  (1530331380,74117672362852,1), (1550620260,57997125645577,0), (1552308419,77849967462326,0), (1568419319,43139312983826,0),
  (1569148319,82654138333826,1), (1574149259,111595628311226,1), (1574542919,21957286868576,0), (1592111819,66276283090076,1),
  (1597982699,68387899897376,0), (1598235419,45094256974826,0), (1622754000,90492408015127,0), (1631757960,1111375098952,1),
  (1633071780,105987765492727,1), (1639399500,45396980137627,1), (1643039759,62462062579976,1), (1643433419,98933206514201,1),
  (1654708500,65596334938252,0), (1660273319,103737377385701,0), (1666003259,46084207336226,1), (1673092260,93482478673702,0),
  (1674294300,28183767621127,0), (1683353459,28104961801976,0), (1697743919,16160046044201,0), (1699022099,97212925126376,1),
  (1702594199,63838495663001,0), (1706316959,11727106558226,1), (1732967460,43572481286452,0), (1743670919,109513820933576,1),
  (1744949099,64457214638876,0), (1745226000,125977761043252,1), (1754229960,36596728127077,0), (1768189500,93222050555752,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_4 : {xs : List Point // Path 126109485376875 (1528858800,25454125080502,1) xs} :=
  ⟨arc21_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_4_ok : Path 126109485376875 (1528858800,25454125080502,1) arc21_4 := checkedArc21_4.property

private def cycle21 : Orbit := (126109485376875, 93222050555752, (arc21_0 ++ (arc21_1 ++ (arc21_2 ++ (arc21_3 ++ arc21_4)))))

set_option maxRecDepth 4096 in
private lemma cycle21_ok : OrbitValid cycle21 :=
  ⟨by decide, by decide, (joinPath arc21_0_ok (joinPath arc21_1_ok (joinPath arc21_2_ok (joinPath arc21_3_ok arc21_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc22_0 : List Point := [
  (4742280,84926746405208,0), (5694959,218864198378179,1), (9845280,97301125922708,0), (11323919,55238891057704,0),
  (12498959,227113784723179,0), (12544319,14370702196204,0), (16311960,14876409698858,0), (17672760,113458966521608,0),
  (21076319,51182844438079,0), (21529919,67613270575204,0), (22113000,202216877087933,0), (24111000,154127026529183,0),
  (24904919,45237904437079,0), (25912199,119156380518529,1), (26177760,134082932384108,0), (26946000,2197144675433,0),
  (27880319,59432430783079,1), (29143800,235146475915058,0), (29554319,34994668058704,0), (29692199,17869792616029,0),
  (30618000,222840842950433,1), (31695599,30885806627029,0), (32192759,166296000946429,0), (33976800,35126743502558,0),
  (35451000,22821110537933,1), (38996759,174545587291429,1), (39123000,5258003101058,0), (39785760,167081277764108,0),
  (41121000,195374958254183,1), (41914919,65861870299579,1), (42481800,55750709365058,1), (42481919,145951604398954,1),
  (42922199,139780346381029,0), (48265319,57681030507454,0), (49610880,40218571518833,0), (51256800,50561981445683,1),
  (56089800,88749054745058,0), (56795760,208329209489108,0), (58924919,86485836162079,0), (59491919,166575570261454,0),
  (59932199,160404312243529,1), (63601319,102742759094329,0), (64594800,109373020607558,0), (65275319,78304996369954,0),
  (67913759,209606329257679,1), (71723880,93840882761333,0), (74260919,131547564748954,1), (76501919,187199536123954,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_0 : {xs : List Point // Path 238206805711875 (0,148594565845433,0) xs} :=
  ⟨arc22_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_0_ok : Path 238206805711875 (0,148594565845433,0) arc22_0 := checkedArc22_0.property

private def arc22_1 : List Point := [
  (77622599,86570514455779,1), (81327960,40198056674483,1), (84426599,94820100800779,1), (84923759,230230295120179,0),
  (92518319,137803501060579,0), (92971919,154233927197704,1), (94645919,129796164473329,0), (94895280,65333978835833,1),
  (95212919,209885898572704,1), (100996319,121615324681204,0), (101933759,12647455270804,1), (103177919,166608306715204,0),
  (103400280,85957944698333,1), (111655919,150420130335829,1), (111905280,106581910560833,1), (111945960,114444333779483,0),
  (111996000,208436803300433,0), (115668000,190873695863558,1), (117666000,142783845304808,0), (118371960,24157194336983,1),
  (120501000,229060769162933,1), (120644759,35333817719554,0), (126171000,163407811167308,0), (128239319,181113829371829,1),
  (130366919,173106492784579,1), (131979960,57155539716983,0), (133340760,155738096539733,1), (134018280,160204221803333,0),
  (134109000,23852308831058,1), (134676000,184031777029808,0), (136306800,18594834358808,0), (136717319,164925652992454,1),
  (137511000,32101895176058,1), (138898919,209918635026454,1), (139779000,196406156547308,1), (141139800,56781907658183,1),
  (141845760,176362062402233,1), (142614000,44476274693558,0), (146286000,26913167256683,0), (146877959,151836309325054,1),
  (146923319,177300032509954,1), (147061199,160175157067279,1), (147376919,193730458647079,1), (147943919,35613387034579,1),
  (148284000,217030122409808,1), (149064599,173191171078279,0), (149644800,77405873520683,1), (150350760,196986028264733,0)
]

set_option maxRecDepth 4096 in
private def checkedArc22_1 : {xs : List Point // Path 238206805711875 (76501919,187199536123954,1) xs} :=
  ⟨arc22_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_1_ok : Path 238206805711875 (76501919,187199536123954,1) arc22_1 := checkedArc22_1.property

private def arc22_2 : List Point := [
  (154664759,76581749444554,1), (162259319,222361761096829,0), (165278880,82497701536958,1), (165588959,174522671773804,0),
  (166074599,193815136940779,0), (166654800,118653805245683,0), (173375759,99268111893304,1), (173783880,103121667399458,1),
  (174619919,15022157625829,0), (174882960,28854875450108,1), (175429800,113465077326308,1), (177301199,64502870982904,1),
  (178886880,115496046916958,1), (181423919,23271743970829,0), (182288880,123745633261958,1), (182644319,220610360821204,1),
  (183084599,214439102803279,1), (183097919,237040786958329,0), (188490960,61853220830108,1), (190385759,119892077755804,1),
  (192213000,138282582914183,0), (193870919,91298094863329,0), (195896880,156743978641958,0), (196955280,74614763473958,1),
  (199654319,3027520971829,0), (201795599,237125465252029,1), (210340919,58332485937079,0), (210563280,107613108853958,1),
  (217029960,25188392630108,1), (218365319,25713883420579,0), (218390760,123770949452858,1), (218805599,19542625402654,1),
  (219159000,230091967456058,1), (219302759,154952819722054,0), (225534960,45812358492608,1), (226895760,144394915315358,1),
  (227350919,78956451799579,0), (227664000,12509127606683,1), (229024919,54518689075204,0), (229591919,134608423174579,0),
  (233334000,185062975322933,1), (234694800,45438726433808,1), (235400760,165018881177858,0), (236169000,33133093469183,0),
  (240503760,177393260695358,0), (243199800,66062692296308,1), (246601919,155232389037079,0), (246871800,48499584859433,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_2 : {xs : List Point // Path 238206805711875 (150350760,196986028264733,0) xs} :=
  ⟨arc22_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_2_ok : Path 238206805711875 (150350760,196986028264733,0) arc22_2 := checkedArc22_2.property

private def arc22_3 : List Point := [
  (248302800,78437071813808,0), (248743199,151123527605404,1), (249008760,198017226557858,0), (250328880,50530554450083,0),
  (250711319,91399577869954,1), (253449000,48568331412308,0), (254526599,62852953713904,0), (260479800,81497930239433,0),
  (261827759,206512734378304,1), (263071919,122266780110829,0), (263936880,83528899830083,0), (264292319,81398591249329,1),
  (264745919,97829017386454,0), (265312800,119685003538808,0), (265312919,177918751485829,1), (265753199,171747493467904,0),
  (271096319,89648177594329,0), (273817800,140308969401308,0), (279628319,126460319836204,0), (280081919,142890745973329,0),
  (280946880,124776831555083,1), (281755919,118452983248954,0), (283443599,97913695680154,0), (289451880,145400797417583,1),
  (293574960,210804085392608,1), (298450199,105521647531654,0), (299376000,159937747069808,1), (299967959,99245196375679,0),
  (300013319,124708919560579,0), (300453599,118537661542654,1), (301474199,215057821779154,1), (302079960,231428051255108,1),
  (307881000,180561712932308,1), (309879000,132471862373558,1), (310584960,13845211405733,1), (315687960,26219590923233,1),
  (315802919,186201074284579,1), (316386000,201185678794808,0), (316977959,119869162238179,0), (317023319,145332885423079,1),
  (317161199,128208009980404,1), (317476919,161763311560204,1), (319744800,13471579346933,1), (321489000,213560058312308,1),
  (324764759,44614602357679,0), (324891000,221809644657308,1), (325553760,145426113608483,1), (326322000,13540325899808,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_3 : {xs : List Point // Path 238206805711875 (246871800,48499584859433,1) xs} :=
  ⟨arc22_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_3_ok : Path 238206805711875 (246871800,48499584859433,1) arc22_3 := checkedArc22_3.property

private def arc22_4 : List Point := [
  (326889000,173719794098558,0), (328519800,8282851427558,0), (329994000,234184024174808,0), (331992000,186094173616058,1),
  (334058760,166050079470983,0), (334171199,148831975842904,0), (334827000,34164291762308,0), (335053919,24270205810204,0),
  (335688959,142555524686929,1), (336174599,161847989853904,1), (338499000,16601184325433,1), (349002000,227342105341058,1),
  (350362800,87717856451933,1), (352698959,163179490549429,0), (353184599,182471955716404,0), (354034800,70154749015058,0),
  (354205199,40785310241029,1), (358590960,236125732368233,0), (360485759,87924930668929,1), (361729919,3678976401454,1),
  (363970919,59330947776454,0), (367095960,18542892518858,1), (368533919,11928562746454,1), (369892199,192142304154154,1),
  (370774919,67580534121454,0), (371099880,105184063985708,1), (375600960,39166858381358,0), (379604880,125808029848208,1),
  (380098199,204516683671654,0), (383122199,75846052207279,1), (388905599,225782284027654,1), (392931000,148594565845433,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_4 : {xs : List Point // Path 238206805711875 (326322000,13540325899808,1) xs} :=
  ⟨arc22_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_4_ok : Path 238206805711875 (326322000,13540325899808,1) arc22_4 := checkedArc22_4.property

private def cycle22 : Orbit := (238206805711875, 148594565845433, (arc22_0 ++ (arc22_1 ++ (arc22_2 ++ (arc22_3 ++ arc22_4)))))

set_option maxRecDepth 4096 in
private lemma cycle22_ok : OrbitValid cycle22 :=
  ⟨by decide, by decide, (joinPath arc22_0_ok (joinPath arc22_1_ok (joinPath arc22_2_ok (joinPath arc22_3_ok arc22_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc23_0 : List Point := [
  (131414519,591102294820538,1), (133092839,1881860072980388,1), (133358519,993564257223038,0), (135496919,1007500165584413,1),
  (135671879,1729757342650838,1), (157587239,92524794749888,0), (188062679,999256471801088,0), (188470919,1255282384018163,1),
  (194328839,1696244380217888,0), (196732919,821884472821913,0), (196907879,1544141649888338,1), (198676919,1224346435224413,0),
  (218823239,2050770353394263,1), (219088919,1162474537636913,0), (224946839,1603436533836638,1), (225212519,715140718079288,0),
  (229294919,1131538588843163,0), (249298679,813640779038588,0), (249441239,1957962507013013,0), (252843239,518409689810513,0),
  (255564839,1510628687455388,0), (255830519,622332871698038,1), (257968919,636268780059413,0), (259912919,1038730742461913,1),
  (284504519,127063062914288,1), (286182839,1417820841074138,1), (288761879,1265718110744588,0), (290530919,945922896080663,1),
  (310534679,628025086276088,0), (310942919,884050998493163,0), (315122519,34255216533038,0), (317066519,436717178935538,1),
  (319379879,1172910264363338,0), (321148919,853115049699413,0), (776336519,1188460734623663,0), (778474919,1202396642985038,1),
  (800830919,1542986707800038,1), (805010519,693190925839913,0), (806688839,1983948703999763,1), (809092919,1109588796603788,0),
  (809267879,1831845973670213,0), (831183239,194613425769263,1), (831448919,1450178861418788,1), (837306839,1891140857618513,1),
  (837572519,1002845041861163,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_0 : {xs : List Point // Path 2143861251406875 (0,1,0) xs} :=
  ⟨arc23_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_0_ok : Path 2143861251406875 (0,1,0) arc23_0 := checkedArc23_0.property

private def arc23_1 : List Point := [
  (868190519,910037195479913,0), (870328919,923973103841288,0), (872272919,1326435066243788,0), (892276679,1008537256439213,0),
  (892684919,1264563168656288,0), (895821239,713306167211138,0), (896864519,414767386696163,0), (898542839,1705525164856013,1),
  (901121879,1553422434526463,0), (902890919,1233627219862538,0), (922894679,915729410057963,1), (923037239,2060051138032388,1),
  (923302919,1171755322275038,0), (929160839,1612717318474763,1), (929426519,724421502717413,0), (931564919,738357411078788,1),
  (931739879,1460614588145213,1), (933508919,1140819373481288,0), (960044519,631613656336163,0), (962357879,1367806741763963,0),
  (964126919,1048011527100038,0), (1417370519,980895249621788,0), (1421452919,1397293120385663,0), (1443400679,1481857272983588,1),
  (1446945239,1186626183755513,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_1 : {xs : List Point // Path 2143861251406875 (837572519,1002845041861163,1) xs} :=
  ⟨arc23_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_1_ok : Path 2143861251406875 (837572519,1002845041861163,1) arc23_1 := checkedArc23_1.property

private def arc23_2 : List Point := [
  (2539009919,153667978876913,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_2 : {xs : List Point // Path 2143861251406875 (1446945239,1186626183755513,1) xs} :=
  ⟨arc23_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_2_ok : Path 2143861251406875 (1446945239,1186626183755513,1) arc23_2 := checkedArc23_2.property

private def arc23_3 : List Point := [
  (2539184879,875925155943338,0), (2567489519,46924224134288,1), (2569627919,60860132495663,1), (2569802879,783117309562088,1),
  (3024815519,396205817419913,1), (3028897919,812603688183788,1), (3029072879,1534860865250213,0), (3030841919,1215065650586288,0),
  (3050988239,2041489568756138,0), (3051253919,1153193752998788,0), (3057111839,1594155749198513,1), (3081463679,804359994400463,1),
  (3081606239,1948681722374888,1), (3081871919,1060385906617538,0), (3085008239,509128905172388,0), (3090133919,626987995421288,0),
  (3090308879,1349245172487713,1), (3112081679,711552148019213,1), (3112489919,967578060236288,0), (3115626239,416321058791138,1),
  (3118347839,1408540056436013,1), (3118613519,520244240678663,1), (3120751919,534180149040038,1), (3142842239,1763066029612388,1),
  (3146244239,323513212409888,0), (3148965839,1315732210054763,0), (3149231519,427436394297413,1), (3151369919,441372302658788,0),
  (3151544879,1163629479725213,0), (3153313919,843834265061288,0), (3173725919,781962367473788,1), (3177905519,2076027836920538,0),
  (3179583839,1222924363673513,0), (3179849519,334628547916163,1), (3204078239,1577450336849888,0), (3204343919,689154521092538,0),
  (3207480239,137897519647388,0), (3210201839,1130116517292263,1), (3210467519,241820701534913,0), (3212605919,255756609896288,1),
  (3214549919,658218572298788,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_3 : {xs : List Point // Path 2143861251406875 (2539009919,153667978876913,1) xs} :=
  ⟨arc23_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_3_ok : Path 2143861251406875 (2539009919,153667978876913,1) arc23_3 := checkedArc23_3.property

private def arc23_4 : List Point := [
  (3536379000,1,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_4 : {xs : List Point // Path 2143861251406875 (3214549919,658218572298788,1) xs} :=
  ⟨arc23_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_4_ok : Path 2143861251406875 (3214549919,658218572298788,1) arc23_4 := checkedArc23_4.property

private def cycle23 : Orbit := (2143861251406875, 1, (arc23_0 ++ (arc23_1 ++ (arc23_2 ++ (arc23_3 ++ arc23_4)))))

set_option maxRecDepth 4096 in
private lemma cycle23_ok : OrbitValid cycle23 :=
  ⟨by decide, by decide, (joinPath arc23_0_ok (joinPath arc23_1_ok (joinPath arc23_2_ok (joinPath arc23_3_ok arc23_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc24_0 : List Point := [
  (22015919,1137283309416928,1), (29500200,1950403185790406,1), (30618000,837651839083406,0), (40386719,1966985456065303,1),
  (50190840,1213447995719306,1), (57736919,1440455607595678,0), (59450879,920835769783603,0), (80808840,1120640149338056,1),
  (90736200,1764787493027906,0), (104878919,688417423823803,1), (111426840,1027832302956806,0), (118972919,1347647761214428,1),
  (142044840,935024456575556,1), (144487919,951667616654428,1), (166114919,595609577442553,0), (179732520,1180593036006731,0),
  (180208919,1254839914833178,1), (205723919,858859770273178,0), (210000719,1029331579530928,1), (224094719,1688561916921553,1),
  (227350919,502801731061303,1), (285330719,1595754070540303,1), (303895919,1458722548788178,0), (349822919,317186038298803,1),
  (356908799,1954157349298828,1), (407802719,1410138377777803,1), (410184000,1796960879773406,1), (418144799,1861349502917578,1),
  (433453799,766216915618828,0), (440802000,1704153033392156,1), (471420000,1611345187010906,0), (489888000,1589395394771531,0),
  (502038000,1518537340629656,0), (516180719,565292347624678,0), (520885199,1181583588089578,0), (531489719,1614021011732803,0),
  (550006200,372669797309156,0), (551124000,1403779702009031,1), (581742000,1310971855627781,1), (582121199,1088775741708328,1),
  (601314840,1686768012263681,0), (611242200,187054104546656,0), (612360000,1218164009246531,0), (617161799,487793376475078,0),
  (641860200,94246258165406,1), (662550840,1501152319501181,1), (673596000,1032548316484031,0), (678397799,394985530093828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_0 : {xs : List Point // Path 2143861251406875 (0,930459685464656,0) xs} :=
  ⟨arc24_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_0_ok : Path 2143861251406875 (0,930459685464656,0) arc24_0 := checkedArc24_0.property

private def arc24_1 : List Point := [
  (693168840,1408344473119931,1), (703096200,2052491816809781,1), (716036879,878556639765478,0), (721564200,2030542024570406,1),
  (723786840,1315536626738681,1), (733714200,1959683970428531,1), (734407679,1708258786413853,1), (739633799,302177683712578,1),
  (754404840,1222728780357431,0), (856879679,1522643093651353,0), (874654200,1566502792664156,0), (899744879,600133100621728,0),
  (901445879,716658507744853,0), (918115679,1429835247270103,1), (925246919,840298200996928,0), (962681879,623850661363603,1),
  (979351679,1337027400888853,1), (986482919,747490354615678,0), (1023917879,531042814982353,0), (1040587679,1244219554507603,1),
  (1047718919,654682508234428,0), (1132866000,1784291872172156,1), (1146389879,345427122219853,1), (1161698879,1394155786327978,1),
  (1170190919,469066815471928,0), (1194102000,1598676179409656,0), (1231426919,376258969090678,1), (1255338000,1413060486647156,0),
  (1268362919,1068929593986928,0), (1274910840,1788856643283056,1), (1282456919,1728159931377553,1), (1305528840,1696048796901806,0),
  (1326342719,18020682059053,0), (1336684799,469231807198828,0), (1343692919,1635352084996303,0), (1352816640,1600353595299806,1),
  (1354102920,145888668685106,0), (1362880199,977406326050828,1), (1364542200,81577250564156,1), (1366764840,1510433104139306,0),
  (1372269719,1020345422976553,0), (1383434640,1507545748918556,1), (1384720920,53080822303856,1), (1390834919,883313901224428,1),
  (1397382840,1417625257758056,1), (1404928919,1542544238615053,0), (1410372000,1623719566528406,1), (1414052640,1414737902537306,0)
]

set_option maxRecDepth 4096 in
private def checkedArc24_1 : {xs : List Point // Path 2143861251406875 (678397799,394985530093828,1) xs} :=
  ⟨arc24_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_1_ok : Path 2143861251406875 (678397799,394985530093828,1) arc24_1 := checkedArc24_1.property

private def arc24_2 : List Point := [
  (1424116199,884598479669578,1), (1440990000,1530911720147156,1), (1448814719,1976266240703428,0), (1459156799,283616114436328,1),
  (1466164919,1449736392233803,1), (1471608000,1438103873765906,0), (1475288640,1229122209774806,0), (1495956719,1224228056931553,0),
  (1510050719,1883458394322178,1), (1513306919,697698208461928,0), (1517632200,1761399270064781,0), (1532844000,1252488181003406,1),
  (1548250200,1668591423683531,1), (1563462000,1159680334622156,0), (1581628799,98000421673828,0), (1619267879,581571531345478,1),
  (1623133199,1654903604633953,0), (1632522719,1697842701559678,1), (1680503879,488763684964228,1), (1693758719,1605034855178428,0),
  (1775844000,1979188349572781,1), (1802136719,760188825025303,0), (1802975879,303147992201728,0), (1806462000,1886380503191531,0),
  (1817795520,503095757423606,1), (1843990920,804824377991981,0), (1848413520,410287911042356,1), (1863372719,667380978644053,0),
  (1867698000,1700764810429031,0), (1905226920,619208685229481,0), (1925447879,117532299439228,0), (1928934000,1515149117666531,0),
  (1966462920,433592992466981,0), (2038138200,183665881583531,1), (2057030640,1609634379937931,0), (2063215919,1616790515720053,1),
  (2081599679,1810347417433228,1), (2083968000,1725808197547781,1), (2104658640,988853007476681,0), (2114586000,1633000351166531,1),
  (2129992200,2049103593846656,0), (2135276640,896045161095431,1), (2142835679,1717539571051978,0), (2196512640,710429468332931,1),
  (2206440000,1354576812022781,0), (2257748640,524813775570431,0)
]

set_option maxRecDepth 4096 in
private def checkedArc24_2 : {xs : List Point // Path 2143861251406875 (1414052640,1414737902537306,0) xs} :=
  ⟨arc24_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_2_ok : Path 2143861251406875 (1414052640,1414737902537306,0) arc24_2 := checkedArc24_2.property

private def arc24_3 : List Point := [
  (2265307679,1531923878289478,1), (2272438919,942386832016303,1), (2308159919,1245559130195053,1), (2309873879,725939292382978,1),
  (2326543679,1439116031908228,1), (2333674919,849578985635053,1), (2341159200,1374994538226656,0), (2418822000,30223575566531,1),
  (2430631919,1059943437432553,0), (2460773520,697992234824231,0), (2474517719,1493665439520928,0), (2486968920,999720855392606,0),
  (2517382919,571155446491303,1), (2522009520,512376542061731,1), (2535753719,1400857593139678,0), (2539009919,215097407279428,0),
  (2548204920,814105162630106,1), (2554318919,1263826071387553,1), (2568753000,1685591464115906,0), (2583245520,326760849299231,0),
  (2596989719,1308049746758428,0), (2600245919,122289560898178,1), (2615554919,1171018225006303,1), (2622640799,664128284599453,1),
  (2640058920,535681623486356,1), (2648836199,1172302803451453,0), (2650498200,471370205365406,0), (2658225719,1215241900377178,1),
  (2670676920,442873777105106,0), (2691225000,1314360078590906,0), (2696328000,2013512521329656,0), (2700008640,1804530857338556,1),
  (2726946000,1920704674948406,0), (2738026919,985402532243803,0), (2745112799,478512591836953,0), (2747636640,1183749484877306,0),
  (2752461000,1128744385828406,0), (2771308199,986687110688953,1), (2788182000,1735088982185906,1), (2808872640,998133792114806,0),
  (2818800000,1642281135804656,1), (2839490640,905325945733556,0), (2843148719,1326316687950928,1), (2860498919,799786839481303,0),
  (2892283200,1848314554771031,1), (2893780199,801071417926453,0), (2905223879,776468008746103,1), (2922901200,1755506708389781,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_3 : {xs : List Point // Path 2143861251406875 (2257748640,524813775570431,0) xs} :=
  ⟨arc24_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_3_ok : Path 2143861251406875 (2257748640,524813775570431,0) arc24_3 := checkedArc24_3.property

private def arc24_4 : List Point := [
  (2928820799,200089052693203,0), (2953519200,1662698862008531,1), (2984137200,1569891015627281,1), (2990056799,107281206311953,1),
  (3026856719,1047893148807178,1), (3027695879,590852315983603,1), (3046066679,1420554462631978,1), (3088931879,498044469602353,0),
  (3160564920,1101809486411981,0), (3164987520,707273019462356,0), (3168538679,1234938769869478,1), (3195605520,614465173081106,0),
  (3229774679,1142130923488228,1), (3251132640,133989622476056,1), (3252418920,823385947268231,1), (3272967000,1694872248754031,1),
  (3283036920,730578100886981,1), (3291010679,1049323077106978,1), (3303585000,1602064402372781,1), (3313654920,637770254505731,1),
  (3334203000,1509256555991531,1), (3352246679,956515230725728,0), (3364821000,1416448709610281,0), (3395439000,1323640863229031,0),
  (3421232640,1285838115896681,0), (3443407200,177773319908531,1), (3471643919,1626071300358178,0), (3497158919,1230091155798178,0),
  (3513086640,1007414576752931,1), (3518785919,874033116586303,1), (3525333840,1399063688481806,0), (3532879919,1533263453976928,0),
  (3535261200,2043211032171656,0), (3536379000,930459685464656,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_4 : {xs : List Point // Path 2143861251406875 (2922901200,1755506708389781,1) xs} :=
  ⟨arc24_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_4_ok : Path 2143861251406875 (2922901200,1755506708389781,1) arc24_4 := checkedArc24_4.property

private def cycle24 : Orbit := (2143861251406875, 930459685464656, (arc24_0 ++ (arc24_1 ++ (arc24_2 ++ (arc24_3 ++ arc24_4)))))

set_option maxRecDepth 4096 in
private lemma cycle24_ok : OrbitValid cycle24 :=
  ⟨by decide, by decide, (joinPath arc24_0_ok (joinPath arc24_1_ok (joinPath arc24_2_ok (joinPath arc24_3_ok arc24_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20, cycle21, cycle22, cycle23, cycle24]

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
    (fun _ h => nomatch h))))))))))))))))))))))))))

private def lifts : List ℕ := [783645, 783699, 792435, 793095, 793149, 933585, 934845, 934899, 935445, 941663, 941745, 943553, 951069, 951113, 951195, 952163, 953745, 953799, 960519, 960645, 961613, 962453, 962535, 963195, 970013, 971063, 971903, 971985, 972645, 972699, 973245, 979545, 980835, 981353, 981435, 988913, 988995, 989963, 990803, 990885, 991545, 992145, 1132035, 1132553, 1132635, 1133295, 1133349, 1140113, 1149519, 1149645, 1151453, 1152195, 1152249, 1152795, 1159013, 1159095, 1160903, 1160985, 1162245, 1168419, 1168463, 1169513, 1170353, 1170435, 1171095, 1171695, 1179285, 1179803, 1180599, 1181145, 1187319, 1187445, 1188735, 1189335, 1190049, 1190595, 1331085, 1331745, 1338645, 1339935, 1340453, 1341195, 1341249, 1348013, 1348095, 1349903, 1349985, 1359435, 1360095, 1360695, 1366869, 1366995, 1367963, 1368285, 1368803, 1369599, 1370145, 1376319, 1376363, 1376445, 1378253, 1378335, 1378995, 1379049, 1379595, 1387785, 1388499, 1389045, 1528935, 1530195, 1536969, 1538063]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [783645, 783699, 792435, 793095, 793149, 933585, 934845, 934899, 935445, 941663, 941745, 943553, 951069, 951113, 951195, 952163]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows22 cycles batch0 [
  [(0,0,0), (0,0,1), (1,0,2), (2,0,20), (7,0,98), (18,0,79), (8,0,204), (16,0,63), (21,0,96), (13,0,26), (5,0,126), (3,0,127), (10,0,79), (9,0,78), (20,0,92), (19,0,90), (12,0,208), (11,0,202), (17,0,35), (22,0,110), (24,0,158), (23,0,71), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,1,26), (7,73,72), (18,19,95), (8,2,209), (16,71,137), (21,106,207), (14,0,5), (5,45,6), (3,22,150), (10,213,67), (9,149,216), (20,88,193), (19,67,160), (12,34,14), (11,121,100), (17,120,153), (22,148,26), (24,85,25), (23,0,72), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,10,14), (7,22,41), (18,123,38), (8,14,27), (16,38,114), (21,59,156), (13,69,102), (5,63,105), (3,114,152), (10,216,84), (9,100,176), (20,41,127), (19,119,211), (12,182,201), (11,17,29), (17,98,137), (22,187,80), (24,149,89), (23,0,73), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,21,14), (7,90,27), (18,73,194), (8,20,38), (16,210,70), (21,65,162), (13,50,88), (5,100,136), (3,136,11), (10,195,49), (9,109,188), (20,5,99), (19,6,104), (12,29,48), (11,213,7), (17,85,128), (22,117,4), (24,3,164), (23,0,74), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,22,20), (7,55,3), (18,91,12), (8,23,41), (16,64,144), (21,175,53), (14,14,25), (5,139,20), (3,151,29), (10,184,42), (9,37,114), (20,93,201), (19,69,165), (12,59,77), (11,109,131), (17,217,36), (22,35,153), (24,91,28), (23,0,75), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,12,26), (7,49,56), (18,112,133), (8,144,10), (16,154,187), (21,89,23), (13,60,13), (5,89,121), (3,91,124), (10,222,35), (9,3,42), (20,2,170), (19,156,96), (12,153,30), (11,137,8), (17,67,197), (22,144,72), (24,52,19), (23,0,76), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,6,23), (7,30,76), (18,122,154), (8,59,154), (16,127,156), (21,203,139), (13,31,92), (5,106,142), (3,139,15), (10,140,167), (9,103,124), (20,87,34), (19,31,181), (12,173,53), (11,57,156), (17,125,34), (22,190,123), (24,32,220), (23,0,77), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,109,53), (18,146,163), (8,61,157), (16,197,15), (21,91,25), (14,6,30), (5,144,29), (3,153,36), (10,130,161), (9,23,57), (20,188,117), (19,105,39), (12,211,81), (11,189,56), (17,33,151), (22,111,45), (24,122,82), (23,0,78), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,22,20), (7,55,3), (18,182,12), (8,184,60), (16,141,173), (21,85,20), (13,117,66), (5,81,133), (3,160,48), (10,73,105), (9,172,200), (20,208,148), (19,14,158), (12,129,10), (11,19,108), (17,198,96), (22,81,13), (24,161,132), (23,0,79), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,102,110), (18,25,88), (8,178,69), (16,124,164), (21,189,126), (15,0,33), (6,0,36), (4,0,37), (10,53,99), (9,159,201), (20,106,64), (19,178,128), (12,206,98), (11,175,63), (17,136,50), (22,68,14), (24,135,112), (23,0,80), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,78,103), (18,27,92), (8,193,86), (16,211,28), (21,209,145), (13,39,112), (5,152,78), (3,32,126), (10,46,91), (9,160,202), (20,215,155), (19,15,162), (12,5,118), (11,78,209), (17,38,161), (22,78,32), (24,95,63), (23,0,81), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,21,14), (7,74,27), (18,34,108), (8,49,172), (16,76,121), (21,21,187), (15,28,3), (6,7,48), (4,17,3), (10,145,177), (9,186,221), (20,30,191), (19,93,38), (12,119,25), (11,169,68), (17,109,26), (22,139,94), (24,221,197), (23,0,82), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,109,53), (18,59,163), (8,134,64), (16,31,83), (21,17,184), (14,18,7), (5,148,159), (3,58,74), (10,121,166), (9,146,198), (20,79,24), (19,134,74), (12,180,109), (11,148,73), (17,54,190), (22,1,201), (24,121,86), (23,0,83), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,81,35), (18,97,2), (8,190,117), (16,115,169), (21,35,201), (15,25,4), (6,37,40), (4,45,50), (10,17,77), (9,46,101), (20,112,70), (19,180,131), (12,11,152), (11,163,86), (17,13,138), (22,179,146), (24,138,115), (23,0,84), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,58,32), (18,102,7), (8,213,145), (16,204,36), (21,51,220), (13,91,52), (5,83,97), (3,161,10), (10,5,66), (9,47,102), (20,218,171), (19,18,168), (12,31,174), (11,72,9), (17,124,42), (22,193,159), (24,98,66), (23,0,85), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,24,32), (7,66,19), (18,104,15), (8,191,126), (16,93,145), (21,161,108), (15,50,32), (6,1,6), (4,38,42), (10,13,71), (9,2,61), (20,54,213), (19,40,203), (12,212,138), (11,135,66), (17,22,150), (22,219,185), (24,84,61), (23,0,86), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows22_sound cycles_valid certificate0

private def batch1 : List ℕ := [953745, 953799, 960519, 960645, 961613, 962453, 962535, 963195, 970013, 971063, 971903, 971985, 972645, 972699, 973245, 979545]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows22 cycles batch1 [
  [(0,0,0), (0,0,1), (1,4,2), (2,15,11), (7,106,47), (18,63,179), (8,85,29), (16,112,167), (21,110,60), (13,14,103), (5,135,4), (3,76,99), (10,70,127), (9,84,130), (20,98,58), (19,34,196), (12,9,160), (11,43,211), (17,82,6), (22,182,154), (24,38,10), (23,0,87), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,16,17), (7,69,25), (18,85,200), (8,88,34), (16,189,24), (21,3,165), (14,3,33), (5,18,48), (3,85,115), (10,57,120), (9,222,60), (20,198,136), (19,109,48), (12,38,195), (11,174,105), (17,214,130), (22,104,70), (24,126,100), (23,0,88), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,87,94), (18,130,86), (8,156,109), (16,26,90), (21,86,34), (14,39,27), (5,79,9), (3,28,110), (10,83,148), (9,30,94), (20,82,36), (19,135,80), (12,209,165), (11,138,99), (17,139,65), (22,120,100), (24,123,97), (23,0,89), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,1,26), (7,40,72), (18,168,125), (8,9,192), (16,198,40), (21,117,67), (13,28,118), (5,24,108), (3,131,53), (10,199,40), (9,147,207), (20,1,177), (19,19,174), (12,57,16), (11,61,30), (17,219,134), (22,71,57), (24,102,69), (23,0,90), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,12,26), (7,49,56), (18,171,133), (8,211,182), (16,87,150), (21,8,182), (15,13,2), (6,38,13), (4,30,4), (10,204,45), (9,113,177), (20,62,222), (19,43,208), (12,12,202), (11,128,90), (17,103,32), (22,106,90), (24,90,64), (23,0,91), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,36,110), (18,177,150), (8,76,55), (16,65,131), (21,155,107), (15,22,8), (6,21,56), (4,57,33), (10,72,138), (9,169,7), (20,48,205), (19,103,47), (12,166,140), (11,151,122), (17,70,218), (22,132,122), (24,5,201), (23,0,92), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,18,103), (18,184,153), (8,95,71), (16,153,2), (21,179,124), (13,82,57), (5,44,141), (3,24,122), (10,63,132), (9,170,8), (20,129,84), (19,143,87), (12,186,155), (11,58,36), (17,193,107), (22,142,126), (24,187,153), (23,0,93), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,3,5), (7,84,85), (18,135,99), (8,102,79), (16,108,172), (21,185,132), (13,63,46), (5,68,16), (3,42,148), (10,34,103), (9,184,28), (20,101,68), (19,35,202), (12,36,7), (11,34,13), (17,176,95), (22,66,54), (24,39,15), (23,0,94), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,27,17), (7,43,9), (18,32,30), (8,4,3), (16,105,182), (21,168,118), (15,19,10), (6,49,46), (4,25,23), (10,174,26), (9,31,106), (20,125,81), (19,187,139), (12,63,62), (11,145,144), (17,192,113), (22,176,175), (24,140,119), (23,0,95), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,0,20), (7,28,98), (18,40,44), (8,7,12), (16,82,157), (21,75,29), (15,41,34), (6,17,18), (4,13,14), (10,170,24), (9,211,69), (20,67,8), (19,44,218), (12,39,42), (11,115,116), (17,204,127), (22,214,216), (24,96,67), (23,0,96), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,20,35), (18,45,58), (8,92,98), (16,58,135), (21,4,180), (15,52,43), (6,54,3), (4,41,48), (10,36,122), (9,54,121), (20,52,217), (19,106,53), (12,190,203), (11,140,146), (17,160,86), (22,15,22), (24,8,203), (23,0,97), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,111,32), (18,51,65), (8,113,120), (16,149,8), (21,22,200), (13,19,5), (5,137,155), (3,154,7), (10,28,109), (9,55,123), (20,143,90), (19,145,100), (12,215,220), (11,50,55), (17,63,210), (22,31,34), (24,190,157), (23,0,98), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,24,32), (7,66,19), (18,3,15), (8,121,136), (16,101,180), (21,30,208), (13,2,111), (5,7,30), (3,6,23), (10,215,81), (9,67,140), (20,108,74), (19,37,207), (12,61,72), (11,26,33), (17,51,199), (22,177,181), (24,43,21), (23,0,99), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,31,103), (18,22,28), (8,125,141), (16,178,30), (21,141,94), (14,1,38), (5,50,64), (3,26,49), (10,208,68), (9,206,68), (20,206,169), (19,116,62), (12,88,94), (11,154,161), (17,170,97), (22,99,103), (24,129,111), (23,0,100), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,91,53), (18,66,82), (8,31,45), (16,120,196), (21,137,90), (13,100,87), (5,153,14), (3,34,55), (10,162,3), (9,137,213), (20,10,187), (19,22,184), (12,13,24), (11,204,219), (17,114,45), (22,69,73), (24,172,145), (23,0,101), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,10,14), (7,6,41), (18,111,160), (8,47,74), (16,191,49), (21,38,215), (13,12,10), (5,55,130), (3,66,144), (10,139,214), (9,126,214), (20,16,196), (19,23,190), (12,100,131), (11,48,74), (17,175,102), (22,67,92), (24,108,73), (23,0,102), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows22_sound cycles_valid certificate1

private def batch2 : List ℕ := [980835, 981353, 981435, 988913, 988995, 989963, 990803, 990885, 991545, 992145, 1132035, 1132553, 1132635, 1133295, 1133349, 1140113]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows22 cycles batch2 [
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,63,35), (18,64,116), (8,8,50), (16,128,213), (21,213,158), (13,99,94), (5,91,15), (3,92,17), (10,59,153), (9,83,162), (20,39,207), (19,164,130), (12,70,99), (11,85,130), (17,76,16), (22,18,42), (24,59,34), (23,0,103), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,6,23), (7,1,76), (18,120,173), (8,110,161), (16,50,142), (21,73,28), (15,15,12), (6,32,5), (4,32,6), (10,217,94), (9,150,16), (20,59,4), (19,107,59), (12,219,43), (11,133,177), (17,37,188), (22,127,151), (24,11,208), (23,0,104), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,1,26), (7,89,72), (18,126,178), (8,137,180), (16,143,16), (21,95,44), (13,70,68), (5,69,2), (3,117,51), (10,211,86), (9,152,18), (20,150,97), (19,148,108), (12,18,64), (11,44,79), (17,143,79), (22,138,161), (24,192,163), (23,0,105), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,3,5), (7,10,85), (18,175,72), (8,42,103), (16,95,193), (21,82,42), (15,11,17), (6,2,55), (4,1,53), (10,118,203), (9,10,111), (20,142,95), (19,193,152), (12,106,169), (11,123,195), (17,142,84), (22,169,209), (24,142,127), (23,0,106), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,31,8), (7,97,83), (18,180,77), (8,62,128), (16,185,57), (21,102,62), (13,61,76), (5,154,140), (3,35,19), (10,104,197), (9,11,112), (20,25,202), (19,25,197), (12,124,191), (11,37,101), (17,49,207), (22,178,217), (24,110,75), (23,0,107), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,104,65), (18,183,87), (8,43,107), (16,69,168), (21,219,172), (15,35,38), (6,28,24), (4,51,49), (10,111,200), (9,196,76), (20,75,31), (19,46,12), (12,89,150), (11,94,170), (17,156,94), (22,210,20), (24,103,71), (23,0,108), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,27,17), (7,92,9), (18,191,94), (8,132,207), (16,43,148), (21,143,101), (15,42,48), (6,8,9), (4,18,21), (10,189,69), (9,38,127), (20,66,15), (19,110,65), (12,26,96), (11,119,198), (17,122,64), (22,8,51), (24,13,212), (23,0,109), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,22,20), (7,70,3), (18,196,98), (8,158,6), (16,136,21), (21,157,116), (13,4,16), (5,10,12), (3,86,89), (10,181,60), (9,39,128), (20,159,105), (19,150,117), (12,49,117), (11,35,103), (17,25,179), (22,24,58), (24,193,170), (23,0,110), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,0,20), (7,28,98), (18,151,44), (8,164,18), (16,92,192), (21,163,125), (13,107,116), (5,42,49), (3,104,109), (10,160,33), (9,51,145), (20,121,85), (19,41,4), (12,105,181), (11,10,77), (17,11,165), (22,171,215), (24,47,24), (23,0,111), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,16,17), (7,54,25), (18,5,113), (8,67,148), (16,107,206), (21,50,10), (13,83,95), (5,26,39), (3,133,147), (10,93,190), (9,117,217), (20,27,203), (19,26,199), (12,68,139), (11,186,40), (17,73,20), (22,65,114), (24,179,151), (23,0,112), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,24,32), (7,100,19), (18,185,187), (8,63,210), (16,33,84), (21,192,210), (13,120,45), (5,34,35), (3,68,73), (10,187,11), (9,174,215), (20,119,134), (19,200,219), (12,19,159), (11,158,80), (17,212,15), (22,208,53), (24,87,104), (23,0,1), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,12,26), (7,33,56), (18,37,41), (8,171,93), (16,186,19), (21,54,71), (15,29,55), (6,10,15), (4,19,26), (10,135,179), (9,24,73), (20,139,164), (19,133,149), (12,171,103), (11,201,129), (17,158,186), (22,96,167), (24,41,55), (23,0,2), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,14,53), (18,43,46), (8,187,114), (16,46,100), (21,72,93), (13,96,24), (5,13,22), (3,87,95), (10,128,172), (9,25,75), (20,23,44), (19,173,195), (12,192,123), (11,110,41), (17,61,77), (22,102,173), (24,216,4), (23,0,3), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,81,35), (18,195,2), (8,194,127), (16,10,51), (21,79,98), (13,80,6), (5,46,56), (3,105,113), (10,100,152), (9,40,89), (20,216,9), (19,66,81), (12,40,185), (11,75,18), (17,47,68), (22,27,105), (24,70,77), (23,0,4), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,46,15), (18,13,21), (8,195,131), (16,78,130), (21,193,211), (14,24,2), (5,82,98), (3,120,141), (10,89,142), (9,183,9), (20,83,96), (19,140,155), (12,74,217), (11,217,142), (17,167,200), (22,168,23), (24,154,166), (23,0,5), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,38,65), (18,100,144), (8,89,52), (16,7,60), (21,66,84), (15,26,56), (6,39,4), (4,46,12), (10,7,78), (9,107,158), (20,14,40), (19,10,28), (12,71,20), (11,194,147), (17,60,83), (22,131,222), (24,178,189), (23,0,6), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows22_sound cycles_valid certificate2

private def batch3 : List ℕ := [1149519, 1149645, 1151453, 1152195, 1152249, 1152795, 1159013, 1159095, 1160903, 1160985, 1162245, 1168419, 1168463, 1169513, 1170353, 1170435]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows22 cycles batch3 [
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,46,15), (18,134,21), (8,56,46), (16,132,200), (21,113,144), (14,40,16), (5,90,67), (3,31,13), (10,75,149), (9,90,154), (20,199,223), (19,167,198), (12,44,35), (11,167,159), (17,195,12), (22,63,172), (24,152,168), (23,0,7), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,2,103), (18,170,61), (8,133,118), (16,86,158), (21,148,176), (13,29,90), (5,31,8), (3,134,108), (10,193,43), (9,204,59), (20,109,141), (19,49,71), (12,107,95), (11,89,82), (17,46,74), (22,29,136), (24,134,144), (23,0,8), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,21,14), (7,108,27), (18,181,83), (8,201,198), (16,171,25), (21,194,221), (15,23,58), (6,23,22), (4,58,55), (10,64,143), (9,223,81), (20,156,182), (19,136,157), (12,6,4), (11,184,183), (17,119,154), (22,85,202), (24,46,58), (23,0,9), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,27,17), (7,43,9), (18,138,30), (8,11,13), (16,215,66), (21,222,18), (13,64,17), (5,73,74), (3,44,46), (10,27,106), (9,21,99), (20,3,32), (19,68,97), (12,90,91), (11,59,60), (17,9,44), (22,21,133), (24,74,92), (23,0,10), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,12,94), (18,158,49), (8,15,16), (16,68,140), (21,103,128), (14,20,4), (5,119,120), (3,59,61), (10,12,96), (9,163,19), (20,91,115), (19,144,163), (12,112,114), (11,192,193), (17,132,166), (22,165,52), (24,159,177), (23,0,11), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,10,14), (7,67,41), (18,199,101), (8,142,143), (16,17,85), (21,100,127), (13,43,109), (5,57,60), (3,71,78), (10,183,37), (9,98,168), (20,114,147), (19,51,73), (12,47,51), (11,20,23), (17,72,110), (22,140,30), (24,206,217), (23,0,12), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,4,35), (18,33,169), (8,129,159), (16,212,73), (21,204,5), (15,20,59), (6,50,14), (4,28,40), (10,168,30), (9,91,171), (20,28,61), (19,13,36), (12,110,135), (11,178,199), (17,23,62), (22,125,33), (24,182,196), (23,0,13), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,93,32), (18,39,176), (8,155,177), (16,80,163), (21,1,26), (13,78,38), (5,124,21), (3,97,155), (10,164,19), (9,92,173), (20,118,153), (19,52,76), (12,128,151), (11,81,106), (17,133,174), (22,137,40), (24,136,148), (23,0,14), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,86,65), (18,48,198), (8,216,32), (16,166,29), (21,39,68), (15,53,27), (6,57,26), (4,43,10), (10,29,123), (9,108,191), (20,165,190), (19,138,161), (12,33,67), (11,173,210), (17,216,39), (22,197,101), (24,49,62), (23,0,15), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,2), (2,4,11), (7,64,60), (18,56,1), (8,21,57), (16,32,119), (21,55,83), (13,20,93), (5,143,52), (3,156,70), (10,18,114), (9,110,193), (20,45,73), (19,179,216), (12,54,84), (11,76,114), (17,105,146), (22,205,112), (24,223,20), (23,0,16), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,31,8), (7,50,83), (18,69,17), (8,160,189), (16,9,91), (21,167,202), (13,101,49), (5,158,71), (3,37,112), (10,155,8), (9,195,62), (20,120,160), (19,54,78), (12,75,102), (11,12,47), (17,163,211), (22,25,157), (24,209,222), (23,0,17), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,12,94), (18,76,49), (8,83,149), (16,123,216), (21,36,64), (14,35,22), (5,122,92), (3,128,94), (10,219,102), (9,72,161), (20,209,22), (19,171,209), (12,92,148), (11,149,214), (17,149,206), (22,61,206), (24,156,180), (23,0,18), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,6,23), (7,95,76), (18,109,93), (8,150,203), (16,205,79), (21,47,77), (15,47,30), (6,29,19), (4,11,2), (10,141,223), (9,189,65), (20,37,69), (19,16,42), (12,134,196), (11,165,6), (17,104,152), (22,7,160), (24,184,198), (23,0,19), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,12,26), (7,79,56), (18,117,103), (8,151,212), (16,183,52), (21,181,217), (15,6,57), (6,51,42), (4,5,56), (10,137,221), (9,151,27), (20,183,210), (19,79,121), (12,113,177), (11,136,205), (17,116,164), (22,50,198), (24,131,146), (23,0,20), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,68,110), (18,124,114), (8,19,81), (16,162,37), (21,105,140), (15,16,1), (6,34,30), (4,34,31), (10,212,97), (9,208,85), (20,174,197), (19,141,166), (12,58,120), (11,162,11), (17,78,131), (22,75,223), (24,53,65), (23,0,21), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,48,103), (18,127,118), (8,40,99), (16,27,126), (21,122,152), (13,72,40), (5,75,58), (3,121,106), (10,207,88), (9,209,87), (20,50,78), (19,183,1), (12,79,137), (11,69,141), (17,205,29), (22,95,6), (24,2,22), (23,0,22), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows22_sound cycles_valid certificate3

private def batch4 : List ℕ := [1171095, 1171695, 1179285, 1179803, 1180599, 1181145, 1187319, 1187445, 1188735, 1189335, 1190049, 1190595, 1331085, 1331745, 1338645, 1339935]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows22 cycles batch4 [
  [(0,0,0), (0,0,1), (1,6,2), (2,3,5), (7,10,85), (18,78,72), (8,48,108), (16,199,77), (21,131,159), (13,51,27), (5,109,104), (3,142,129), (10,180,56), (9,220,105), (20,17,57), (19,72,113), (12,132,210), (11,46,112), (17,189,17), (22,11,164), (24,76,106), (23,0,23), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,29,15), (18,140,136), (8,176,24), (16,3,96), (21,13,45), (13,34,115), (5,93,86), (3,162,157), (10,126,209), (9,79,180), (20,126,173), (19,55,83), (12,93,158), (11,3,67), (17,40,80), (22,134,55), (24,211,6), (23,0,24), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,7,110), (18,139,167), (8,152,26), (16,12,111), (21,87,120), (13,33,8), (5,36,88), (3,72,118), (10,14,133), (9,20,122), (20,157,192), (19,210,29), (12,145,22), (11,104,216), (17,5,56), (22,79,17), (24,107,118), (23,0,25), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,51,35), (18,193,26), (8,35,138), (16,155,41), (21,174,216), (15,44,31), (6,12,33), (4,20,39), (10,182,74), (9,95,199), (20,176,204), (19,142,172), (12,82,179), (11,153,31), (17,172,10), (22,191,128), (24,57,68), (23,0,26), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,61,103), (18,162,4), (8,66,170), (16,45,161), (21,88,121), (14,36,26), (5,85,156), (3,123,30), (10,147,23), (9,32,139), (20,104,151), (19,151,182), (12,187,78), (11,164,45), (17,183,19), (22,46,211), (24,167,191), (23,0,27), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,14,53), (18,9,46), (8,187,72), (16,214,100), (21,81,119), (13,85,59), (5,32,102), (3,135,45), (10,87,191), (9,181,70), (20,130,179), (19,57,88), (12,115,3), (11,218,91), (17,126,181), (22,16,186), (24,213,12), (23,0,28), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,2), (2,4,11), (7,82,60), (18,14,89), (8,115,28), (16,109,11), (21,169,214), (14,28,23), (5,157,113), (3,63,21), (10,163,50), (9,58,175), (20,221,49), (19,176,7), (12,136,52), (11,132,39), (17,112,171), (22,56,5), (24,162,188), (23,0,29), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,10,14), (7,34,41), (18,50,129), (8,197,105), (16,61,181), (21,206,19), (13,121,105), (5,95,51), (3,163,119), (10,61,176), (9,178,71), (20,137,184), (19,58,98), (12,213,111), (11,53,188), (17,187,28), (22,12,200), (24,141,155), (23,0,30), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,99,35), (18,6,90), (8,168,75), (16,4,117), (21,150,196), (13,84,73), (5,131,103), (3,38,2), (10,206,112), (9,118,17), (20,166,200), (19,214,32), (12,161,83), (11,96,16), (17,87,145), (22,194,149), (24,109,124), (23,0,31), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,1,26), (7,13,72), (18,71,157), (8,70,208), (16,22,134), (21,41,76), (13,55,47), (5,111,84), (3,60,39), (10,150,38), (9,194,97), (20,65,89), (19,188,17), (12,121,41), (11,51,190), (17,157,3), (22,84,44), (24,9,26), (23,0,32), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,44,32), (18,29,121), (8,77,215), (16,42,165), (21,151,198), (14,10,8), (5,28,3), (3,88,79), (10,110,218), (9,129,36), (20,111,168), (19,153,191), (12,216,127), (11,155,65), (17,55,111), (22,155,116), (24,171,194), (23,0,33), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,105,94), (18,80,165), (8,206,122), (16,207,106), (21,147,195), (13,22,9), (5,125,110), (3,98,83), (10,47,169), (9,63,182), (20,144,186), (19,60,101), (12,141,66), (11,207,117), (17,220,59), (22,129,91), (24,214,17), (23,0,34), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,59,15), (18,119,105), (8,106,94), (16,152,6), (21,173,48), (13,32,48), (5,117,96), (3,62,43), (10,85,158), (9,185,35), (20,133,18), (19,3,94), (12,60,50), (11,134,120), (17,202,121), (22,162,156), (24,37,81), (23,0,35), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,23,110), (18,70,54), (8,112,104), (16,104,176), (21,183,56), (13,15,41), (5,145,129), (3,80,57), (10,52,131), (9,197,50), (20,103,211), (19,114,204), (12,116,108), (11,97,92), (17,185,106), (22,87,82), (24,117,160), (23,0,36), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,16,17), (7,69,25), (18,174,200), (8,36,53), (16,194,44), (21,188,63), (13,30,54), (5,37,66), (3,138,12), (10,188,44), (9,44,119), (20,11,102), (19,84,185), (12,157,178), (11,125,143), (17,91,27), (22,204,213), (24,173,218), (23,0,37), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,24,32), (7,21,19), (18,128,161), (8,214,22), (16,129,208), (21,136,14), (13,106,25), (5,65,116), (3,3,52), (10,124,194), (9,210,74), (20,35,123), (19,27,126), (12,122,146), (11,168,191), (17,2,141), (22,152,163), (24,130,185), (23,0,38), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows22_sound cycles_valid certificate4

private def batch5 : List ℕ := [1340453, 1341195, 1341249, 1348013, 1348095, 1349903, 1349985, 1359435, 1360095, 1360695, 1366869, 1366995, 1367963, 1368285, 1368803, 1369599]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows22 cycles batch5 [
  [(0,0,0), (0,0,1), (1,10,2), (2,12,26), (7,62,56), (18,186,18), (8,101,130), (16,54,138), (21,2,104), (15,24,37), (6,25,43), (4,59,15), (10,55,146), (9,66,142), (20,55,149), (19,169,56), (12,65,86), (11,215,15), (17,169,99), (22,38,49), (24,78,133), (23,0,39), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,18,29), (7,4,35), (18,141,169), (8,135,165), (16,99,184), (21,27,129), (13,65,104), (5,77,138), (3,47,101), (10,16,108), (9,82,157), (20,110,219), (19,118,212), (12,142,162), (11,88,118), (17,57,209), (22,203,212), (24,120,165), (23,0,40), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,77,15), (18,159,192), (8,140,167), (16,174,35), (21,138,15), (14,21,34), (5,123,23), (3,64,116), (10,2,98), (9,219,88), (20,212,86), (19,177,64), (12,167,199), (11,4,27), (17,182,108), (22,119,130), (24,199,29), (23,0,41), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,71,65), (18,36,110), (8,30,78), (16,97,190), (21,11,112), (15,21,39), (6,52,35), (4,29,8), (10,165,32), (9,143,12), (20,132,26), (19,45,147), (12,163,218), (11,208,32), (17,66,8), (22,74,108), (24,215,51), (23,0,42), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,2), (2,4,11), (7,52,60), (18,42,115), (8,54,96), (16,188,53), (21,33,134), (13,79,3), (5,132,76), (3,102,54), (10,159,21), (9,144,13), (20,19,116), (19,85,194), (12,184,17), (11,113,166), (17,184,118), (22,93,118), (24,175,1), (23,0,43), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,0,20), (7,45,98), (18,52,137), (8,119,183), (16,47,147), (21,69,177), (15,54,9), (6,59,45), (4,44,35), (10,20,125), (9,164,41), (20,63,162), (19,170,63), (12,87,144), (11,203,38), (17,43,203), (22,147,174), (24,80,139), (23,0,44), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,26,94), (18,60,143), (8,146,199), (16,139,18), (21,92,197), (13,21,58), (5,149,115), (3,159,125), (10,9,117), (9,166,43), (20,154,43), (19,9,112), (12,104,156), (11,111,176), (17,155,92), (22,158,184), (24,42,99), (23,0,45), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,16,17), (7,8,25), (18,131,53), (8,166,33), (16,133,23), (21,153,43), (13,74,7), (5,80,128), (3,130,9), (10,201,90), (9,52,153), (20,163,53), (19,11,120), (12,126,1), (11,98,197), (17,31,194), (22,43,89), (24,45,105), (23,0,46), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,27,17), (7,75,9), (18,81,8), (8,169,44), (16,89,195), (21,160,49), (13,53,113), (5,114,162), (3,146,27), (10,173,58), (9,64,167), (20,124,20), (19,122,8), (12,188,73), (11,71,172), (17,21,178), (22,195,10), (24,125,176), (23,0,47), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,10,14), (7,101,41), (18,145,75), (8,73,174), (16,103,209), (21,46,154), (13,36,89), (5,99,150), (3,4,56), (10,119,210), (9,133,22), (20,29,128), (19,89,201), (12,147,27), (11,28,127), (17,81,30), (22,86,135), (24,27,79), (23,0,48), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,57,53), (18,152,107), (8,5,123), (16,5,113), (21,133,24), (14,9,32), (5,59,5), (3,96,41), (10,185,82), (9,4,120), (20,100,220), (19,220,115), (12,164,76), (11,171,64), (17,71,24), (22,124,183), (24,200,35), (23,0,49), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,16,32), (18,188,155), (8,82,205), (16,175,67), (21,164,57), (13,62,11), (5,1,107), (3,40,145), (10,92,198), (9,125,26), (20,33,135), (19,91,205), (12,15,133), (11,93,220), (17,140,88), (22,83,143), (24,181,14), (23,0,50), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,24,32), (7,21,19), (18,190,161), (8,68,188), (16,59,177), (21,58,171), (15,36,5), (6,31,11), (4,52,36), (10,95,205), (9,96,205), (20,80,194), (19,127,21), (12,193,97), (11,157,54), (17,41,208), (22,115,170), (24,174,7), (23,0,51), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,2), (2,21,14), (7,74,27), (18,142,108), (8,51,179), (16,110,13), (21,114,7), (13,35,97), (5,41,151), (3,75,18), (10,4,134), (9,80,192), (20,56,167), (19,30,137), (12,200,101), (11,139,42), (17,53,1), (22,36,98), (24,137,195), (23,0,52), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,11,65), (18,197,166), (8,163,65), (16,39,160), (21,212,99), (15,46,14), (6,16,53), (4,24,7), (10,175,76), (9,148,45), (20,71,181), (19,175,70), (12,130,45), (11,185,84), (17,7,168), (22,141,207), (24,88,143), (23,0,53), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,2), (2,16,17), (7,24,25), (18,164,149), (8,186,91), (16,159,48), (21,115,9), (14,37,15), (5,94,54), (3,132,84), (10,136,25), (9,93,203), (20,6,113), (19,186,77), (12,28,149), (11,196,95), (17,14,180), (22,220,59), (24,205,44), (23,0,54), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows22_sound cycles_valid certificate5

private def batch6 : List ℕ := [1370145, 1376319, 1376363, 1376445, 1378253, 1378335, 1378995, 1379049, 1379595, 1387785, 1388499, 1389045, 1528935, 1530195, 1536969, 1538063]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows22 cycles batch6 [
  [(0,0,0), (0,0,1), (1,5,2), (2,31,8), (7,80,83), (18,11,189), (8,87,1), (16,98,218), (21,111,6), (13,86,37), (5,38,161), (3,140,100), (10,80,192), (9,14,132), (20,38,145), (19,92,206), (12,168,85), (11,21,152), (17,173,123), (22,199,39), (24,30,83), (23,0,55), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,28,23), (7,39,94), (18,16,24), (8,25,181), (16,217,122), (21,205,97), (14,29,12), (5,163,17), (3,69,82), (10,157,54), (9,115,15), (20,107,7), (19,5,123), (12,189,125), (11,160,87), (17,162,115), (22,3,88), (24,202,40), (23,0,56), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,6,23), (7,17,76), (18,47,62), (8,80,17), (16,81,203), (21,223,109), (15,40,18), (6,41,44), (4,47,54), (10,62,186), (9,5,134), (20,161,60), (19,50,159), (12,23,172), (11,180,102), (17,117,69), (22,180,41), (24,219,60), (23,0,57), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,2), (2,1,26), (7,107,72), (18,55,68), (8,97,39), (16,170,72), (21,12,130), (13,1,77), (5,101,112), (3,5,20), (10,51,178), (9,6,135), (20,42,152), (19,95,213), (12,46,194), (11,83,22), (17,18,191), (22,196,48), (24,183,18), (23,0,58), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,30,2), (7,102,110), (18,67,88), (8,178,111), (16,34,164), (21,52,170), (15,7,49), (6,47,58), (4,9,22), (10,151,48), (9,33,155), (20,76,189), (19,178,75), (12,154,98), (11,175,107), (17,90,50), (22,28,113), (24,93,147), (23,0,59), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,78,103), (18,74,92), (8,193,139), (16,125,28), (21,70,191), (13,56,18), (5,118,147), (3,65,90), (10,144,39), (9,34,156), (20,175,72), (19,15,129), (12,175,118), (11,78,24), (17,213,161), (22,37,121), (24,50,114), (23,0,60), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,3,5), (7,37,85), (18,20,35), (8,200,147), (16,75,201), (21,74,199), (13,44,119), (5,146,27), (3,81,111), (10,116,10), (9,48,179), (20,140,47), (19,125,20), (12,21,183), (11,52,2), (17,201,147), (22,188,47), (24,128,186), (23,0,61), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,2), (2,4,11), (7,5,60), (18,31,57), (8,202,153), (16,151,55), (21,190,80), (14,11,41), (5,33,61), (3,93,137), (10,101,220), (9,190,104), (20,13,122), (19,189,82), (12,55,214), (11,187,126), (17,100,58), (22,109,189), (24,207,48), (23,0,62), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,2), (2,19,2), (7,59,15), (18,84,105), (8,106,58), (16,94,6), (21,186,78), (13,23,98), (5,134,11), (3,103,149), (10,41,171), (9,116,29), (20,46,158), (19,99,217), (12,197,143), (11,14,181), (17,48,4), (22,77,166), (24,31,94), (23,0,63), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,2), (2,13,32), (7,58,32), (18,148,7), (8,213,185), (16,116,36), (21,142,40), (13,114,81), (5,53,160), (3,33,143), (10,107,15), (9,131,56), (20,180,77), (19,18,132), (12,207,174), (11,72,49), (17,75,42), (22,145,19), (24,54,116), (23,0,64), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,2), (2,25,5), (7,96,103), (18,106,172), (8,217,196), (16,146,62), (21,37,149), (14,31,19), (5,127,72), (3,67,16), (10,65,202), (9,77,212), (20,21,131), (19,192,86), (12,80,56), (11,179,150), (17,196,148), (22,218,97), (24,210,56), (23,0,65), (0,0,0)],
  [(0,0,0), (0,0,1), (1,9,2), (2,7,29), (7,42,53), (18,156,23), (8,124,100), (16,88,14), (21,32,146), (13,75,42), (5,62,25), (3,77,25), (10,1,154), (9,218,141), (20,51,172), (19,102,2), (12,2,204), (11,5,206), (17,135,93), (22,192,62), (24,33,101), (23,0,66), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,2), (2,15,11), (7,88,47), (18,132,96), (8,116,173), (16,20,102), (21,166,123), (13,108,110), (5,70,19), (3,8,107), (10,115,196), (9,53,138), (20,146,94), (19,61,24), (12,176,8), (11,200,25), (17,52,89), (22,107,9), (24,169,36), (23,0,67), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,2), (2,9,8), (7,71,65), (18,147,110), (8,37,84), (16,202,74), (21,61,16), (13,67,71), (5,87,43), (3,50,158), (10,6,113), (9,136,1), (20,12,195), (19,146,111), (12,198,32), (11,124,182), (17,101,144), (22,150,60), (24,150,23), (23,0,68), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,2), (2,22,20), (7,55,3), (18,10,12), (8,90,175), (16,118,1), (21,31,218), (14,13,17), (5,40,47), (3,1,14), (10,22,129), (9,86,187), (20,214,178), (19,33,215), (12,170,37), (11,1,70), (17,159,215), (22,76,2), (24,16,113), (23,0,69), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,2), (2,6,23), (7,17,76), (18,47,62), (8,162,17), (16,179,56), (21,178,135), (15,45,51), (6,20,27), (4,16,27), (10,156,31), (9,165,49), (20,185,138), (19,154,124), (12,205,69), (11,212,62), (17,129,177), (22,64,221), (24,204,72), (23,0,70), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows22_sound cycles_valid certificate6

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows rows0 (append_rows rows1 rows2)) (append_rows (append_rows rows3 rows4) (append_rows rows5 rows6)))

end PascalColumnTwentyTwo

open PascalColumnTwentyTwo

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := allRows
