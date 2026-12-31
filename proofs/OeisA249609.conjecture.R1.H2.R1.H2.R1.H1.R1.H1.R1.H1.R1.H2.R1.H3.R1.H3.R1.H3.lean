import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b3abdff28ad4f421322abef78060cd06fe8900db/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.lean

/-!
# Even digit weight in column 23 for 186 residues of 3240 r + 209

The absolute coefficients of the falling factorial sum to 23!, below
2^90. Write its value in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 23! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 4092 nonzero starting fractions
lie on 242 cycles. The kernel checks all 6133 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece carries its validity proof. I adapted
the division verifier from PR 386609. The cycle tables and references
below are specific to these 186 residues.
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



private lemma valid_empty : ∀ x ∈ ([] : List Orbit), OrbitValid x := fun _ h => nomatch h

private lemma valid_append {xs ys : List Orbit}
    (hx : ∀ x ∈ xs, OrbitValid x) (hy : ∀ x ∈ ys, OrbitValid x) :
    ∀ x ∈ xs ++ ys, OrbitValid x := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)


private def cycle0 : Orbit := (23, 17, [
  (1,11,1), (2,22,1), (3,21,0), (4,19,1),
  (5,15,0), (6,7,1), (7,14,1), (8,5,0),
  (9,10,0), (10,20,0), (11,17,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle0 : {o : Orbit // OrbitValid o} :=
  ⟨cycle0, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle0_ok : OrbitValid cycle0 := checkedCycle0.property

private def cycle1 : Orbit := (7436429, 2058701, [
  (119,4543361,0), (360,1735378,0), (479,2603423,1), (720,765409,0),
  (839,4220038,1), (1080,5291931,0), (1199,1633454,0), (1440,3998639,1),
  (1559,1310131,0), (1800,118763,1), (1919,340162,1), (2160,3351993,0),
  (2279,4866684,0), (2520,5615254,1), (2639,3573392,1), (2880,4968608,1),
  (2999,7129945,1), (3240,3028670,1), (3359,2926746,1), (3600,4645285,1),
  (3719,5190007,0), (3960,2058701,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (231905038365, 6069329713, [
  (23760,39198620908,1), (53039,215826591704,0), (83160,6069329713,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property

private def cycle3 : Orbit := (231905038365, 51900364963, [
  (23760,85029656158,0), (30359,84749830889,1), (83160,51900364963,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle3 : {o : Orbit // OrbitValid o} :=
  ⟨cycle3, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle3_ok : OrbitValid cycle3 := checkedCycle3.property

private def cycle4 : Orbit := (231905038365, 137277036343, [
  (59400,104147745148,0), (82199,125081141909,1), (83160,137277036343,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle4 : {o : Orbit // OrbitValid o} :=
  ⟨cycle4, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle4_ok : OrbitValid cycle4 := checkedCycle4.property

private def cycle5 : Orbit := (231905038365, 205106968513, [
  (51959,225909419459,0), (59400,171977677318,0), (83160,205106968513,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle5 : {o : Orbit // OrbitValid o} :=
  ⟨cycle5, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle5_ok : OrbitValid cycle5 := checkedCycle5.property

private def cycle6 : Orbit := (231905038365, 49150502848, [
  (119,64584175379,1), (23760,82279794043,0), (83160,49150502848,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle6 : {o : Orbit // OrbitValid o} :=
  ⟨cycle6, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle6_ok : OrbitValid cycle6 := checkedCycle6.property

private def cycle7 : Orbit := (231905038365, 229724781733, [
  (23760,30949034563,1), (45479,165412452929,1), (83160,229724781733,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle7 : {o : Orbit // OrbitValid o} :=
  ⟨cycle7, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle7_ok : OrbitValid cycle7 := checkedCycle7.property

private def cycle8 : Orbit := (231905038365, 181274830183, [
  (59400,148145538988,0), (67079,4087208849,1), (83160,181274830183,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle8 : {o : Orbit // OrbitValid o} :=
  ⟨cycle8, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle8_ok : OrbitValid cycle8 := checkedCycle8.property

private def cycle9 : Orbit := (231905038365, 2402846893, [
  (23760,35532138088,1), (68159,114998314154,1), (83160,2402846893,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle9 : {o : Orbit // OrbitValid o} :=
  ⟨cycle9, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle9_ok : OrbitValid cycle9 := checkedCycle9.property

private def cycle10 : Orbit := (231905038365, 201309539878, [
  (23760,2533792708,0), (37919,185578108439,1), (83160,201309539878,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle10 : {o : Orbit // OrbitValid o} :=
  ⟨cycle10, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle10_ok : OrbitValid cycle10 := checkedCycle10.property

private def cycle11 : Orbit := (231905038365, 8033516938, [
  (59400,206809264108,1), (74639,155329625174,0), (83160,8033516938,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle11 : {o : Orbit // OrbitValid o} :=
  ⟨cycle11, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle11_ok : OrbitValid cycle11 := checkedCycle11.property

private def cycle12 : Orbit := (231905038365, 165561332383, [
  (23760,198690623578,1), (60599,205743763949,0), (83160,165561332383,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle12 : {o : Orbit // OrbitValid o} :=
  ⟨cycle12, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle12_ok : OrbitValid cycle12 := checkedCycle12.property

private def cycle13 : Orbit := (550905634125, 411789020789, [
  (39179,26488859932,0), (485100,350577283664,0), (510419,91198410607,0), (776160,203669114564,0),
  (995519,336045359107,1), (3573479,236357672932,0), (3686760,387304325939,1), (4365900,411789020789,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle13 : {o : Orbit // OrbitValid o} :=
  ⟨cycle13, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle13_ok : OrbitValid cycle13 := checkedCycle13.property

private def cycle14 : Orbit := (550905634125, 491698161254, [
  (1455300,308062949879,1), (3107279,206338690477,1), (3315179,153871487227,0), (4365900,491698161254,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle14 : {o : Orbit // OrbitValid o} :=
  ⟨cycle14, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle14_ok : OrbitValid cycle14 := checkedCycle14.property

private def cycle15 : Orbit := (550905634125, 150403420544, [
  (1455300,517673843294,0), (2285939,442194136072,1), (2493839,389726932822,0), (4365900,150403420544,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle15 : {o : Orbit // OrbitValid o} :=
  ⟨cycle15, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle15_ok : OrbitValid cycle15 := checkedCycle15.property

private def cycle16 : Orbit := (550905634125, 86916338039, [
  (776160,429702065939,0), (1950779,166353671557,0), (2158679,113886468307,0), (2231460,246066854564,0),
  (2366579,61419265057,0), (3045719,73661612482,1), (3198179,402456086182,0), (3686760,62431643189,1),
  (4365900,86916338039,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle16 : {o : Orbit // OrbitValid o} :=
  ⟨cycle16, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle16_ok : OrbitValid cycle16 := checkedCycle16.property

private def cycle17 : Orbit := (550905634125, 428483130914, [
  (485100,367271393789,1), (568379,512069715307,0), (623819,130808038357,1), (776160,220363224689,1),
  (776279,459602512057,0), (1316819,323187783607,1), (1732619,218253377107,0), (1940400,183636182414,0),
  (1940519,165786173857,1), (2148419,113318970607,1), (3395700,971039,0), (3686760,403998436064,0),
  (3894779,223500097432,0), (4310579,118565690932,0), (4365900,428483130914,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle17 : {o : Orbit // OrbitValid o} :=
  ⟨cycle17, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle17_ok : OrbitValid cycle17 := checkedCycle17.property

private def cycle18 : Orbit := (550905634125, 224592399254, [
  (1455300,40957187879,0), (3163979,274048342102,0), (3371879,221581138852,1), (4365900,224592399254,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle18 : {o : Orbit // OrbitValid o} :=
  ⟨cycle18, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle18_ok : OrbitValid cycle18 := checkedCycle18.property

private def cycle19 : Orbit := (550905634125, 525093447794, [
  (894899,533480617897,0), (1455300,341458236419,1), (1518599,376079008147,0), (1746360,194550067319,0),
  (1934399,271144601647,0), (2142299,218677398397,1), (2890739,29795466697,0), (2910600,157823025044,0),
  (3098639,528233897572,1), (3201660,10914855944,1), (3306539,475766694322,1), (3722339,370832287822,0),
  (4365900,525093447794,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle19 : {o : Orbit // OrbitValid o} :=
  ⟨cycle19, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle19_ok : OrbitValid cycle19 := checkedCycle19.property

private def cycle20 : Orbit := (550905634125, 370716210164, [
  (2215379,13929187807,1), (2231460,529866726689,0), (3102419,524609966107,0), (3462779,250031602432,0),
  (4365900,370716210164,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle20 : {o : Orbit // OrbitValid o} :=
  ⟨cycle20, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle20_ok : OrbitValid cycle20 := checkedCycle20.property

private def cycle21 : Orbit := (550905634125, 241286509379, [
  (3277379,433420064227,0), (3901079,276018454477,0), (4365900,241286509379,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle21 : {o : Orbit // OrbitValid o} :=
  ⟨cycle21, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle21_ok : OrbitValid cycle21 := checkedCycle21.property

private def cycle22 : Orbit := (550905634125, 450741944414, [
  (151319,117466575607,0), (291060,303833775314,1), (1455300,267106733039,1), (2576819,239890049857,1),
  (2729279,17778889432,0), (2910600,83471521664,0), (3477719,379802591857,1), (3685619,327335388607,0),
  (3880800,511953681539,1), (4365900,450741944414,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle22 : {o : Orbit // OrbitValid o} :=
  ⟨cycle22, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle22_ok : OrbitValid cycle22 := checkedCycle22.property

private def cycle23 : Orbit := (550905634125, 287139665189, [
  (679140,311624360039,1), (1077419,364829737807,0), (1132859,534473694982,0), (1455300,103504453814,1),
  (1756559,377072085232,1), (1909019,154960924807,1), (2380259,219670475482,0), (2657459,516984627232,0),
  (4074840,434047834289,0), (4365900,287139665189,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle23 : {o : Orbit // OrbitValid o} :=
  ⟨cycle23, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle23_ok : OrbitValid cycle23 := checkedCycle23.property

private def cycle24 : Orbit := (550905634125, 4972106054, [
  (1455300,372242528804,0), (2910600,188607317429,1), (3390779,186842642752,0), (3598679,134375439502,0),
  (3806579,81908236252,0), (4365900,4972106054,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle24 : {o : Orbit // OrbitValid o} :=
  ⟨cycle24, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle24_ok : OrbitValid cycle24 := checkedCycle24.property

private def cycle25 : Orbit := (550905634125, 274681795919, [
  (1455300,91046584544,1), (2910600,458317007294,1), (3476639,535181135947,1), (3684539,482713932697,0),
  (3892439,430246729447,0), (4365900,274681795919,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle25 : {o : Orbit // OrbitValid o} :=
  ⟨cycle25, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle25_ok : OrbitValid cycle25 := checkedCycle25.property

private def cycle26 : Orbit := (550905634125, 511738159694, [
  (1164240,475011117419,0), (1718939,127222708147,1), (2883179,384312004072,0), (4365900,511738159694,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle26 : {o : Orbit // OrbitValid o} :=
  ⟨cycle26, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle26_ok : OrbitValid cycle26 := checkedCycle26.property

private def cycle27 : Orbit := (550905634125, 153586784189, [
  (679140,178071479039,1), (1680959,520993978732,1), (2041319,246415615057,1), (2096759,416059572232,0),
  (2134440,545341901789,0), (2619540,484130164664,0), (2789759,57533683357,1), (4365900,153586784189,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle27 : {o : Orbit // OrbitValid o} :=
  ⟨cycle27, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle27_ok : OrbitValid cycle27 := checkedCycle27.property

private def cycle28 : Orbit := (550905634125, 50083301414, [
  (340319,300583336357,0), (970200,478565461289,0), (2294579,358297259932,1), (2350019,527941217107,0),
  (2425500,294930249914,1), (2557919,475474013857,1), (2765819,423006810607,0), (2918279,200895650182,0),
  (3201660,86810343689,1), (3389519,265605200857,0), (3880800,111295038539,0), (4365900,50083301414,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle28 : {o : Orbit // OrbitValid o} :=
  ⟨cycle28, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle28_ok : OrbitValid cycle28 := checkedCycle28.property

private def cycle29 : Orbit := (550905634125, 528432269819, [
  (1832339,94975079272,1), (2248139,540946306897,1), (2910600,161161847069,0), (4365900,528432269819,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle29 : {o : Orbit // OrbitValid o} :=
  ⟨cycle29, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle29_ok : OrbitValid cycle29 := checkedCycle29.property

private def cycle30 : Orbit := (550905634125, 333883173539, [
  (189119,516569866732,1), (291060,186975004439,0), (397019,464102663482,1), (970200,211459699289,0),
  (2559179,469349383807,1), (2614619,88087706857,0), (2910600,517518384914,0), (3654119,376657324732,1),
  (3880800,395094910664,0), (4365900,333883173539,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle30 : {o : Orbit // OrbitValid o} :=
  ⟨cycle30, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle30_ok : OrbitValid cycle30 := checkedCycle30.property

private def cycle31 : Orbit := (550905634125, 379619735564, [
  (2819,329250857932,1), (210719,276783654682,1), (626519,171849248182,1), (679140,404104430414,0),
  (681959,341493205357,0), (889859,289026002107,0), (1455300,195984524189,1), (2910600,12349312814,1),
  (3589740,36834007664,1), (3952919,434185264432,0), (4160819,381718061182,1), (4365900,379619735564,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle31 : {o : Orbit // OrbitValid o} :=
  ⟨cycle31, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle31_ok : OrbitValid cycle31 := checkedCycle31.property

private def cycle32 : Orbit := (550905634125, 261326507819, [
  (1681139,143294677522,0), (1889039,90827474272,1), (2512739,484331498647,1), (2619540,40964254169,0),
  (2910600,444961719194,1), (3261179,295449566947,1), (4365900,261326507819,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle32 : {o : Orbit // OrbitValid o} :=
  ⟨cycle32, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle32_ok : OrbitValid cycle32 := checkedCycle32.property

private def cycle33 : Orbit := (550905634125, 545126379944, [
  (1737839,378671261272,0), (1945739,326204058022,0), (2361539,221269651522,0), (2910600,177855957194,0),
  (4365900,545126379944,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle33 : {o : Orbit // OrbitValid o} :=
  ⟨cycle33, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle33_ok : OrbitValid cycle33 := checkedCycle33.property

private def cycle34 : Orbit := (550905634125, 345012580289, [
  (485100,283800843164,0), (1927919,418651825357,1), (1940400,100165631789,0), (2343719,313717418857,0),
  (2910600,528647791664,1), (3244619,453629960857,1), (3395700,467436054539,1), (3660419,348695554357,1),
  (4076219,243761147857,1), (4365900,345012580289,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle34 : {o : Orbit // OrbitValid o} :=
  ⟨cycle34, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle34_ok : OrbitValid cycle34 := checkedCycle34.property

private def cycle35 : Orbit := (550905634125, 83626980044, [
  (3703439,410361267697,0), (4365900,83626980044,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle35 : {o : Orbit // OrbitValid o} :=
  ⟨cycle35, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle35_ok : OrbitValid cycle35 := checkedCycle35.property

private def cycle36 : Orbit := (550905634125, 420798540539, [
  (116219,21816549982,0), (947819,362853371107,1), (1455300,237163329164,0), (2231460,29043422939,1),
  (2910600,53528117789,1), (3802979,9574202557,1), (4274219,74283753232,1), (4365900,420798540539,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle36 : {o : Orbit // OrbitValid o} :=
  ⟨cycle36, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle36_ok : OrbitValid cycle36 := checkedCycle36.property

private def cycle37 : Orbit := (550905634125, 217024402664, [
  (850619,327128008357,0), (970200,94600928414,1), (1474319,169726398607,1), (4315619,187215466357,1),
  (4365900,217024402664,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle37 : {o : Orbit // OrbitValid o} :=
  ⟨cycle37, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle37_ok : OrbitValid cycle37 := checkedCycle37.property

private def cycle38 : Orbit := (550905634125, 217179861044, [
  (244739,200285074447,1), (4365900,217179861044,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle38 : {o : Orbit // OrbitValid o} :=
  ⟨cycle38, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle38_ok : OrbitValid cycle38 := checkedCycle38.property

private def cycle39 : Orbit := (550905634125, 53422123439, [
  (238259,435795259357,1), (2619540,383965503914,1), (3079559,453284327107,1), (3232019,231173166682,1),
  (3589740,261542029664,0), (3703259,295882717357,1), (4365900,53422123439,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle39 : {o : Orbit // OrbitValid o} :=
  ⟨cycle39, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle39_ok : OrbitValid cycle39 := checkedCycle39.property

private def cycle40 : Orbit := (550905634125, 437492650664, [
  (229619,229093109857,0), (437519,176625906607,1), (797879,452953177057,1), (853319,71691500107,0),
  (1061219,19224296857,0), (2231460,45737533064,1), (2910600,70222227914,0), (4365900,437492650664,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle40 : {o : Orbit // OrbitValid o} :=
  ⟨cycle40, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle40_ok : OrbitValid cycle40 := checkedCycle40.property

private def cycle41 : Orbit := (550905634125, 24263077754, [
  (1179479,171706188727,1), (4365900,24263077754,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle41 : {o : Orbit // OrbitValid o} :=
  ⟨cycle41, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle41_ok : OrbitValid cycle41 := checkedCycle41.property

private def cycle42 : Orbit := (550905634125, 353916105689, [
  (408359,111970998982,1), (616259,59503795732,1), (824159,7036592482,1), (1164240,317189063414,0),
  (1455300,170280894314,1), (2134440,194765589164,1), (2619540,133553852039,1), (3402119,458254540432,1),
  (3589740,11130377789,1), (3873359,522964091107,0), (4074840,500824274789,1), (4233719,248385727432,0),
  (4289159,418029684607,0), (4365900,353916105689,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle42 : {o : Orbit // OrbitValid o} :=
  ⟨cycle42, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle42_ok : OrbitValid cycle42 := checkedCycle42.property

private def cycle43 : Orbit := (550905634125, 296149184939, [
  (679140,320633879789,0), (1514819,325103252932,0), (1570259,494747210107,1), (1986059,389812803607,1),
  (2138519,167701643182,1), (2609759,232411193857,1), (2817659,179943990607,1), (3589740,504269091164,0),
  (4365900,296149184939,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle43 : {o : Orbit // OrbitValid o} :=
  ⟨cycle43, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle43_ok : OrbitValid cycle43 := checkedCycle43.property

private def cycle44 : Orbit := (550905634125, 74352474419, [
  (1492139,456791401447,0), (2531639,194455385197,1), (2910600,257987685794,1), (4365900,74352474419,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle44 : {o : Orbit // OrbitValid o} :=
  ⟨cycle44, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle44_ok : OrbitValid cycle44 := checkedCycle44.property

private def cycle45 : Orbit := (550905634125, 534367953419, [
  (528239,419071238197,0), (1359839,209202425197,0), (1455300,350732742044,0), (4365900,534367953419,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle45 : {o : Orbit // OrbitValid o} :=
  ⟨cycle45, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle45_ok : OrbitValid cycle45 := checkedCycle45.property

private def cycle46 : Orbit := (550905634125, 461655829319, [
  (131339,203434950022,0), (1711379,355589839447,0), (3249839,518238169522,1), (3873539,360836559772,1),
  (4074840,57658364294,0), (4365900,461655829319,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle46 : {o : Orbit // OrbitValid o} :=
  ⟨cycle46, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle46_ok : OrbitValid cycle46 := checkedCycle46.property

private def cycle47 : Orbit := (550905634125, 458309941004, [
  (1455300,274674729629,1), (1840979,54121586977,0), (2256779,500092814602,1), (4365900,458309941004,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle47 : {o : Orbit // OrbitValid o} :=
  ⟨cycle47, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle47_ok : OrbitValid cycle47 := checkedCycle47.property

private def cycle48 : Orbit := (550905634125, 117015200294, [
  (1019639,481596383572,0), (1435439,376661977072,0), (1455300,484285623044,1), (4365900,117015200294,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle48 : {o : Orbit // OrbitValid o} :=
  ⟨cycle48, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle48_ok : OrbitValid cycle48 := checkedCycle48.property

private def cycle49 : Orbit := (550905634125, 221995537679, [
  (1330679,491898990502,0), (1455300,38360326304,0), (2370179,229562974252,1), (4365900,221995537679,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle49 : {o : Orbit // OrbitValid o} :=
  ⟨cycle49, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle49_ok : OrbitValid cycle49 := checkedCycle49.property

private def cycle50 : Orbit := (550905634125, 179290414064, [
  (679140,203775108914,0), (1968419,20461665682,1), (2134440,20139897539,0), (2592119,413965690057,0),
  (2855459,531142443982,0), (3271259,426208037482,1), (4365900,179290414064,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle50 : {o : Orbit // OrbitValid o} :=
  ⟨cycle50, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle50_ok : OrbitValid cycle50 := checkedCycle50.property

private def cycle51 : Orbit := (550905634125, 211244177444, [
  (925139,273114714022,1), (1881479,31765579072,1), (2505179,425269603447,0), (4043639,37012299397,1),
  (4074840,358152346544,0), (4365900,211244177444,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle51 : {o : Orbit // OrbitValid o} :=
  ⟨cycle51, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle51_ok : OrbitValid cycle51 := checkedCycle51.property

private def cycle52 : Orbit := (550905634125, 358145280254, [
  (1455300,174510068879,0), (3031679,182593651852,1), (3447479,77659245352,1), (4365900,358145280254,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle52 : {o : Orbit // OrbitValid o} :=
  ⟨cycle52, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle52_ok : OrbitValid cycle52 := checkedCycle52.property

private def cycle53 : Orbit := (550905634125, 16850539544, [
  (1455300,384120962294,0), (1586639,72849910822,0), (2626139,361419528697,1), (4365900,16850539544,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle53 : {o : Orbit // OrbitValid o} :=
  ⟨cycle53, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle53_ok : OrbitValid cycle53 := checkedCycle53.property

private def cycle54 : Orbit := (550905634125, 227938287569, [
  (1038539,336676760647,0), (1164240,191211245294,1), (2202779,42860422447,0), (2410679,541298853322,1),
  (2619540,7576033919,0), (4365900,227938287569,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle54 : {o : Orbit // OrbitValid o} :=
  ⟨cycle54, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle54_ok : OrbitValid cycle54 := checkedCycle54.property

private def cycle55 : Orbit := (550905634125, 79125753314, [
  (2910600,262760964689,0), (3159119,124981311682,1), (3574919,20046905182,1), (3589740,287245659539,0),
  (3782819,518485336057,0), (4254059,32289252607,1), (4365900,79125753314,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle55 : {o : Orbit // OrbitValid o} :=
  ⟨cycle55, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle55_ok : OrbitValid cycle55 := checkedCycle55.property

private def cycle56 : Orbit := (550905634125, 537657311414, [
  (2231460,145902193814,0), (3612719,249003982,1), (3686760,513172616564,0), (3973079,276576274432,1),
  (4180979,224109071182,0), (4365900,537657311414,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle56 : {o : Orbit // OrbitValid o} :=
  ⟨cycle56, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle56_ok : OrbitValid cycle56 := checkedCycle56.property

private def cycle57 : Orbit := (550905634125, 155219097179, [
  (461279,462347304877,1), (2910600,338854308554,1), (3787679,173777687002,0), (4365900,155219097179,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle57 : {o : Orbit // OrbitValid o} :=
  ⟨cycle57, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle57_ok : OrbitValid cycle57 := checkedCycle57.property

private def cycle58 : Orbit := (550905634125, 500979733169, [
  (4043639,90062471572,1), (4365900,500979733169,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle58 : {o : Orbit // OrbitValid o} :=
  ⟨cycle58, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle58_ok : OrbitValid cycle58 := checkedCycle58.property

private def cycle59 : Orbit := (550905634125, 233873971169, [
  (4100339,541010825197,0), (4365900,233873971169,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle59 : {o : Orbit // OrbitValid o} :=
  ⟨cycle59, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle59_ok : OrbitValid cycle59 := checkedCycle59.property

private def cycle60 : Orbit := (550905634125, 129208083689, [
  (1004519,490177931932,0), (1420319,385243525432,0), (1628219,332776322182,0), (2910600,312843295064,1),
  (4365900,129208083689,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle60 : {o : Orbit // OrbitValid o} :=
  ⟨cycle60, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle60_ok : OrbitValid cycle60 := checkedCycle60.property

private def cycle61 : Orbit := (550905634125, 157815958754, [
  (1462979,71126767477,0), (4365900,157815958754,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle61 : {o : Orbit // OrbitValid o} :=
  ⟨cycle61, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle61_ok : OrbitValid cycle61 := checkedCycle61.property

private def cycle62 : Orbit := (550905634125, 100321090169, [
  (74639,484188636697,1), (490439,379254230197,1), (698339,326787026947,0), (2910600,283956301544,1),
  (4365900,100321090169,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle62 : {o : Orbit // OrbitValid o} :=
  ⟨cycle62, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle62_ok : OrbitValid cycle62 := checkedCycle62.property

private def cycle63 : Orbit := (550905634125, 205301427554, [
  (801479,6318135127,1), (1009379,504756566002,0), (1633079,347354956252,0), (2910600,388936638929,0),
  (4365900,205301427554,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle63 : {o : Orbit // OrbitValid o} :=
  ⟨cycle63, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle63_ok : OrbitValid cycle63 := checkedCycle63.property

private def cycle64 : Orbit := (550905634125, 489101299679, [
  (1689779,391112189002,1), (4365900,489101299679,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle64 : {o : Orbit // OrbitValid o} :=
  ⟨cycle64, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle64_ok : OrbitValid cycle64 := checkedCycle64.property

private def cycle65 : Orbit := (550905634125, 475004051129, [
  (1746479,146198417977,1), (4365900,475004051129,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle65 : {o : Orbit // OrbitValid o} :=
  ⟨cycle65, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle65_ok : OrbitValid cycle65 := checkedCycle65.property

private def cycle66 : Orbit := (550905634125, 60997186319, [
  (1276679,360774345697,1), (2619540,391540566794,0), (3646739,313553862772,1), (4365900,60997186319,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle66 : {o : Orbit // OrbitValid o} :=
  ⟨cycle66, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle66_ok : OrbitValid cycle66 := checkedCycle66.property

private def cycle67 : Orbit := (550905634125, 105136766804, [
  (2615879,528294224377,1), (2823779,475827021127,0), (2910600,288771978179,1), (4365900,105136766804,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle67 : {o : Orbit // OrbitValid o} :=
  ⟨cycle67, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle67_ok : OrbitValid cycle67 := checkedCycle67.property

private def cycle68 : Orbit := (550905634125, 272077868054, [
  (2910600,455713079429,0), (3749879,469294543252,0), (3957779,416827340002,0), (4365900,272077868054,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle68 : {o : Orbit // OrbitValid o} :=
  ⟨cycle68, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle68_ok : OrbitValid cycle68 := checkedCycle68.property

private def cycle69 : Orbit := (550905634125, 66932869919, [
  (4213739,285207286822,0), (4365900,66932869919,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle69 : {o : Orbit // OrbitValid o} :=
  ⟨cycle69, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle69_ok : OrbitValid cycle69 := checkedCycle69.property

private def cycle70 : Orbit := (550905634125, 367426852169, [
  (17939,248812052947,0), (4365900,367426852169,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle70 : {o : Orbit // OrbitValid o} :=
  ⟨cycle70, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle70_ok : OrbitValid cycle70 := checkedCycle70.property

private def cycle71 : Orbit := (550905634125, 355548418679, [
  (2029979,70813392877,0), (4365900,355548418679,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle71 : {o : Orbit // OrbitValid o} :=
  ⟨cycle71, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle71_ok : OrbitValid cycle71 := checkedCycle71.property


private def arc72_0 : List Point := [
  (139500,206939820622,1), (274619,2216984619386,0), (510419,7473871514261,0), (687600,787189760122,0),
  (841619,3941869848761,1), (945000,7018294755622,1), (1538100,7758276863872,0), (1824419,3458570176136,0),
  (1965600,4964297069497,1), (2107919,548506818011,0), (2305919,7606594874261,0), (2955600,6681973366372,0),
  (3258000,7683516283747,1), (4280339,387301261961,1), (4373100,5246383585747,1), (4418939,369812194211,0),
  (4857419,98911373636,1), (5651100,3315624081997,0), (5764619,1780868891261,0), (6017760,7390811898697,1),
  (6048000,5371177119997,1), (6389460,590329613947,0), (6831839,3298919971961,0), (6898500,3000820862497,0),
  (6943500,6394129579372,1), (7078619,3154861800011,0), (7239960,3968553886447,0), (7253939,371367546086,1),
  (7398839,8257381749461,0), (8061419,2671562127386,1), (8259419,1466065671761,1), (8344919,8025083281136,1),
  (8361000,5317826081872,0), (8769600,2528616033247,1), (8909100,6616648587622,0), (9072000,3889445233747,0),
  (9507960,8066906077072,0), (9703260,3586421212447,0), (9950339,2905415947586,0), (10088939,2887926879836,0),
  (10233839,8258937101336,1), (10326600,5899631373247,1), (10372439,8241448033586,0), (10527419,2257739776136,1),
  (10810919,1503394116761,0), (11037600,4111964241997,0), (11463419,7631579256761,1), (12181619,1433087274386,0)
]

set_option maxRecDepth 4096 in
private def checkedArc72_0 : {xs : List Point // Path 8263584511875 (0,3304632928747,0) xs} :=
  ⟨arc72_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_0_ok : Path 8263584511875 (0,3304632928747,0) arc72_0 := checkedArc72_0.property

private def arc72_1 : List Point := [
  (12342960,1962149967697,0), (12417419,941393639261,1), (12465119,5349463295636,1), (12594600,8201552148247,1),
  (12700919,6294914793011,0), (12897000,3095228252497,0), (13032119,3122199410636,0), (13388760,1578461941822,0),
  (13929419,1109890092386,0), (14175000,1164468748747,1), (14610960,2467639327072,1), (15025500,590543906872,1),
  (16042439,340260508586,0), (16140600,2105560323247,0), (16325939,2100918831086,0), (16566419,2676228183011,0),
  (16764419,1470731727386,0), (16849919,1921882523636,0), (17671619,637685263136,1), (17955000,6677672694997,1),
  (18370919,6657311779886,0), (18548100,2746933122622,0), (18775260,3452660951197,0), (18805500,714453606247,1),
  (18937919,5507906744261,1), (18985619,8119544985011,1), (19160939,8210340996086,1), (19342260,2950282295572,0),
  (19398600,4328725979497,1), (19561500,1960808908747,0), (19599419,6861581326136,1), (19939619,3225790783136,0),
  (20223119,6782880521261,1), (21253619,1725493426886,1), (21772919,8024466078011,1), (21820619,4168951222511,1),
  (21857339,1762232319461,1), (22491000,7329365130622,0), (22832460,33513642697,1), (23001419,683723678636,0),
  (23058119,2832286758761,1), (23386500,6196599891247,0), (23814000,1246902398122,0), (24501600,2681608343872,1),
  (24655619,8122655688761,0), (24804000,2964578694997,0), (24975839,1368728295086,0), (25100460,4131865833322,0)
]

set_option maxRecDepth 4096 in
private def checkedArc72_1 : {xs : List Point // Path 8263584511875 (12181619,1433087274386,0) xs} :=
  ⟨arc72_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_1_ok : Path 8263584511875 (12181619,1433087274386,0) arc72_1 := checkedArc72_1.property

private def arc72_2 : List Point := [
  (25352100,311252086372,1), (25552919,2517483539261,1), (25779600,5062284237622,1), (25893119,6785991225011,1),
  (26176500,8195696124997,1), (27207119,4207835019386,0), (27368460,6793072891447,1), (27442919,7668290498636,1),
  (27490619,938485378136,1), (27527339,7513923553211,0), (27563760,7701882273697,0), (27726419,5476799706761,1),
  (27774119,7729151664386,1), (27935460,6290694235822,0), (28094339,975224270711,1), (28350000,4054312532497,1),
  (28473419,3329475970511,1), (28489500,7423772520622,1), (28671419,2123979514886,1), (28898100,4275276188872,1),
  (29037600,1177583080747,0), (29040419,1102212085511,0), (29340000,5771988829372,0), (29578619,5602368448136,0),
  (29604600,675204425122,0), (30203460,6796183595197,0), (30325619,3814330995011,0), (30609119,544981353761,1),
  (30645839,7120419528836,1), (30892619,7335647640011,0), (31128419,6843954004886,1), (31166100,6936483246997,1),
  (31279500,5830005923122,1), (31591919,2935971946136,0), (31608000,6636764471872,1), (31789919,1730475490511,1),
  (31875419,6493061684261,0), (32035500,7076361225622,1), (32158919,708708061136,1), (32413619,1651774685636,1),
  (32471460,4427382689572,1), (33480839,3169825766336,1), (33517260,2606549531197,0), (33727619,151477329386,0),
  (33902939,6709426436711,0), (34186439,925072813586,0), (34341419,7157098182386,0), (34398000,5042997874372,0)
]

set_option maxRecDepth 4096 in
private def checkedArc72_2 : {xs : List Point // Path 8263584511875 (25100460,4131865833322,0) xs} :=
  ⟨arc72_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_2_ok : Path 8263584511875 (25100460,4131865833322,0) arc72_2 := checkedArc72_2.property

private def arc72_3 : List Point := [
  (34851600,5647096542622,0), (34965119,7078397377511,1), (35721000,397680274372,1), (36156960,2778709702072,0),
  (36514919,7242124084886,0), (36846119,8021557816886,0), (37007460,2204784860197,0), (37202760,7784315923072,1),
  (37259100,6288469341997,1), (37561500,7290012259372,1), (37686600,3135203264497,0), (37743419,5290675932386,1),
  (37989000,543883350622,1), (38026919,943467441761,0), (38083500,3394324886872,0), (38367119,5211975127511,0),
  (38424960,4362057910822,0), (38650619,864766636886,1), (39349919,4369389171761,1), (39842460,3645040696447,1),
  (40294919,1375855263011,1), (40663919,6102668363636,1), (40861919,4897171908011,1), (40944600,4639796354497,0),
  (40947419,1755459873011,0), (41738760,2328141545572,1), (41769000,4260655881247,1), (41814000,2623956634372,0),
  (42232619,3749006216261,0), (42525000,4788438617497,0), (42552839,6336522183836,0), (42751919,6455116036136,1),
  (43035419,5700770376761,1), (43186500,7495787781247,0), (43212600,6223144563247,0), (43375500,3495941209372,1),
  (43498919,7182082564886,1), (43640100,3788451051997,0), (43779600,331471660747,0), (43980419,4503667883636,1),
  (44932500,1836948585622,1), (45454500,2971269176872,1), (46047600,477674736997,1), (46210500,984047931247,1),
  (46274760,2979833981197,1), (46350000,3275649069997,1), (46617419,6788578540511,1), (46815419,5583082084886,0)
]

set_option maxRecDepth 4096 in
private def checkedArc72_3 : {xs : List Point // Path 8263584511875 (34398000,5042997874372,0) xs} :=
  ⟨arc72_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_3_ok : Path 8263584511875 (34398000,5042997874372,0) arc72_3 := checkedArc72_3.property

private def arc72_4 : List Point := [
  (46872119,1623778351886,0), (47184419,968451824261,1), (47200500,2701724228122,1), (47692260,1184957917447,1),
  (47902619,4111403203136,1), (48421919,7895371872386,0), (48478500,770964724372,1), (48705419,3188877098636,1),
  (48928439,5532025067336,0), (49073339,1202305644461,0), (49109760,6935093799322,0), (49140000,7071176719372,0),
  (49481460,7320337177072,0), (49593600,3004553706997,1), (49650419,195343189886,1), (49733100,3140437146997,1),
  (49933919,5189578060511,0), (50035500,4141980064372,0), (51021119,3717899178761,1), (51256919,3585491826761,0),
  (51304619,5478557501261,1), (51624839,6628928336336,1), (51823919,2795373074261,1), (52164000,1637295718747,1),
  (52258500,6284168670622,1), (52712100,2217545658247,0), (52825619,1231829679386,1), (52851600,2353429098247,0),
  (53418600,1491764159497,0), (54432000,3939216493747,0), (54526500,7148944313122,1), (54942419,2401869049886,0),
  (55119600,7529640138247,1), (55448939,397808527961,1), (55849500,347909014372,0), (55944000,1042632851872,0),
  (55989000,3358082719372,1), (56537100,704756110747,0), (57258119,2930891130011,0), (57361500,325615637497,1),
  (57493919,2798483778011,0), (58212000,5140985042497,0), (58257000,989281813747,0), (58283939,4351512994211,0),
  (58722419,128463059261,0), (58779119,3354884988761,0), (58968000,7824485477497,1), (59232600,8116995320122,1)
]

set_option maxRecDepth 4096 in
private def checkedArc72_4 : {xs : List Point // Path 8263584511875 (46815419,5583082084886,0) xs} :=
  ⟨arc72_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_4_ok : Path 8263584511875 (46815419,5583082084886,0) arc72_4 := checkedArc72_4.property

private def arc72_5 : List Point := [
  (59346119,49762254386,0), (59372100,4660015928872,0), (59599260,7521461456197,1), (59629500,2627536412497,0),
  (60129839,1962872711336,0), (60385500,6748181979997,0), (60413339,1567813335086,1), (60480000,7802192100622,0),
  (60660119,4298045428136,0), (61236000,66390324997,0), (61500600,2155331583247,1), (61640100,4806219005122,0),
  (61897500,2773739488747,0), (61926419,8090408059886,1), (62351100,7329987271372,0), (62653500,3660808508122,0),
  (63163919,6753743596136,1), (63211619,4335373873136,0), (63447419,3484393954886,0), (63670439,1156820242961,0),
  (64210500,923957034997,1), (64477919,942010842386,0), (64732619,807218617511,1), (65488500,3304632928747,1)
]

set_option maxRecDepth 4096 in
private def checkedArc72_5 : {xs : List Point // Path 8263584511875 (59232600,8116995320122,1) xs} :=
  ⟨arc72_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc72_5_ok : Path 8263584511875 (59232600,8116995320122,1) arc72_5 := checkedArc72_5.property

private def cycle72 : Orbit := (8263584511875, 3304632928747, (arc72_0 ++ (arc72_1 ++ (arc72_2 ++ (arc72_3 ++ (arc72_4 ++ arc72_5))))))

set_option maxRecDepth 4096 in
private lemma cycle72_ok : OrbitValid cycle72 :=
  ⟨by decide, by decide, (joinPath arc72_0_ok (joinPath arc72_1_ok (joinPath arc72_2_ok (joinPath arc72_3_ok (joinPath arc72_4_ok arc72_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc73_0 : List Point := [
  (850500,1787912373397,0), (1335600,1665488899147,0), (1449000,7026164671522,0), (1750439,7697454745286,1),
  (3685500,5743172191522,0), (4245239,7382651525786,0), (4497239,5793945993911,0), (4536000,2654243367772,1),
  (4868939,7303950720911,1), (5985000,3007135426522,1), (6835500,1714638018397,0), (7289100,4833740668522,0),
  (7703939,1556925542786,0), (7930739,5480456182661,1), (10124100,166129691647,0), (10482239,6595643477036,0),
  (10765739,6200584100786,0), (11105939,6516942672161,1), (11541600,6994124422897,1), (11907000,5464764205897,0),
  (13285739,6840697805786,0), (13569239,2134203032036,0), (13600739,6202139452661,1), (13657439,7272843683411,0),
  (14175000,6329539848397,0), (14206500,573009742147,1), (14507939,5728379271536,1), (15592500,223228387147,1),
  (16077600,100804912897,0), (16152239,6958040463911,0), (16435739,455114274536,0), (16474500,4671361932772,1),
  (16719239,5808635428286,1), (17495100,7647372210397,1), (17860500,4321580577772,0), (20461439,5336430599036,0),
  (20613600,6860364161647,1), (20979000,3534572529022,1), (21546000,1954335024022,0), (21790739,6486077578286,0),
  (22357739,1743809711411,0), (22428000,6043182286522,0), (23012939,6092331610286,0), (23448600,6863474865397,0),
  (25263000,3531289008397,0), (25847939,7890318377786,0), (26932500,4906392882772,0), (27984600,1407300487897,0)
]

set_option maxRecDepth 4096 in
private def checkedArc73_0 : {xs : List Point // Path 8263584511875 (0,4158268630897,0) xs} :=
  ⟨arc73_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_0_ok : Path 8263584511875 (0,4158268630897,0) arc73_0 := checkedArc73_0.property

private def arc73_1 : List Point := [
  (28381500,2744280959647,1), (29402100,2846000972272,1), (30252600,2272076130397,0), (30618000,742715913397,1),
  (30862739,6419197447661,0), (31429739,2036215863911,0), (31461239,7182011133911,0), (31801439,7857655988411,0),
  (32368439,4911819537161,0), (33697739,6420752799536,1), (34335000,3397528747147,1), (34579739,6788507109536,0),
  (35355600,6014252741647,1), (36206100,2925323917897,0), (37056600,7740693322897,1), (37471439,1034327312786,1),
  (38020500,2108142042772,1), (38038439,7070647939661,1), (39651239,280223597036,0), (39934739,5633744750786,1),
  (41156939,6677143915286,1), (41309100,559633716022,0), (43123500,7646750069647,0), (43336739,4845181350161,0),
  (43368239,3883109807036,0), (43424939,4594527754661,0), (43974000,7072825227772,1), (45360000,6723043872772,0),
  (45604739,5996141737661,0), (45919739,4279724535161,0), (46486739,3489605782661,1), (46695600,4948836707272,0),
  (46826939,8117399751536,1), (48963600,5813612349772,0), (49077000,2551417327147,0), (49378439,5280437931536,1),
  (49605239,3096101758286,0), (49945439,7723895727161,0), (51558239,7400624480786,1), (52440239,7409092507661,1),
  (54066600,1292204449147,0), (54463500,1910612354647,0), (54676739,7007120456411,1), (55275239,3099212462036,1),
  (55615439,4493429882786,0), (56700000,627619874647,0), (57267000,6592394315272,1), (57826739,7447976304536,0)
]

set_option maxRecDepth 4096 in
private def checkedArc73_1 : {xs : List Point // Path 8263584511875 (27984600,1407300487897,0) xs} :=
  ⟨arc73_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_1_ok : Path 8263584511875 (27984600,1407300487897,0) arc73_1 := checkedArc73_1.property

private def arc73_2 : List Point := [
  (59566500,3137784984022,0), (60630239,6974458067036,1), (61197239,4028621615786,1), (61437600,2665580154772,1),
  (61803000,1136219937772,1), (61834500,2924701777147,0), (62135939,2233503608411,0), (62288100,1013796463522,0),
  (62653500,3436585360897,0), (63748739,6580954042661,0), (64102500,4508049985897,0), (65488500,4158268630897,1)
]

set_option maxRecDepth 4096 in
private def checkedArc73_2 : {xs : List Point // Path 8263584511875 (57826739,7447976304536,0) xs} :=
  ⟨arc73_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc73_2_ok : Path 8263584511875 (57826739,7447976304536,0) arc73_2 := checkedArc73_2.property

private def cycle73 : Orbit := (8263584511875, 4158268630897, (arc73_0 ++ (arc73_1 ++ arc73_2)))

set_option maxRecDepth 4096 in
private lemma cycle73_ok : OrbitValid cycle73 :=
  ⟨by decide, by decide, (joinPath arc73_0_ok (joinPath arc73_1_ok arc73_2_ok rfl) rfl), by decide +kernel⟩

private def cycle74 : Orbit := (14874452121375, 2743179638383, [
  (31944899,4772426291879,0), (39803519,805905726179,0), (66985380,10204015940533,0), (71237999,14688727706129,1),
  (89438580,13037244916033,1), (91683900,4395896540758,1), (105292019,2458622628554,1), (117879300,2743179638383,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle74 : {o : Orbit // OrbitValid o} :=
  ⟨cycle74, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle74_ok : OrbitValid cycle74 := checkedCycle74.property

private def cycle75 : Orbit := (14874452121375, 6474605657473, [
  (5613300,7182912901348,0), (38034479,451322827124,0), (77327579,10367624241374,1), (117879300,6474605657473,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle75 : {o : Orbit // OrbitValid o} :=
  ⟨cycle75, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle75_ok : OrbitValid cycle75 := checkedCycle75.property

private def cycle76 : Orbit := (14874452121375, 1528548774013, [
  (5613300,2236856017888,0), (6651839,11972452896419,1), (41579039,954340213919,0), (54511380,9068085881038,0),
  (62370000,1135044749638,1), (67983300,1843351993513,0), (77379419,6022672047869,0), (80872139,10870641628169,1),
  (85238039,2056151482169,1), (117879300,1528548774013,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle76 : {o : Orbit // OrbitValid o} :=
  ⟨cycle76, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle76_ok : OrbitValid cycle76 := checkedCycle76.property

private def cycle77 : Orbit := (14874452121375, 11731113737758, [
  (1174619,4862574486554,0), (12650699,5917165271879,1), (27370019,11473442096054,0), (32609099,3870944345129,0),
  (40467719,14778875900804,0), (46704719,8561512315679,1), (51943799,959014564754,0), (55402380,3328116371533,1),
  (66663119,6515291388929,0), (68874300,10977834605383,0), (71902199,13787245759379,1), (72598680,5025805162408,0),
  (74487600,11686141849258,1), (77855580,6161345347033,1), (78211980,5734112406283,1), (79760819,9820725193679,1),
  (80100900,12394449093133,0), (83825280,6442419650158,1), (83843100,7908503215258,0), (91236899,10875315979004,1),
  (95069700,9325117703008,1), (106278480,9275648625658,1), (117879300,11731113737758,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle77 : {o : Orbit // OrbitValid o} :=
  ⟨cycle77, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle77_ok : OrbitValid cycle77 := checkedCycle77.property

private def cycle78 : Orbit := (14874452121375, 8675602760008, [
  (1871100,13869855881758,1), (5595480,7917826438783,0), (5969700,8956677063133,0), (14594699,265016558129,0),
  (17196300,10373291550883,0), (22453319,11172948113804,0), (28690319,4955584528679,1), (34036200,12498213282508,1),
  (39649500,13206520526383,0), (48648719,2909363601929,1), (61746419,6214797406679,1), (67983419,14871885942929,1),
  (72598680,1970294184658,1), (83825280,3386908672408,1), (93180899,5223167265254,1), (97297200,11036626906258,1),
  (100665180,5511830404033,1), (101039519,1256646699554,0), (106278480,6220137647908,0), (106634880,5792904707158,1),
  (108523800,12453241394008,0), (112515599,2311237484879,0), (114137100,13161548637883,1), (117879300,8675602760008,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle78 : {o : Orbit // OrbitValid o} :=
  ⟨cycle78, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle78_ok : OrbitValid cycle78 := checkedCycle78.property

private def cycle79 : Orbit := (14874452121375, 710160538348, [
  (5613300,1418467782223,1), (18008039,12190621067024,1), (18586260,12641202557398,0), (46652760,1308286655398,1),
  (68652479,8113919374499,0), (96594239,2274319652774,0), (107945579,3155768667374,0), (117879300,710160538348,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle79 : {o : Orbit // OrbitValid o} :=
  ⟨cycle79, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle79_ok : OrbitValid cycle79 := checkedCycle79.property

private def cycle80 : Orbit := (14874452121375, 13075481094013, [
  (11226600,14492095581763,1), (21643319,5121190101119,1), (25136039,9969159681419,0), (29501939,1154669535419,1),
  (38669400,11344063386763,1), (49896000,12760677874513,0), (60936419,163039393994,1), (68795039,11070970949669,1),
  (76340880,1884226640788,1), (93180780,4009148372413,0), (103722239,52858267169,1), (104407380,5425762860163,1),
  (106652700,11658866606263,1), (108088139,6112820242544,1), (110020680,6134070104038,0), (112266000,12367173850138,1),
  (117879300,13075481094013,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle80 : {o : Orbit // OrbitValid o} :=
  ⟨cycle80, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle80_ok : OrbitValid cycle80 := checkedCycle80.property

private def cycle81 : Orbit := (14874452121375, 8553529857133, [
  (18694919,9219737229179,1), (55402380,150532490908,0), (57988019,4261586522054,0), (63227099,11533540892504,0),
  (71085719,7567020326804,0), (72242280,2275454222533,0), (72616500,3314304846883,0), (77322719,1349656741679,0),
  (78211980,2556528525658,0), (78229800,4022612090758,0), (82561799,8621611112129,0), (83843100,4730919334633,0),
  (96940800,11341786944133,0), (97281119,14177887936304,1), (100683000,6855841066258,0), (111891780,6806371988908,1),
  (117879300,8553529857133,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle81 : {o : Orbit // OrbitValid o} :=
  ⟨cycle81, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle81_ok : OrbitValid cycle81 := checkedCycle81.property

private def cycle82 : Orbit := (14874452121375, 5349153040723, [
  (12009179,8564660347874,0), (16839900,7474074772348,0), (39950939,2725060626149,0), (46652760,5947279157773,0),
  (117879300,5349153040723,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle82 : {o : Orbit // OrbitValid o} :=
  ⟨cycle82, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle82_ok : OrbitValid cycle82 := checkedCycle82.property

private def cycle83 : Orbit := (14874452121375, 5806911761758, [
  (3724380,14729334440158,1), (9337680,563189562658,1), (9355500,2029273127758,0), (12417419,3510351566429,0),
  (14950980,1271496806533,1), (22453200,8640140737258,0), (23893499,4564942351754,1), (26177580,2688111294283,0),
  (43391700,5851883650258,0), (43851899,2518721425004,1), (49005000,6560190894133,1), (51710519,13426652980679,1),
  (57947519,7209289395554,1), (63186599,14481243766004,1), (77905919,5163068468804,0), (91003619,8468502273554,1),
  (97240619,2251138688429,1), (102479699,9523093058879,0), (112266000,5098604517883,1), (115633980,14448260137033,0),
  (115990380,14021027196283,1), (117879300,5806911761758,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle83 : {o : Orbit // OrbitValid o} :=
  ⟨cycle83, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle83_ok : OrbitValid cycle83 := checkedCycle83.property

private def cycle84 : Orbit := (14874452121375, 1032417004033, [
  (17214120,4196189360008,1), (18541019,2067980451629,1), (19085220,9390442481758,0), (22453200,3865645979533,1),
  (22809600,3438413038783,0), (32636639,6758548422179,0), (34054020,6321111091633,1), (37875719,14030502792629,0),
  (39649500,5563334770408,1), (50893920,8446032823258,1), (57834119,11984281865879,1), (62476920,9435414370258,1),
  (73703520,10852028858008,1), (91888139,14628628909679,0), (104985839,3059610593054,1), (111222839,11716699129304,1),
  (117879300,1032417004033,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle84 : {o : Orbit // OrbitValid o} :=
  ⟨cycle84, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle84_ok : OrbitValid cycle84 := checkedCycle84.property

private def cycle85 : Orbit := (14874452121375, 2117380700773, [
  (5613300,2825687944648,0), (11226600,3533995188523,1), (20854379,8133952306649,1), (60147479,3175801599524,1),
  (99440579,13092103013774,1), (117879300,2117380700773,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle85 : {o : Orbit // OrbitValid o} :=
  ⟨cycle85, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle85_ok : OrbitValid cycle85 := checkedCycle85.property

private def cycle86 : Orbit := (14874452121375, 14536889715763, [
  (3476639,9268007056169,0), (5613300,370744838263,0), (11226600,1079052082138,0), (38669400,12805472008513,0),
  (42769739,4309856349044,1), (82062839,14226157763294,1), (116990039,3208045080794,1), (117879300,14536889715763,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle86 : {o : Orbit // OrbitValid o} :=
  ⟨cycle86, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle86_ok : OrbitValid cycle86 := checkedCycle86.property

private def cycle87 : Orbit := (14874452121375, 10602284970538, [
  (7858620,2669243839138,1), (36646139,13685268595244,1), (44504759,9718748029544,0), (57754620,2354440619638,0),
  (79431959,13575087468419,1), (117879300,10602284970538,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle87 : {o : Orbit // OrbitValid o} :=
  ⟨cycle87, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle87_ok : OrbitValid cycle87 := checkedCycle87.property

private def cycle88 : Orbit := (14874452121375, 14271883234408, [
  (5987520,1144588981258,0), (17214120,2561203469008,1), (22809600,1803427147783,0), (22997639,11022701122679,1),
  (23183820,2842277772133,0), (28797120,3550585016008,0), (40023720,4967199503758,0), (42332339,8110771342304,0),
  (45637020,5675506747633,1), (62290739,6064550415554,1), (67529819,13336504786004,0), (81625439,3152620635179,1),
  (86864519,10424575005629,0), (114511320,4922227615258,0), (114681539,4411833513179,1), (117879300,14271883234408,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle88 : {o : Orbit // OrbitValid o} :=
  ⟨cycle88, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle88_ok : OrbitValid cycle88 := checkedCycle88.property

private def cycle89 : Orbit := (14874452121375, 4893832518913, [
  (11226600,6310447006663,1), (22788659,14025828441794,1), (40914720,9395518557763,0), (58589039,4219708154369,0),
  (97882139,14136009568619,1), (117879300,4893832518913,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle89 : {o : Orbit // OrbitValid o} :=
  ⟨cycle89, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle89_ok : OrbitValid cycle89 := checkedCycle89.property

private def cycle90 : Orbit := (14874452121375, 11397779611633, [
  (3724380,5445750168658,1), (4762919,355164752804,1), (9355500,7620140977633,1), (16238999,1409755538129,0),
  (32165100,10026137012383,1), (36197399,14237986732754,0), (55532099,11326056952379,0), (70251419,2007881655179,0),
  (81954180,914832402283,1), (83349119,5313315459929,1), (89586119,13970403996179,0), (99168300,4078604758258,1),
  (104763780,3320828437033,0), (109544519,11924183069429,0), (112266000,10689472367758,0), (115990380,4737442924783,1),
  (117879300,11397779611633,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle90 : {o : Orbit // OrbitValid o} :=
  ⟨cycle90, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle90_ok : OrbitValid cycle90 := checkedCycle90.property

private def cycle91 : Orbit := (14874452121375, 10123547663413, [
  (10620839,6924153994619,0), (13471920,2898813775888,1), (16839900,12248469395038,1), (53406659,6813972867794,0),
  (57754620,1875703312513,1), (57772559,12873934843169,1), (89207039,11882304701744,1), (112266000,9415240419538,1),
  (117879300,10123547663413,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle91 : {o : Orbit // OrbitValid o} :=
  ⟨cycle91, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle91_ok : OrbitValid cycle91 := checkedCycle91.property

private def cycle92 : Orbit := (14874452121375, 11472970950163, [
  (1945739,4670449127744,0), (11226600,12889585437913,0), (41238839,14586750541994,0), (44731559,4560268000919,0),
  (57754620,3225126599263,1), (68981220,4641741087013,1), (74594520,5350048330888,0), (84024659,14476569415169,1),
  (112266000,10764663706288,1), (117879300,11472970950163,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle92 : {o : Orbit // OrbitValid o} :=
  ⟨cycle92, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle92_ok : OrbitValid cycle92 := checkedCycle92.property

private def cycle93 : Orbit := (14874452121375, 9316718802883, [
  (6293819,5613809442179,1), (7484400,344827047133,0), (11226600,10733333290633,0), (18711000,1761441534883,1),
  (19391519,8919243246929,1), (22809600,11722714837633,0), (25628519,2701879661804,1), (28422900,12431022081508,1),
  (30867599,9973834032254,0), (45586919,655658735054,1), (50876100,389798935633,1), (58684619,3961092539804,0),
  (64921619,12618181076054,1), (97977719,13877393954054,0), (104214719,7660030368929,0), (112248180,7142327993908,1),
  (114137100,13802664680758,0), (117879300,9316718802883,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle93 : {o : Orbit // OrbitValid o} :=
  ⟨cycle93, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle93_ok : OrbitValid cycle93 := checkedCycle93.property

private def cycle94 : Orbit := (14874452121375, 820764720883, [
  (3345419,5857066475429,0), (3724380,9743187399283,1), (4098600,10782038023633,1), (8584499,13129020845879,1),
  (47877599,8170870138754,1), (101039400,13570295110633,0), (101890019,8768996255804,1), (114987719,12074430060554,1),
  (115990380,9034880155408,0), (116008200,10500963720508,1), (117879300,820764720883,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle94 : {o : Orbit // OrbitValid o} :=
  ⟨cycle94, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle94_ok : OrbitValid cycle94 := checkedCycle94.property

private def cycle95 : Orbit := (14874452121375, 5117678760763, [
  (244739,2757304107419,1), (43903739,3859115375669,1), (51143400,3307560248638,0), (79209900,6849096468013,1),
  (83196839,13775416789919,1), (117879300,5117678760763,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle95 : {o : Orbit // OrbitValid o} :=
  ⟨cycle95, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle95_ok : OrbitValid cycle95 := checkedCycle95.property

private def cycle96 : Orbit := (14874452121375, 4453568988283, [
  (3232019,10632058945754,1), (11600820,6909034100383,1), (13471920,12103287222133,0), (17196300,6151257779158,1),
  (28422900,7567872266908,0), (28440720,9033955832008,0), (34036200,8276179510783,0), (37286039,13276405989554,1),
  (50383739,1707387672929,1), (61859819,2761978458254,0), (101152919,12678279872504,1), (117879300,4453568988283,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle96 : {o : Orbit // OrbitValid o} :=
  ⟨cycle96, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle96_ok : OrbitValid cycle96 := checkedCycle96.property

private def cycle97 : Orbit := (14874452121375, 8882290359973, [
  (57936179,2705027693999,0), (117879300,8882290359973,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle97 : {o : Orbit // OrbitValid o} :=
  ⟨cycle97, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle97_ok : OrbitValid cycle97 := checkedCycle97.property

private def cycle98 : Orbit := (14874452121375, 7984503336763, [
  (528239,7465043162669,1), (22453200,10817732312263,1), (35455439,11321382601544,0), (54511380,649588322413,0),
  (71255819,1515262314119,0), (74748539,6363231894419,1), (84823200,10424228287888,0), (117879300,7984503336763,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle98 : {o : Orbit // OrbitValid o} :=
  ⟨cycle98, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle98_ok : OrbitValid cycle98 := checkedCycle98.property

private def cycle99 : Orbit := (14874452121375, 6940364516038, [
  (2376659,7264713841169,0), (6742559,13324675816544,1), (16839900,9065286247663,1), (33679800,11190207979288,0),
  (38177039,12333045675119,1), (52765020,4673781335638,1), (63367920,14275279530388,0), (80962859,12222864548294,1),
  (91434420,2942363628388,1), (117879300,6940364516038,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle99 : {o : Orbit // OrbitValid o} :=
  ⟨cycle99, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle99_ok : OrbitValid cycle99 := checkedCycle99.property

private def cycle100 : Orbit := (14874452121375, 892136707723, [
  (1746360,10698256995148,0), (7359660,11406564239023,1), (24199560,13531485970648,0), (38930339,13542843987149,0),
  (50281679,14424293001749,0), (89574779,9466142294624,0), (106652700,14349974341348,0), (117516539,3626542572899,0),
  (117879300,892136707723,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle100 : {o : Orbit // OrbitValid o} :=
  ⟨cycle100, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle100_ok : OrbitValid cycle100 := checkedCycle100.property

private def cycle101 : Orbit := (14874452121375, 6714378702523, [
  (59126879,13993584960524,0), (59999940,4699638097723,0), (70478219,581853749,0), (89812800,3172842483148,1),
  (98419979,9035434253399,0), (117879300,6714378702523,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle101 : {o : Orbit // OrbitValid o} :=
  ⟨cycle101, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle101_ok : OrbitValid cycle101 := checkedCycle101.property

private def cycle102 : Orbit := (14874452121375, 12189677094163, [
  (2245320,3548328718888,1), (19085220,5673250450513,1), (35301420,1108603767763,0), (48076859,6563561215919,0),
  (79511339,5571931074494,1), (83004059,10419900654794,0), (84199500,7939833630913,1), (117879300,12189677094163,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle102 : {o : Orbit // OrbitValid o} :=
  ⟨cycle102, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle102_ok : OrbitValid cycle102 := checkedCycle102.property

private def cycle103 : Orbit := (14874452121375, 6594989892598, [
  (18586260,3651579790273,0), (24199560,4359887034148,1), (25276979,6761696454374,1), (53218739,922096732649,0),
  (92511839,10838398146899,0), (103863179,11719847161499,1), (106652700,5178375404848,1), (117879300,6594989892598,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle103 : {o : Orbit // OrbitValid o} :=
  ⟨cycle103, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle103_ok : OrbitValid cycle103 := checkedCycle103.property

private def cycle104 : Orbit := (14874452121375, 5713105379473, [
  (3209339,471355759274,1), (24199560,3478002521023,1), (29812860,4186309764898,0), (81795539,5429506466399,1),
  (93146879,6310955480999,1), (117879300,5713105379473,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle104 : {o : Orbit // OrbitValid o} :=
  ⟨cycle104, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle104_ok : OrbitValid cycle104 := checkedCycle104.property

private def cycle105 : Orbit := (14874452121375, 14234193947773, [
  (45348779,6330988413149,0), (117879300,14234193947773,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle105 : {o : Orbit // OrbitValid o} :=
  ⟨cycle105, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle105_ok : OrbitValid cycle105 := checkedCycle105.property

private def cycle106 : Orbit := (24350029028325, 20256470098927, [
  (106920,17274833891377,0), (356400,10317682740427,0), (605880,3360531589477,1), (997920,16777894523452,0),
  (1134119,18923989879826,1), (1247400,9820743372502,1), (1383599,15445414304351,0), (1496880,2863592221552,0),
  (1603800,24231985042327,1), (1746360,20256470098927,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle106 : {o : Orbit // OrbitValid o} :=
  ⟨cycle106, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle106_ok : OrbitValid cycle106 := checkedCycle106.property

private def cycle107 : Orbit := (24350029028325, 20297718030652, [
  (106920,17316081823102,1), (249480,13340566879702,0), (356400,10358930672152,0), (748440,23776293606127,0),
  (855360,20794657398577,1), (997920,16819142455177,1), (1104840,13837506247627,0), (1111439,5738401038401,1),
  (1247400,9861991304227,1), (1354320,6880355096677,1), (1360919,2259825462926,0), (1603800,24273232974052,1),
  (1746360,20297718030652,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle107 : {o : Orbit // OrbitValid o} :=
  ⟨cycle107, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle107_ok : OrbitValid cycle107 := checkedCycle107.property

private def cycle108 : Orbit := (24350029028325, 693165337927, [
  (142560,21067679422852,1), (249480,18086043215302,0), (392040,14110528271902,0), (748440,4171740913402,0),
  (891000,196225970002,0), (1140480,17589103847377,1), (1247400,14607467639827,0), (1412759,16517860529201,1),
  (1639440,3674801545477,1), (1662239,13039284953726,0), (1746360,693165337927,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle108 : {o : Orbit // OrbitValid o} :=
  ⟨cycle108, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle108_ok : OrbitValid cycle108 := checkedCycle108.property

private def cycle109 : Orbit := (24350029028325, 5134192653652, [
  (142560,1158677710252,1), (249480,22527070531027,1), (392040,18551555587627,0), (498960,15569919380077,1),
  (641520,11594404436677,1), (748440,8612768229127,0), (891000,4637253285727,1), (997920,1655617078177,1),
  (1140480,22030131163102,0), (1247400,19048494955552,1), (1299359,19405215749951,0), (1389960,15072980012152,0),
  (1496880,12091343804602,1), (1548839,15926640174476,0), (1639440,8115828861202,0), (1746360,5134192653652,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle109 : {o : Orbit // OrbitValid o} :=
  ⟨cycle109, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle109_ok : OrbitValid cycle109 := checkedCycle109.property

private def cycle110 : Orbit := (24350029028325, 17932836611752, [
  (249480,10975685460802,1), (356400,7994049253252,0), (605880,1036898102302,0), (748440,21411412187227,0),
  (855360,18429775979677,1), (997920,14454261036277,1), (1104840,11472624828727,0), (1247400,7497109885327,0),
  (1247519,12860543916251,1), (1354320,4515473677777,1), (1496880,539958734377,1), (1496999,9381968340776,0),
  (1603800,21908351555152,0), (1746360,17932836611752,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle110 : {o : Orbit // OrbitValid o} :=
  ⟨cycle110, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle110_ok : OrbitValid cycle110 := checkedCycle110.property

private def cycle111 : Orbit := (24350029028325, 8019583687177, [
  (106920,5037947479627,1), (249480,1062432536227,0), (294959,15940389485051,0), (356400,22430825357002,1),
  (544439,12461813909576,1), (605880,15473674206052,0), (855360,8516523055102,0), (997920,4541008111702,0),
  (1104840,1559371904152,0), (1247400,21933885989077,0), (1354320,18952249781527,1), (1603800,11995098630577,0),
  (1746360,8019583687177,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle111 : {o : Orbit // OrbitValid o} :=
  ⟨cycle111, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle111_ok : OrbitValid cycle111 := checkedCycle111.property

private def cycle112 : Orbit := (24350029028325, 21440874995602, [
  (142560,17465360052202,1), (392040,10508208901252,0), (482879,24313719625226,1), (498960,7526572693702,1),
  (641520,3551057750302,1), (732359,20835144049751,0), (748440,569421542752,0), (891000,20943935627677,1),
  (997920,17962299420127,1), (1140480,13986784476727,1), (1247400,11005148269177,1), (1389960,7029633325777,1),
  (1639440,72482174827,0), (1746360,21440874995602,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle112 : {o : Orbit // OrbitValid o} :=
  ⟨cycle112, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle112_ok : OrbitValid cycle112 := checkedCycle112.property

private def cycle113 : Orbit := (24350029028325, 22951334971627, [
  (249480,15994183820677,1), (356400,13012547613127,0), (498960,9037032669727,1), (605880,6055396462177,0),
  (816599,12186827698076,1), (1066079,8708252122601,0), (1104840,16491123188602,0), (1247400,12515608245202,1),
  (1354320,9533972037652,0), (1496880,5558457094252,0), (1603800,2576820886702,1), (1746360,22951334971627,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle113 : {o : Orbit // OrbitValid o} :=
  ⟨cycle113, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle113_ok : OrbitValid cycle113 := checkedCycle113.property

private def cycle114 : Orbit := (24350029028325, 7579605748777, [
  (106920,4597969541227,1), (204239,21123879571826,1), (249480,622454597827,0), (498960,18015332475202,0),
  (605880,15033696267652,0), (748440,11058181324252,1), (855360,8076545116702,0), (1247400,21493908050677,1),
  (1496880,14536756899727,0), (1701119,252426118976,1), (1746360,7579605748777,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle114 : {o : Orbit // OrbitValid o} :=
  ⟨cycle114, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle114_ok : OrbitValid cycle114 := checkedCycle114.property

private def cycle115 : Orbit := (24350029028325, 19309731856477, [
  (142560,15334216913077,1), (498960,5395429554577,0), (641520,1419914611177,0), (748440,22788307431952,1),
  (891000,18812792488552,0), (997920,15831156281002,0), (1072559,10358169391601,0), (1140480,11855641337602,1),
  (1247400,8874005130052,1), (1322039,6879593816126,1), (1639440,22291368064027,1), (1746360,19309731856477,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle115 : {o : Orbit // OrbitValid o} :=
  ⟨cycle115, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle115_ok : OrbitValid cycle115 := checkedCycle115.property

private def cycle116 : Orbit := (24350029028325, 10563206143552, [
  (106920,7581569936002,1), (356400,624418785052,1), (605880,18017296662427,1), (748440,14041781719027,1),
  (1104840,4102994360527,0), (1224839,19790196446051,1), (1474319,16311620870576,1), (1496880,17520357294502,0),
  (1603800,14538721086952,1), (1746360,10563206143552,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle116 : {o : Orbit // OrbitValid o} :=
  ⟨cycle116, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle116_ok : OrbitValid cycle116 := checkedCycle116.property

private def cycle117 : Orbit := (193367877577875, 163901188245482, [
  (12349260,27622874523932,1), (39293100,99445229052857,0), (61508279,167418281853166,0), (96548760,82870839546182,0),
  (105292019,189517467862066,1), (112027979,29298369297541,0), (117879300,163901188245482,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle117 : {o : Orbit // OrbitValid o} :=
  ⟨cycle117, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle117_ok : OrbitValid cycle117 := checkedCycle117.property

private def cycle118 : Orbit := (193367877577875, 61381637657027, [
  (21194579,46043088498751,0), (38034479,128915036032126,0), (67359600,144253585190402,1), (117879300,61381637657027,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle118 : {o : Orbit // OrbitValid o} :=
  ⟨cycle118, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle118_ok : OrbitValid cycle118 := checkedCycle118.property

private def cycle119 : Orbit := (193367877577875, 6472483377047, [
  (24739139,65200638395236,0), (41164200,132315070372172,0), (41579039,148072585928611,0), (47192339,46784650054486,0),
  (64032239,129656597587861,0), (64740060,170988645887747,0), (67359600,89344430910422,1), (87608099,52309446556711,0),
  (108523800,21819140327672,0), (117879300,6472483377047,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle119 : {o : Orbit // OrbitValid o} :=
  ⟨cycle119, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle119_ok : OrbitValid cycle119 := checkedCycle119.property

private def cycle120 : Orbit := (193367877577875, 31431202472357, [
  (2119079,35085211483666,1), (2920979,48239488869916,1), (8072460,12664433401307,1), (12223019,84808380003691,1),
  (18176400,112110770441357,0), (29062919,167680327537066,1), (35016300,84486787930232,0), (46029060,33272801306432,0),
  (46704719,70338674878816,1), (62742719,140056345025941,1), (62868960,5648818795307,1), (69478679,173205124039291,0),
  (70280579,186359401425541,0), (79922700,10822834567232,1), (85536000,1614840396857,0), (87120479,75863471381041,0),
  (92271960,67912398423557,1), (96548760,143768731350932,1), (96762600,176566729633982,1), (103960379,158735418914416,1),
  (113262419,1936432470316,0), (113388660,116144748839807,1), (117879300,31431202472357,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle120 : {o : Orbit // OrbitValid o} :=
  ⟨cycle120, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle120_ok : OrbitValid cycle120 := checkedCycle120.property

private def cycle121 : Orbit := (193367877577875, 72294384582107, [
  (4864979,145908698633041,0), (5613300,63086390411732,1), (15770819,15418266961441,1), (21704879,35412768588541,0),
  (22453200,35462407900607,1), (29189160,101759965927307,0), (31808819,85135937108566,1), (32610719,98290214494816,0),
  (37956600,92902752487232,1), (39346679,131438993508166,0), (46029060,74135983416182,0), (48648719,168007884641941,0),
  (50305860,149992316343557,0), (54796500,65278769976107,0), (62868960,46512000905057,1), (71636400,37654787464982,0),
  (72224579,90660733610791,0), (72972900,145958337945107,1), (82328519,140383902130816,0), (83130419,153538179517066,1),
  (83985660,94744351321307,1), (89866379,186686958530416,1), (96548760,184631913460682,1), (99168419,29887972086316,1),
  (105316200,175774700020607,1), (105904379,63036751099666,1), (106652700,90710372922857,0), (116008319,112759919619691,0),
  (116810219,125914197005941,0), (117879300,72294384582107,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle121 : {o : Orbit // OrbitValid o} :=
  ⟨cycle121, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle121_ok : OrbitValid cycle121 := checkedCycle121.property

private def cycle122 : Orbit := (193367877577875, 103854875589152, [
  (20378099,92177686958701,1), (51812579,182416029828376,1), (67359600,186726823122527,0), (68652479,71920099783876,0),
  (88315920,113676736037552,0), (104577599,119801669469826,0), (105155820,86052753526427,1), (117879300,103854875589152,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle122 : {o : Orbit // OrbitValid o} :=
  ⟨cycle122, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle122_ok : OrbitValid cycle122 := checkedCycle122.property

private def cycle123 : Orbit := (193367877577875, 116155586531672, [
  (9355500,100808929581047,1), (16839900,88531604020547,1), (23575860,154829162047247,0), (25011299,131359894533211,0),
  (35115239,181083063053236,1), (50519700,33283638998297,0), (57255660,99581197024997,0), (63181739,61379138838361,0),
  (68795039,153459080542111,1), (74095560,71957214513872,0), (75530999,186607859555461,1), (85634939,42963150497611,1),
  (90935460,44333232002747,0), (92370899,76111929510961,1), (96861539,33755156327236,1), (101039400,143779569042797,0),
  (102474839,125835098030986,1), (109210799,158983877044336,0), (110394900,128432912092172,1), (117879300,116155586531672,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle123 : {o : Orbit // OrbitValid o} :=
  ⟨cycle123, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle123_ok : OrbitValid cycle123 := checkedCycle123.property

private def cycle124 : Orbit := (193367877577875, 183199327731107, [
  (1336500,98135000633357,1), (9161219,4993632115816,1), (12563100,79719012292607,0), (16699079,51296688515416,1),
  (42841019,170737527182566,1), (46029060,185040926565182,0), (46242900,24471047270357,1), (49576979,10518428618041,1),
  (58592160,81560611126682,0), (63082800,190214942337107,0), (77322719,156267822057691,0), (79922700,162590959825982,1),
  (92271960,26312646104432,0), (93360719,32617614626941,1), (100096679,65766393640291,1), (110200619,115489562160316,1),
  (113388660,74544996520682,0), (117738479,161792618559916,1), (117879300,183199327731107,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle124 : {o : Orbit // OrbitValid o} :=
  ⟨cycle124, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle124_ok : OrbitValid cycle124 := checkedCycle124.property

private def cycle125 : Orbit := (193367877577875, 54284567051402, [
  (12009179,176520001940626,1), (79368779,121272036918376,0), (81614099,3409711537576,0), (84199500,109532532073652,0),
  (88315920,64106427499802,1), (117879300,54284567051402,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle125 : {o : Orbit // OrbitValid o} :=
  ⟨cycle125, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle125_ok : OrbitValid cycle125 := checkedCycle125.property

private def cycle126 : Orbit := (193367877577875, 65051733040982, [
  (12417419,32835986030191,0), (19153379,65984765043541,1), (19955279,79139042429791,1), (27852660,179581641483932,1),
  (29257319,115707933563566,1), (30059219,128862210949816,1), (32343300,94868095116482,0), (33679800,9803768018732,1),
  (44692560,151957658972807,1), (46899119,18366280905316,0), (50519700,175547663085482,1), (53635079,51515059918666,1),
  (61532460,124333676461682,0), (62937119,88083951052441,0), (70474979,134387007452041,0), (78372360,96709693950557,0),
  (87314879,23891077407541,1), (90935460,186597256089932,1), (95212260,69085711439432,1), (99702900,177740042649857,0),
  (104154779,106763024940916,1), (112266000,74259727211357,1), (117879300,65051733040982,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle126 : {o : Orbit // OrbitValid o} :=
  ⟨cycle126, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle126_ok : OrbitValid cycle126 := checkedCycle126.property

private def cycle127 : Orbit := (193367877577875, 7969448231432, [
  (18541019,172768381232791,1), (21116700,56201798647682,0), (21330540,88999796930732,1), (25607340,164856129858107,0),
  (33679800,146089360787057,1), (36182819,75426728574541,1), (42447240,137232147346982,1), (45484859,111995619708316,1),
  (55010340,33751831908482,1), (62324759,1499689663816,0), (69060719,34648468677166,0), (79164659,84371637197191,1),
  (79966559,97525914583441,1), (88690140,171871744464107,1), (103542419,20178763552291,0), (105316200,111449763669932,0),
  (111143340,135039767782607,0), (112844459,56747654686066,1), (113646359,69901932072316,1), (117879300,7969448231432,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle127 : {o : Orbit // OrbitValid o} :=
  ⟨cycle127, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle127_ok : OrbitValid cycle127 := checkedCycle127.property

private def cycle128 : Orbit := (193367877577875, 74588254855802, [
  (4014479,40751221493326,0), (16839900,46964272344677,0), (20854379,123623169026701,1), (67359600,157460202389177,1),
  (105053879,151247151537826,0), (117879300,74588254855802,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle128 : {o : Orbit // OrbitValid o} :=
  ⟨cycle128, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle128_ok : OrbitValid cycle128 := checkedCycle128.property

private def cycle129 : Orbit := (193367877577875, 24985525674797, [
  (9089939,178244234810986,0), (16839900,190729420741547,0), (25929839,67748304766486,0), (42769739,150620252299861,0),
  (67359600,107857473208172,0), (70836239,30916328084986,1), (110394900,37262851235297,0), (117879300,24985525674797,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle129 : {o : Orbit // OrbitValid o} :=
  ⟨cycle129, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle129_ok : OrbitValid cycle129 := checkedCycle129.property

private def cycle130 : Orbit := (193367877577875, 100563868339622, [
  (7456979,110294333166361,0), (13070279,9006397292236,0), (36646139,125027123838961,0), (94303440,61890292824047,1),
  (103658940,46543635873422,0), (117879300,100563868339622,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle130 : {o : Orbit // OrbitValid o} :=
  ⟨cycle130, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle130_ok : OrbitValid cycle130 := checkedCycle130.property

private def cycle131 : Orbit := (193367877577875, 6986776916807, [
  (10274159,90704407891441,1), (21116700,55219127333057,0), (25607340,163873458543482,0), (27915959,186730632811066,0),
  (44755859,76234702766566,1), (59287140,108625493521232,0), (67529819,179101151927041,0), (71850240,5145178082732,0),
  (77463540,189305061490232,0), (77633759,35456442869191,0), (85171619,81759499268791,0), (88690140,170889073149482,0),
  (92966940,53377528498982,0), (94473659,118328390402566,0), (95275559,131482667788816,1), (109806840,25753545987857,1),
  (112115459,20986737744316,1), (117879300,6986776916807,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle131 : {o : Orbit // OrbitValid o} :=
  ⟨cycle131, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle131_ok : OrbitValid cycle131 := checkedCycle131.property

private def cycle132 : Orbit := (193367877577875, 168695746153622, [
  (1333379,169254612043861,1), (16839900,141071763642497,1), (19459440,59427548665172,1), (64202339,156363420205336,0),
  (97882139,128739437694211,1), (117879300,168695746153622,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle132 : {o : Orbit // OrbitValid o} :=
  ⟨cycle132, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle132_ok : OrbitValid cycle132 := checkedCycle132.property

private def cycle133 : Orbit := (193367877577875, 39720650263982, [
  (4762919,177397854981691,1), (11226600,21304661923232,1), (12300779,30333033803416,0), (15503400,97160994850607,1),
  (21602819,66901924937191,0), (27852660,154250558706932,0), (40415760,50770243268432,0), (50519700,150216580308482,0),
  (55282619,39277942426066,0), (61532460,99002593684682,0), (72924419,135304167345691,1), (78372360,71378611173557,0),
  (79660379,168452946359041,0), (96500279,57957016314541,0), (112266000,48928644434357,0), (112538279,127674686461666,1),
  (117879300,39720650263982,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle133 : {o : Orbit // OrbitValid o} :=
  ⟨cycle133, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle133_ok : OrbitValid cycle133 := checkedCycle133.property

private def cycle134 : Orbit := (193367877577875, 986508457622, [
  (10620839,181039388772586,1), (27460739,70543458728086,1), (43783740,45184880475422,0), (50519700,111482438502122,0),
  (77980439,125791423750336,1), (84199500,56234473479872,0), (88084379,175514592270361,1), (99310979,166306598099986,1),
  (103658940,140334153569297,0), (117879300,986508457622,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle134 : {o : Orbit // OrbitValid o} :=
  ⟨cycle134, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle134_ok : OrbitValid cycle134 := checkedCycle134.property

private def cycle135 : Orbit := (193367877577875, 18237849314372, [
  (2619540,129961511914922,0), (7559039,59188145759086,0), (12049679,16831372575361,0), (16839900,183981744381122,1),
  (41238839,31564163247961,1), (50519700,128733779358872,0), (58078739,114436110781336,0), (69979140,19465581870422,0),
  (79409279,154951285130986,0), (96249179,44455355086486,0), (103658940,157585494426047,0), (117879300,18237849314372,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle135 : {o : Orbit // OrbitValid o} :=
  ⟨cycle135, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle135_ok : OrbitValid cycle135 := checkedCycle135.property

private def cycle136 : Orbit := (193367877577875, 6673777905482, [
  (4276800,82530110832857,0), (11907119,129028589161816,0), (16839900,172417672972232,1), (21116700,54906128321732,0),
  (28747019,18532659117316,1), (33465960,111995692178057,1), (45586919,101404606650691,1), (46388819,114558884036941,0),
  (62426819,184276554184066,0), (63228719,4062953992441,0), (69964679,37211733005791,1), (72972900,80337731268482,0),
  (88476300,137778075855107,0), (89812800,52713748757357,0), (96106619,156652571672941,0), (96908519,169806849059191,0),
  (106652700,25089766246232,1), (117879300,6673777905482,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle136 : {o : Orbit // OrbitValid o} :=
  ⟨cycle136, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle136_ok : OrbitValid cycle136 := checkedCycle136.property

private def cycle137 : Orbit := (193367877577875, 190942847014607, [
  (27852660,112104877879682,1), (31590119,13234552928941,0), (32343300,27391331512232,1), (33679800,135694881992357,1),
  (47628119,82952223076066,1), (72005879,18759349431166,0), (78372360,29232930346307,0), (81307919,55328240564941,0),
  (88845779,101631296964541,1), (95426100,34406946118232,1), (114987719,27704258053816,1), (117879300,190942847014607,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle137 : {o : Orbit // OrbitValid o} :=
  ⟨cycle137, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle137_ok : OrbitValid cycle137 := checkedCycle137.property

private def cycle138 : Orbit := (193367877577875, 74822732594297, [
  (244739,81250936534111,1), (7484400,62545407033797,0), (24324300,34921424522672,0), (56377739,35210965682236,0),
  (90057539,7586983171111,1), (117879300,74822732594297,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle138 : {o : Orbit // OrbitValid o} :=
  ⟨cycle138, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle138_ok : OrbitValid cycle138 := checkedCycle138.property

private def cycle139 : Orbit := (193367877577875, 75009469029182, [
  (3232019,125600158130791,1), (4033919,138754435517041,1), (21330540,156039817728482,1), (37713719,111130453005916,1),
  (37956600,95617836934307,0), (43783740,119207841046982,0), (47015759,147699344139691,0), (71636400,40369871912057,1),
  (80695559,120075361628566,0), (88476300,12745889400932,0), (105073319,55882487983666,0), (105530040,17919905172857,1),
  (114375359,92451379117441,0), (117879300,75009469029182,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle139 : {o : Orbit // OrbitValid o} :=
  ⟨cycle139, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle139_ok : OrbitValid cycle139 := checkedCycle139.property

private def cycle140 : Orbit := (193367877577875, 105383475411902, [
  (57936179,82620298543126,0), (117879300,105383475411902,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle140 : {o : Orbit // OrbitValid o} :=
  ⟨cycle140, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle140_ok : OrbitValid cycle140 := checkedCycle140.property

private def cycle141 : Orbit := (193367877577875, 93821044677047, [
  (33679800,38573079654797,0), (35455439,132568216297861,0), (64740060,64969329609872,0), (74844000,164415666649922,1),
  (81484499,36805076925961,1), (85975139,187816181320111,1), (108428339,169400192979361,1), (117879300,93821044677047,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle141 : {o : Orbit // OrbitValid o} :=
  ⟨cycle141, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle141_ok : OrbitValid cycle141 := checkedCycle141.property

private def cycle142 : Orbit := (193367877577875, 112355924115122, [
  (25827779,7878145042111,0), (36299340,168831621693422,0), (38177039,133106865759211,0), (43783740,156554296132922,1),
  (50519700,29483976581747,0), (53139240,141207639182297,1), (55016939,22610935714711,1), (84199500,167603889137372,0),
  (105536639,77858900736961,1), (110027279,35502127553236,1), (115640579,127582069256986,0), (117879300,112355924115122,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle142 : {o : Orbit // OrbitValid o} :=
  ⟨cycle142, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle142_ok : OrbitValid cycle142 := checkedCycle142.property

private def cycle143 : Orbit := (193367877577875, 96866990685152, [
  (2007299,163366764418201,0), (18847199,52870834373701,0), (20956320,23816903600177,1), (50281679,143109177243376,0),
  (54636120,161936816155802,0), (69366899,108118799395951,0), (83961479,115485194732251,0), (88315920,106688851133552,0),
  (101039400,124490973196277,0), (117879300,96866990685152,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle143 : {o : Orbit // OrbitValid o} :=
  ⟨cycle143, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle143_ok : OrbitValid cycle143 := checkedCycle143.property

private def cycle144 : Orbit := (193367877577875, 125577977514677, [
  (12723480,143380099577402,0), (16839900,97953995003552,0), (23201759,176847559045501,1), (25447079,58985233664701,0),
  (59126879,31361251153576,0), (117879300,125577977514677,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle144 : {o : Orbit // OrbitValid o} :=
  ⟨cycle144, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle144_ok : OrbitValid cycle144 := checkedCycle144.property

private def cycle145 : Orbit := (193367877577875, 77634870998372, [
  (22255679,119939070143236,0), (26943840,149457225527297,0), (62671439,125463866645461,1), (67359600,160506818531747,0),
  (69979140,78862603554422,0), (72775379,175187035165486,1), (79511339,14967936600961,0), (111143340,11337312971672,0),
  (117681779,138355058483986,0), (117879300,77634870998372,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle145 : {o : Orbit // OrbitValid o} :=
  ⟨cycle145, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle145_ok : OrbitValid cycle145 := checkedCycle145.property

private def cycle146 : Orbit := (193367877577875, 21965599370402, [
  (5069099,113468898775576,1), (19663679,120835294111876,0), (21908999,2972968731076,1), (54636120,87035424841052,0),
  (101039400,49589581881527,1), (103863179,148459276623001,1), (105155820,4163477307677,0), (117879300,21965599370402,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle146 : {o : Orbit // OrbitValid o} :=
  ⟨cycle146, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle146_ok : OrbitValid cycle146 := checkedCycle146.property

private def cycle147 : Orbit := (193367877577875, 40308797243402, [
  (4116420,188250570247427,1), (54636120,105378622714052,0), (93146879,41457289030501,1), (95392199,116962841227576,1),
  (112232099,6466911183076,0), (117879300,40308797243402,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle147 : {o : Orbit // OrbitValid o} :=
  ⟨cycle147, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle147_ok : OrbitValid cycle147 := checkedCycle147.property

private def cycle148 : Orbit := (193367877577875, 44671372610552, [
  (45348779,34309265097451,0), (117879300,44671372610552,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle148 : {o : Orbit // OrbitValid o} :=
  ⟨cycle148, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle148_ok : OrbitValid cycle148 := checkedCycle148.property


private def arc149_0 : List Point := [
  (65998919,94073187957157,0), (329075579,181383860885482,1), (458929919,69282434421532,0), (462066239,153960003278182,1),
  (471517200,96932898538139,0), (484614900,214275798606764,0), (554356019,193944509343532,1), (581674079,117636208936732,0),
  (589396500,37435090052639,0), (637949639,59991242257432,1), (690197879,40666821768982,0)
]

set_option maxRecDepth 4096 in
private def checkedArc149_0 : {xs : List Point // Path 223116781820625 (0,111807350659514,0) xs} :=
  ⟨arc149_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc149_0_ok : Path 223116781820625 (0,111807350659514,0) arc149_0 := checkedArc149_0.property

private def arc149_1 : List Point := [
  (1068302639,965638601182,1), (1111195379,157537517008357,1), (1255270079,170759252227357,1), (1257379200,220886666216264,1),
  (1270476900,115112784464264,1), (1396351019,204569118001657,1), (1479944639,70615850915557,1)
]

set_option maxRecDepth 4096 in
private def checkedArc149_1 : {xs : List Point // Path 223116781820625 (690197879,40666821768982,0) xs} :=
  ⟨arc149_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc149_1_ok : Path 223116781820625 (690197879,40666821768982,0) arc149_1 := checkedArc149_1.property

private def arc149_2 : List Point := [
  (1768189500,111807350659514,0)
]

set_option maxRecDepth 4096 in
private def checkedArc149_2 : {xs : List Point // Path 223116781820625 (1479944639,70615850915557,1) xs} :=
  ⟨arc149_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc149_2_ok : Path 223116781820625 (1479944639,70615850915557,1) arc149_2 := checkedArc149_2.property

private def cycle149 : Orbit := (223116781820625, 111807350659514, (arc149_0 ++ (arc149_1 ++ arc149_2)))

set_option maxRecDepth 4096 in
private lemma cycle149_ok : OrbitValid cycle149 :=
  ⟨by decide, by decide, (joinPath arc149_0_ok (joinPath arc149_1_ok arc149_2_ok rfl) rfl), by decide +kernel⟩


private def arc150_0 : List Point := [
  (13097700,130496769859889,0), (117879300,176772843126389,1), (121111319,163120545884782,0), (314344800,151982089590764,1),
  (449819039,16889953238182,1), (509551679,169211988182107,0), (635057939,193258456963057,1), (702417539,176259083110057,0),
  (798959700,31333755717389,1)
]

set_option maxRecDepth 4096 in
private def checkedArc150_0 : {xs : List Point // Path 223116781820625 (0,13153869791264,0) xs} :=
  ⟨arc150_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc150_0_ok : Path 223116781820625 (0,13153869791264,0) arc150_0 := checkedArc150_0.property

private def arc150_1 : List Point := [
  (951879719,27833862304657,0), (955016039,112511431161307,1), (979946219,169495311079657,0), (1088737319,11003133033532,0),
  (1130899439,18542670140557,0), (1204478219,187202992176532,0), (1296672300,28028321912639,0), (1299298439,199161017328682,1),
  (1341335819,170372262905407,0), (1604145179,116088944891482,0)
]

set_option maxRecDepth 4096 in
private def checkedArc150_1 : {xs : List Point // Path 223116781820625 (798959700,31333755717389,1) xs} :=
  ⟨arc150_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc150_1_ok : Path 223116781820625 (798959700,31333755717389,1) arc150_1 := checkedArc150_1.property

private def arc150_2 : List Point := [
  (1762333319,64126176324157,1), (1768189500,13153869791264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc150_2 : {xs : List Point // Path 223116781820625 (1604145179,116088944891482,0) xs} :=
  ⟨arc150_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc150_2_ok : Path 223116781820625 (1604145179,116088944891482,0) arc150_2 := checkedArc150_2.property

private def cycle150 : Orbit := (223116781820625, 13153869791264, (arc150_0 ++ (arc150_1 ++ arc150_2)))

set_option maxRecDepth 4096 in
private lemma cycle150_ok : OrbitValid cycle150 :=
  ⟨by decide, by decide, (joinPath arc150_0_ok (joinPath arc150_1_ok arc150_2_ok rfl) rfl), by decide +kernel⟩


private def arc151_0 : List Point := [
  (35823179,221278636479232,1), (101454239,210854152724932,1), (104781600,16269861737639,1), (134136119,134844915376657,1),
  (165677519,109177210015282,0), (193744019,27721876969657,0), (301247100,214595890022639,0), (337212839,151356344239432,0),
  (513096239,57387583218682,1), (555133619,28598828795407,1), (709419179,51284897949232,0), (712306019,63305883745282,1),
  (772764300,199721437901264,1), (785862000,93947556149264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc151_0 : {xs : List Point // Path 223116781820625 (0,193110570291764,0) xs} :=
  ⟨arc151_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc151_0_ok : Path 223116781820625 (0,193110570291764,0) arc151_0 := checkedArc151_0.property

private def arc151_1 : List Point := [
  (1196047739,157731109434307,0), (1283574600,90642122344514,0), (1288337519,197715615499657,0), (1355697119,180716241646657,1),
  (1383015179,104407941239857,1), (1480040100,65851368808889,1), (1607689739,4264539928057,0)
]

set_option maxRecDepth 4096 in
private def checkedArc151_1 : {xs : List Point // Path 223116781820625 (785862000,93947556149264,1) xs} :=
  ⟨arc151_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc151_1_ok : Path 223116781820625 (785862000,93947556149264,1) arc151_1 := checkedArc151_1.property

private def arc151_2 : List Point := [
  (1649727119,198592567325407,0), (1765468019,151675644647782,0), (1768189500,193110570291764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc151_2 : {xs : List Point // Path 223116781820625 (1607689739,4264539928057,0) xs} :=
  ⟨arc151_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc151_2_ok : Path 223116781820625 (1607689739,4264539928057,0) arc151_2 := checkedArc151_2.property

private def cycle151 : Orbit := (223116781820625, 193110570291764, (arc151_0 ++ (arc151_1 ++ arc151_2)))

set_option maxRecDepth 4096 in
private lemma cycle151_ok : OrbitValid cycle151 :=
  ⟨by decide, by decide, (joinPath arc151_0_ok (joinPath arc151_1_ok arc151_2_ok rfl) rfl), by decide +kernel⟩


private def arc152_0 : List Point := [
  (275051700,151609738351889,1), (288149400,45835856599889,0), (361049519,151180776119782,0), (392931000,92111929866389,0),
  (488017019,27058363859782,0), (518221919,185887831069657,0), (564126239,167692204982557,0), (571610639,116221878594307,0),
  (589396500,67321176330764,0), (623858879,96897458105857,1), (673255919,203426867584657,0), (749365139,120943926886807,1)
]

set_option maxRecDepth 4096 in
private def checkedArc152_0 : {xs : List Point // Path 223116781820625 (0,141693436937639,0) xs} :=
  ⟨arc152_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc152_0_ok : Path 223116781820625 (0,141693436937639,0) arc152_0 := checkedArc152_0.property

private def arc152_1 : List Point := [
  (876457379,33149806157107,0), (936332579,67620758692357,0), (1001963639,57196274938057,0), (1034645519,204303819410407,0),
  (1060913700,52446724209389,0), (1069323239,40196901085057,0), (1074011400,169789624278014,0), (1203044519,161805384777907,0),
  (1318785419,114888462100282,0), (1330012019,37682972517907,0), (1346851919,33433129054657,0), (1571724000,166484190473264,0)
]

set_option maxRecDepth 4096 in
private def checkedArc152_1 : {xs : List Point // Path 223116781820625 (749365139,120943926886807,1) xs} :=
  ⟨arc152_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc152_1_ok : Path 223116781820625 (749365139,120943926886807,1) arc152_1 := checkedArc152_1.property

private def arc152_2 : List Point := [
  (1708241519,34310080880407,0), (1739782919,8642375519032,0), (1767849419,150303824294032,0), (1768189500,141693436937639,0)
]

set_option maxRecDepth 4096 in
private def checkedArc152_2 : {xs : List Point // Path 223116781820625 (1571724000,166484190473264,0) xs} :=
  ⟨arc152_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc152_2_ok : Path 223116781820625 (1571724000,166484190473264,0) arc152_2 := checkedArc152_2.property

private def cycle152 : Orbit := (223116781820625, 141693436937639, (arc152_0 ++ (arc152_1 ++ arc152_2)))

set_option maxRecDepth 4096 in
private lemma cycle152_ok : OrbitValid cycle152 :=
  ⟨by decide, by decide, (joinPath arc152_0_ok (joinPath arc152_1_ok arc152_2_ok rfl) rfl), by decide +kernel⟩


private def arc153_0 : List Point := [
  (110395019,188695196765407,0), (137713079,112386896358607,0), (196465500,49977447572639,1), (295633919,141946918669657,0),
  (362993519,124947544816657,1), (439102739,42464604118807,0), (471517200,59893748986889,0), (484614900,177236649055514,1),
  (520165919,159654599766532,1), (589396500,395940501389,0), (657023519,142823870495407,1), (691701239,201833733990682,0),
  (785862000,198721968786389,1), (814195919,177530925445282,1)
]

set_option maxRecDepth 4096 in
private def checkedArc153_0 : {xs : List Point // Path 223116781820625 (0,74768201108264,0) xs} :=
  ⟨arc153_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc153_0_ok : Path 223116781820625 (0,74768201108264,0) arc153_0 := checkedArc153_0.property

private def arc153_1 : List Point := [
  (909622019,79076218546657,1), (969229919,195069961960282,0), (1204988519,135572153474782,1), (1221828419,131322310011532,1),
  (1257379200,183847516665014,0), (1270476900,78073634913014,0), (1319392919,50035621547782,0), (1365297239,31839995460682,0),
  (1425029879,184162030404607,0), (1487791919,7537186915282,1), (1541180639,160988016260557,1), (1550536139,208208499185557,0),
  (1642825919,25076223430282,1)
]

set_option maxRecDepth 4096 in
private def checkedArc153_1 : {xs : List Point // Path 223116781820625 (814195919,177530925445282,1) xs} :=
  ⟨arc153_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc153_1_ok : Path 223116781820625 (814195919,177530925445282,1) arc153_1 := checkedArc153_1.property

private def arc153_2 : List Point := [
  (1710185519,8076849577282,0), (1737503579,154885330991107,0), (1740390419,166906316787157,0), (1768189500,74768201108264,0)
]

set_option maxRecDepth 4096 in
private def checkedArc153_2 : {xs : List Point // Path 223116781820625 (1642825919,25076223430282,1) xs} :=
  ⟨arc153_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc153_2_ok : Path 223116781820625 (1642825919,25076223430282,1) arc153_2 := checkedArc153_2.property

private def cycle153 : Orbit := (223116781820625, 74768201108264, (arc153_0 ++ (arc153_1 ++ arc153_2)))

set_option maxRecDepth 4096 in
private lemma cycle153_ok : OrbitValid cycle153 :=
  ⟨by decide, by decide, (joinPath arc153_0_ok (joinPath arc153_1_ok arc153_2_ok rfl) rfl), by decide +kernel⟩


private def arc154_0 : List Point := [
  (13097700,34371357929264,1), (13535219,205919207867782,0), (24761819,128713718285407,1), (59439539,187723581780682,1),
  (117879300,80647431195764,1), (235322939,93754820759932,1), (244678439,140975303684932,1), (312038039,123975929831932,1),
  (314344800,55856677660139,0), (431645879,87652135490482,1), (434532719,99673121286532,1), (480437039,81477495199432,0),
  (540169679,10682748322732,0), (589566719,117212157801532,1), (600044879,45153700857982,1), (656320439,210625515999307,1),
  (687131219,35925469337782,0), (785862000,40982225538764,0), (798959700,158325125607389,1)
]

set_option maxRecDepth 4096 in
private def checkedArc154_0 : {xs : List Point // Path 223116781820625 (0,140145239681264,0) xs} :=
  ⟨arc154_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc154_0_ok : Path 223116781820625 (0,140145239681264,0) arc154_0 := checkedArc154_0.property

private def arc154_1 : List Point := [
  (918274439,194098346975557,1), (1235096219,28673752317157,0), (1246322819,174585044555407,0), (1296672300,155019691802639,1),
  (1339271939,87852260394307,1), (1493137800,130228938267014,0), (1529126219,46550077995907,1), (1575030539,28354451908807,0),
  (1634763179,180676486852732,1)
]

set_option maxRecDepth 4096 in
private def checkedArc154_1 : {xs : List Point // Path 223116781820625 (798959700,158325125607389,1) xs} :=
  ⟨arc154_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc154_1_ok : Path 223116781820625 (798959700,158325125607389,1) arc154_1 := checkedArc154_1.property

private def arc154_2 : List Point := [
  (1656093719,145544447556532,0), (1760269439,204722955633682,0), (1768189500,140145239681264,0)
]

set_option maxRecDepth 4096 in
private def checkedArc154_2 : {xs : List Point // Path 223116781820625 (1634763179,180676486852732,1) xs} :=
  ⟨arc154_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc154_2_ok : Path 223116781820625 (1634763179,180676486852732,1) arc154_2 := checkedArc154_2.property

private def cycle154 : Orbit := (223116781820625, 140145239681264, (arc154_0 ++ (arc154_1 ++ arc154_2)))

set_option maxRecDepth 4096 in
private lemma cycle154_ok : OrbitValid cycle154 :=
  ⟨by decide, by decide, (joinPath arc154_0_ok (joinPath arc154_1_ok arc154_2_ok rfl) rfl), by decide +kernel⟩


private def arc155_0 : List Point := [
  (254809919,135591750908407,0), (266036519,58386261326032,1), (275051700,133090163576264,1), (288149400,27316281824264,0),
  (293354579,205194742739857,0), (358985639,194770258985557,0), (392931000,73592355090764,0), (518635019,217755391197907,1),
  (548839919,153468076587157,1), (560066519,76262587004782,0), (589396500,48801601555139,0), (602228639,83802124111807,1)
]

set_option maxRecDepth 4096 in
private def checkedArc155_0 : {xs : List Point // Path 223116781820625 (0,123173862162014,0) xs} :=
  ⟨arc155_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc155_0_ok : Path 223116781820625 (0,123173862162014,0) arc155_0 := checkedArc155_0.property

private def arc155_1 : List Point := [
  (928405919,188714794199032,0), (1032581639,24776520455557,0), (1060913700,33927149433764,0), (1065263519,171884064927907,1),
  (1074011400,151270049502389,1), (1075474379,181348398862732,0), (1096804919,146216359566532,1), (1349403419,82468707617782,1),
  (1387948079,152071699449232,1)
]

set_option maxRecDepth 4096 in
private def checkedArc155_1 : {xs : List Point // Path 223116781820625 (602228639,83802124111807,1) xs} :=
  ⟨arc155_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc155_1_ok : Path 223116781820625 (602228639,83802124111807,1) arc155_1 := checkedArc155_1.property

private def arc155_2 : List Point := [
  (1545868919,181631721760282,0), (1571724000,147964615697639,0), (1706177639,77899563746182,1), (1768189500,123173862162014,0)
]

set_option maxRecDepth 4096 in
private def checkedArc155_2 : {xs : List Point // Path 223116781820625 (1387948079,152071699449232,1) xs} :=
  ⟨arc155_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc155_2_ok : Path 223116781820625 (1387948079,152071699449232,1) arc155_2 := checkedArc155_2.property

private def cycle155 : Orbit := (223116781820625, 123173862162014, (arc155_0 ++ (arc155_1 ++ arc155_2)))

set_option maxRecDepth 4096 in
private lemma cycle155_ok : OrbitValid cycle155 :=
  ⟨by decide, by decide, (joinPath arc155_0_ok (joinPath arc155_1_ok arc155_2_ok rfl) rfl), by decide +kernel⟩


private def arc156_0 : List Point := [
  (37009019,107338517467282,1), (71686739,166348380962557,1), (163976519,206332887027907,1), (196465500,81431328540764,1),
  (289607519,43590865518532,1), (446779919,78297920468407,1), (492684239,60102294381307,0), (601813919,95836956983407,1),
  (667982700,66556876419389,0), (681080400,183899776488014,0)
]

set_option maxRecDepth 4096 in
private def checkedArc156_0 : {xs : List Point // Path 223116781820625 (0,106222082076389,0) xs} :=
  ⟨arc156_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc156_0_ok : Path 223116781820625 (0,106222082076389,0) arc156_0 := checkedArc156_0.property

private def arc156_1 : List Point := [
  (963203519,96713908809157,0), (1173764639,61755011283682,1), (1178793000,180594342683264,1), (1247343419,7298551499032,0),
  (1275409919,148960000274032,1), (1375258500,155803589147639,0), (1384201019,213584604048532,0), (1443808919,106461565641532,0)
]

set_option maxRecDepth 4096 in
private def checkedArc156_1 : {xs : List Point // Path 223116781820625 (681080400,183899776488014,0) xs} :=
  ⟨arc156_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc156_1_ok : Path 223116781820625 (681080400,183899776488014,0) arc156_1 := checkedArc156_1.property

private def arc156_2 : List Point := [
  (1538486579,13153891381732,1), (1541373419,25174877177782,0), (1636799519,149836952099782,0), (1663407900,59946008809889,0),
  (1768189500,106222082076389,1)
]

set_option maxRecDepth 4096 in
private def checkedArc156_2 : {xs : List Point // Path 223116781820625 (1443808919,106461565641532,0) xs} :=
  ⟨arc156_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc156_2_ok : Path 223116781820625 (1443808919,106461565641532,0) arc156_2 := checkedArc156_2.property

private def cycle156 : Orbit := (223116781820625, 106222082076389, (arc156_0 ++ (arc156_1 ++ arc156_2)))

set_option maxRecDepth 4096 in
private lemma cycle156_ok : OrbitValid cycle156 :=
  ⟨by decide, by decide, (joinPath arc156_0_ok (joinPath arc156_1_ok arc156_2_ok rfl) rfl), by decide +kernel⟩


private def arc157_0 : List Point := [
  (10450739,192384971350057,1), (196465500,79667559514514,0), (382657079,92313525059857,0), (512511419,203328880416532,0),
  (607937519,104874173517907,0), (638142419,40586858907157,0), (667982700,64793107393139,1), (681080400,182136007461764,0),
  (743779379,174713267763982,0), (765109919,139581228467782,0), (793176419,58125895422157,0)
]

set_option maxRecDepth 4096 in
private def checkedArc157_0 : {xs : List Point // Path 223116781820625 (0,104458313050139,0) xs} :=
  ⟨arc157_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc157_0_ok : Path 223116781820625 (0,104458313050139,0) arc157_0 := checkedArc157_0.property

private def arc157_1 : List Point := [
  (859930139,151539253619932,0), (901967519,122750499196657,1), (1017708419,75833576519032,1), (1056253079,145436568350482,0),
  (1059139919,157457554146532,0), (1154566019,59002847247907,0), (1164776879,68467181182732,1), (1178793000,178830573657014,1),
  (1375258500,154039820121389,0), (1449932519,115498782176032,1), (1542881639,28765998014932,0)
]

set_option maxRecDepth 4096 in
private def checkedArc157_1 : {xs : List Point // Path 223116781820625 (793176419,58125895422157,0) xs} :=
  ⟨arc157_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc157_1_ok : Path 223116781820625 (793176419,58125895422157,0) arc157_1 := checkedArc157_1.property

private def arc157_2 : List Point := [
  (1650310200,163956121535639,0), (1663407900,58182239783639,0), (1768189500,104458313050139,0)
]

set_option maxRecDepth 4096 in
private def checkedArc157_2 : {xs : List Point // Path 223116781820625 (1542881639,28765998014932,0) xs} :=
  ⟨arc157_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc157_2_ok : Path 223116781820625 (1542881639,28765998014932,0) arc157_2 := checkedArc157_2.property

private def cycle157 : Orbit := (223116781820625, 104458313050139, (arc157_0 ++ (arc157_1 ++ arc157_2)))

set_option maxRecDepth 4096 in
private lemma cycle157_ok : OrbitValid cycle157 :=
  ⟨by decide, by decide, (joinPath arc157_0_ok (joinPath arc157_1_ok arc157_2_ok rfl) rfl), by decide +kernel⟩


private def arc158_0 : List Point := [
  (48723239,8002050483682,1), (125438339,38223159555682,1), (301321739,167371180355557,0), (374900519,112914720570907,0),
  (402967019,31459387525282,0), (497712600,65949355977014,1), (500531519,173289480882157,1), (668930519,130791046249657,0),
  (694178100,41158602441389,1), (722319239,61125093774307,0), (823964519,148330082764657,1)
]

set_option maxRecDepth 4096 in
private def checkedArc158_0 : {xs : List Point // Path 223116781820625 (0,69254789781764,0) xs} :=
  ⟨arc158_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc158_0_ok : Path 223116781820625 (0,69254789781764,0) arc158_0 := checkedArc158_0.property

private def arc158_1 : List Point := [
  (969229800,51074903855639,1), (982327500,168417803924264,0), (1027165979,201169803157732,1), (1087109100,214693877190764,1),
  (1220031839,208216898085682,1), (1244962019,42083996183407,0), (1283574600,189903123655139,0), (1437952619,85459382641657,1),
  (1595125019,120166437591532,0), (1641029339,101970811504432,1)
]

set_option maxRecDepth 4096 in
private def checkedArc158_1 : {xs : List Point // Path 223116781820625 (823964519,148330082764657,1) xs} :=
  ⟨arc158_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc158_1_ok : Path 223116781820625 (823964519,148330082764657,1) arc158_1 := checkedArc158_1.property

private def arc158_2 : List Point := [
  (1722092519,219160807152157,0), (1768189500,69254789781764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc158_2 : {xs : List Point // Path 223116781820625 (1641029339,101970811504432,1) xs} :=
  ⟨arc158_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc158_2_ok : Path 223116781820625 (1641029339,101970811504432,1) arc158_2 := checkedArc158_2.property

private def cycle158 : Orbit := (223116781820625, 69254789781764, (arc158_0 ++ (arc158_1 ++ arc158_2)))

set_option maxRecDepth 4096 in
private lemma cycle158_ok : OrbitValid cycle158 :=
  ⟨by decide, by decide, (joinPath arc158_0_ok (joinPath arc158_1_ok arc158_2_ok rfl) rfl), by decide +kernel⟩


private def arc159_0 : List Point := [
  (196465500,66439291817639,0), (221640419,200893199380282,0), (249706919,119437866334657,0), (358498019,184062470109157,0),
  (681080400,168907739764889,0), (831013139,132576403559932,0)
]

set_option maxRecDepth 4096 in
private def checkedArc159_0 : {xs : List Point // Path 223116781820625 (0,91230045353264,0) xs} :=
  ⟨arc159_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc159_0_ok : Path 223116781820625 (0,91230045353264,0) arc159_0 := checkedArc159_0.property

private def arc159_1 : List Point := [
  (999412139,90077968927432,0), (1020867419,91274221161532,0), (1032094019,14068731579157,1), (1178793000,165602305960139,1),
  (1375258500,140811552424514,1), (1663407900,44953972086764,1), (1663652639,95980529293057,0)
]

set_option maxRecDepth 4096 in
private def checkedArc159_1 : {xs : List Point // Path 223116781820625 (831013139,132576403559932,0) xs} :=
  ⟨arc159_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc159_1_ok : Path 223116781820625 (831013139,132576403559932,0) arc159_1 := checkedArc159_1.property

private def arc159_2 : List Point := [
  (1765297919,183185518283407,1), (1768189500,91230045353264,1)
]

set_option maxRecDepth 4096 in
private def checkedArc159_2 : {xs : List Point // Path 223116781820625 (1663652639,95980529293057,0) xs} :=
  ⟨arc159_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc159_2_ok : Path 223116781820625 (1663652639,95980529293057,0) arc159_2 := checkedArc159_2.property

private def cycle159 : Orbit := (223116781820625, 91230045353264, (arc159_0 ++ (arc159_1 ++ arc159_2)))

set_option maxRecDepth 4096 in
private lemma cycle159_ok : OrbitValid cycle159 :=
  ⟨by decide, by decide, (joinPath arc159_0_ok (joinPath arc159_1_ok arc159_2_ok rfl) rfl), by decide +kernel⟩


private def arc160_0 : List Point := [
  (1273140,127846214613833,0), (1383599,14151855614254,1), (1772820,61323712217483,1), (2467919,201878780049304,1),
  (2824200,286729563162758,1), (3051000,257908581848633,1), (4536000,142930453583633,1), (4762919,294765579054304,1),
  (5185440,299765167694708,0), (6577200,289894407970883,0), (7320179,247498273618954,0), (7427700,59209283926508,0),
  (7925940,295977367428458,1), (8077140,216043998037583,0), (9628200,290854356335258,0), (10916219,6634525969429,1),
  (10999919,182223428083054,1), (11340000,105018751630508,0), (11823419,33065553592429,1), (11893979,100511403714079,1),
  (12234179,138447369156454,0), (12673919,22814229384304,0), (12744479,118284409589704,0), (13030200,26685617125883,1),
  (14458500,314756396622383,1), (14729940,61895354889083,0), (15309000,168144262829258,1), (15823199,56517255816379,1),
  (16432200,182881829172758,1), (17282700,162379180756508,1), (17720219,148818572974429,1), (18131940,148030741726583,1),
  (18283140,278279847963833,0), (18570719,236652404059429,1), (19834200,311053711135883,1), (20094599,321084994626754,1),
  (20355419,13410201626179,0), (22396500,34654632805508,1), (22543920,113305541992358,0), (22623419,303682411353679,1),
  (23035320,249365753904983,0), (23394420,204900213911108,1), (24935940,124131204815333,1), (25786440,145665051524708,0),
  (25798500,120790019643008,1), (26225219,284512136605054,0), (27488700,98505545305883,0), (27669719,107406958980679,1)
]

set_option maxRecDepth 4096 in
private def checkedArc160_0 : {xs : List Point // Path 322279795963125 (0,186887808274883,0) xs} :=
  ⟨arc160_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_0_ok : Path 322279795963125 (0,186887808274883,0) arc160_0 := checkedArc160_0.property

private def arc160_1 : List Point := [
  (27926219,67839177602554,0), (28009919,201391584590554,1), (28690200,247251325614008,1), (28917000,8247868671758,0),
  (29710919,166876771132429,1), (29754479,165476896180954,0), (30890700,240689592310883,0), (30945179,123100712205829,0),
  (31128419,145120509104929,0), (31795679,196922378248954,1), (32741640,27819980180708,1), (33251940,253725196842833,0),
  (33600420,267136063837358,1), (33683699,65434088115754,0), (34102440,275259043552208,1), (35580719,115698910148179,0),
  (36237179,81111396087079,1), (36431219,133471916023804,0), (36571500,5882178469883,0), (36994140,247586534062583,0),
  (37365419,32578358133679,1), (37504440,67138964510333,1), (37694700,244814385483383,0), (37955099,133831516339879,0),
  (38545200,280360397234633,0), (39039419,97363800104929,1), (39889919,171185466148054,1), (39960479,238631316269704,0),
  (40045320,77519591291858,0), (40257000,234646442948633,0), (40300679,276567281712079,0), (42188699,229151981830129,1),
  (42298200,17294106247133,0), (43039199,218900657622004,1), (43041179,321380598385204,1), (43375500,122104291977383,1),
  (43659000,222696674493008,1), (44085719,27197833108804,1), (44297820,213213154922483,1), (45349200,116339209904633,0),
  (45530219,74287296154429,0), (45786719,286938485530054,1), (46550700,96939009710258,0), (46637219,52492520651929,0),
  (46720919,186044927639929,0), (47231219,179894133115054,0), (47571419,175793603431804,0), (47614979,174393728480329,0)
]

set_option maxRecDepth 4096 in
private def checkedArc160_1 : {xs : List Point // Path 322279795963125 (27669719,107406958980679,1) xs} :=
  ⟨arc160_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_1_ok : Path 322279795963125 (27669719,107406958980679,1) arc160_1 := checkedArc160_1.property

private def arc160_2 : List Point := [
  (47699820,215275551508733,1), (48394919,250830369611179,0), (48988919,55952186111179,1), (49656179,107754055255204,1),
  (50463000,310894457916758,0), (50602140,45653644779458,1), (50689919,119522527946179,1), (50693699,308796885293254,0),
  (51101820,203325783053108,0), (53003700,296131665247133,0), (54035219,308066015078179,1), (54097679,47991733260829,1),
  (54291719,100352253197554,0), (55142219,118125259073179,0), (56632500,143263595142383,0), (57254940,213784797594083,0),
  (57493919,275718739993054,1), (58117500,28285466877383,1), (58161179,5240813173954,0), (58256640,225446100121958,0),
  (58264920,162985036231733,1), (58600919,155838809197429,1), (58756320,46826277390608,0), (58766940,185120180988458,0),
  (60158700,147225091180883,1), (60656940,215847194180333,0), (61236000,238023111869258,1), (62602679,281770452184579,0),
  (63560700,289409138185883,0), (63730919,163176589021804,0), (64497719,271591828579429,1), (64909440,71297456973458,0),
  (64921500,186544075510508,0), (65060640,201546563210708,0), (65431919,170698270689304,0), (65475479,169298395737829,1),
  (65998919,47096012534929,1), (66255419,301783697036179,0), (67105919,235483712660554,1), (67516679,158707382680204,0),
  (67689000,72899476317383,1), (67699919,40605529160554,1), (68026979,54471432862204,0), (68040000,74001924539258,0),
  (68962320,53013467149358,1), (69321420,36572257239233,0), (71442000,76064321125508,1), (71713440,47397920062208,1)
]

set_option maxRecDepth 4096 in
private def checkedArc160_2 : {xs : List Point // Path 322279795963125 (47614979,174393728480329,0) xs} :=
  ⟨arc160_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_2_ok : Path 322279795963125 (47614979,174393728480329,0) arc160_2 := checkedArc160_2.property

private def arc160_3 : List Point := [
  (73909919,223533944204929,0), (74266200,21772260552758,1), (74617200,50899038858383,0), (75127500,122670440059883,1),
  (75694500,253794379881758,0), (76461419,66670486203679,1), (76872179,312173952186454,1), (77909699,190936986261379,0),
  (78762179,227116942648954,1), (79096500,171783786216758,0), (80029440,176991912089708,0), (81251219,148169620920679,0),
  (81507719,318784315170679,1), (82498500,229894842970508,1), (82782000,176353410025508,0), (82921140,93270742432583,1),
  (83292419,81529947695554,1), (83335979,80130072744079,1), (83676179,33993047935204,1), (85377179,83551224728329,0),
  (85560419,91558856585554,0), (85887479,119436925329079,1), (85900500,63811259054258,1), (86323140,179406129270083,1),
  (86751000,43308610638008,0), (86833440,139080210136583,1), (87265199,22123759804504,0), (88724700,247726004193383,0),
  (88966199,29645441472004,0), (88968179,132125382235204,1), (89586000,26344387737383,1), (89756219,311887514635054,1),
  (90012719,174234577963804,0), (90096419,69580179239929,0), (90575640,132941547356333,1), (90686099,58736017111129,1),
  (90863219,149971088713804,0), (91085940,302798103850958,1), (91457219,277372701176929,1), (92353500,206955254423633,1),
  (92691479,233596642250329,1), (92975940,25257486121583,0), (93127140,155506592358833,1), (93541979,307418308293454,0),
  (93838500,91977126158633,1), (94915919,245025426091804,0), (95755500,26859505465508,1), (96377940,265526688419708,1)
]

set_option maxRecDepth 4096 in
private def checkedArc160_3 : {xs : List Point // Path 322279795963125 (71713440,47397920062208,1) xs} :=
  ⟨arc160_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_3_ok : Path 322279795963125 (71713440,47397920062208,1) arc160_3 := checkedArc160_3.property

private def arc160_4 : List Point := [
  (96606000,104442012342383,0), (96957000,301714771150508,1), (97471199,109290344935129,1), (97473179,211770285698329,1),
  (98517719,15672675715054,1), (99111719,143074288178179,0), (99157500,112994892303008,1), (99281700,283039972257758,0),
  (100008000,260638224389258,1), (100041599,212202586617379,0), (100132200,136427838464633,0), (100218719,303437658220054,1),
  (100359000,121619022192383,1), (101281320,72606234718733,0), (102570419,166775673260554,1), (102897479,138605081836579,0),
  (104044500,238285966336133,1), (104271419,76212199634929,0), (104693940,72840884484083,0), (105125699,269247397815754,1),
  (106812000,110629202101133,0), (107163000,125743815364883,0), (107956919,176582166832429,1), (108436140,66702221703833,1),
  (108444420,144362808232358,0), (108807419,54233522289304,0), (108946440,152485787947208,1), (109657919,226140343625554,1),
  (110214000,224788919022383,0), (110836440,127164140971583,1), (110848500,130313439173633,0), (110987640,47230771580708,1),
  (111075419,120311091346804,1), (111331919,192840630303679,0), (111402479,218249985299704,0), (111415500,205388718828008,1),
  (112348440,266645504868458,0), (113389200,157587141629633,0), (113616000,226851315608633,0), (114466500,318445987527383,1),
  (115088940,234833374518458,1), (115527719,315084133060054,0), (115750440,268707901454708,0), (116378219,248784148684429,0),
  (116972219,53905965184429,0), (117868500,82301578401758,0), (117902099,277168079084254,1), (118079219,312354490519429,1)
]

set_option maxRecDepth 4096 in
private def checkedArc160_4 : {xs : List Point // Path 322279795963125 (96377940,265526688419708,1) xs} :=
  ⟨arc160_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_4_ok : Path 322279795963125 (96377940,265526688419708,1) arc160_4 := checkedArc160_4.property

private def arc160_5 : List Point := [
  (118673219,117476307019429,0), (119141820,90439899317483,0), (120687419,24027403846804,1), (121281419,151429016309929,1),
  (122543820,92502295903733,1), (123838679,34100885665204,0), (124672500,58402041490508,1), (125307000,188121202311758,1),
  (126407099,132618341877379,0), (126584219,153792588270679,0), (126806940,100258627336583,0), (127178219,281194200733804,0),
  (127518419,38886865338679,0), (128341919,254045281936804,0), (128709000,274256589149258,1), (128848140,247222581723833,0),
  (128935919,59167098436804,0), (129276000,153161558217383,1), (129603179,110968967580829,0), (130453679,156766303540204,0),
  (131600700,78438099157133,0), (132098940,91011541989083,0), (132949440,42484563489083,0), (132961500,227792007235508,0),
  (133100640,102672844516958,1), (133192199,85087514408254,1), (133959420,75757792377983,1), (136023419,314702079388054,0),
  (136502640,20662250851958,0), (136846919,319678020358054,0), (137257679,158828700126454,0), (138053700,305655084777758,1),
  (138547919,131029391439304,0), (138958679,264435537087079,0), (139468979,34090101892204,0), (139482000,159348747976133,0),
  (139765500,63770819905508,1), (140404320,208421115795608,0), (141699179,169127203341454,1), (142306200,287214832947758,1),
  (142547699,238554083914504,0), (143400179,78563729715829,0), (143677919,12257685886804,0), (143806320,252520007507483,1),
  (144188219,258325862115679,0), (144528419,100091516971804,0), (144656820,49859213546858,1), (144667440,314262602521583,0)
]

set_option maxRecDepth 4096 in
private def checkedArc160_5 : {xs : List Point // Path 322279795963125 (118079219,312354490519429,1) xs} :=
  ⟨arc160_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_5_ok : Path 322279795963125 (118079219,312354490519429,1) arc160_5 := checkedArc160_5.property

private def arc160_6 : List Point := [
  (144857700,155646062489633,0), (145118099,117271684926754,0), (145889219,265847543783179,0), (145968599,93008195676754,0),
  (146202419,150864793901179,0), (146708640,40861605652583,1), (147567420,224129029141733,1), (149110200,221278800910883,0),
  (149959440,80820876504083,0), (150204179,122662621427704,1), (151054679,313976884579,1), (152693219,29703134657554,1),
  (153883919,253558086478054,1), (155118179,223794192593329,0), (155301419,91680174031804,0), (155628479,175606902942829,0),
  (157115700,135942568679633,0), (158193000,128655434074883,0), (158275440,210414868531583,0), (159316200,45307845125258,1),
  (160166700,80853856876508,0), (160393500,150118030855508,1), (161260679,3407571763954,0), (162025920,29717821526108,1),
  (164569140,296902075963208,0), (165427920,73816713237983,0), (165507419,262919749413679,1), (165919320,13706614564358,0),
  (166970700,239112465509633,1), (167197500,84181998818633,1), (167321700,198178418605883,0), (168062699,281318483717629,1),
  (168064679,61518628517704,1), (168682500,291483666516758,1), (169765679,307247115897079,1), (170372700,241174862095883,0),
  (170599500,226366045823633,0), (171450000,303948552700508,1), (171483599,191821255647379,1), (171574200,11592186273383,0),
  (171660719,269044162208179,1), (172072440,178299444565958,1), (172084500,111387917558633,1), (172254719,74165978708179,0),
  (174339479,160260245992204,0), (175189979,9887271365329,1), (175486500,197523304396133,1), (175713419,181940354041804,0)
]

set_option maxRecDepth 4096 in
private def checkedArc160_6 : {xs : List Point // Path 322279795963125 (144667440,314262602521583,0) xs} :=
  ⟨arc160_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_6_ok : Path 322279795963125 (144667440,314262602521583,0) arc160_6 := checkedArc160_6.property

private def arc160_7 : List Point := [
  (176484420,45489089538608,0), (176986440,179721554630333,1), (177176700,175238830059008,0), (177418199,112505257260754,0),
  (177420179,214985198023954,1), (178464719,313143053920054,1), (179527320,92017026118733,0), (179886420,285758291836733,0),
  (179988599,89308013566129,1), (180249419,286071162073054,0), (180839099,23008029190504,0), (181099919,303844167948679,0),
  (181923419,182710623541804,0), (182429640,104553264933833,1), (182517419,310112236004929,0), (183184679,39634309185829,0),
  (183367919,229800086587429,0), (183694979,313726815498454,0), (183790440,29712532342208,1), (185182200,89902597827758,1),
  (185923199,178137995682004,0), (186773699,265971826767004,1), (187820219,144329827463179,0), (190115219,321289616719429,0),
  (190428419,38160886334929,1), (190455419,135030941491804,0), (190498979,133631066540329,1), (191022419,165562498798054,1),
  (191045099,250296264739879,0), (191349479,221464897625329,0), (191689679,217364367942079,0), (192712500,281808118759883,1),
  (192836700,129573402751508,1), (194344920,147395744388608,1), (195887700,144545516157758,1), (196465500,186887808274883,0)
]

set_option maxRecDepth 4096 in
private def checkedArc160_7 : {xs : List Point // Path 322279795963125 (175713419,181940354041804,0) xs} :=
  ⟨arc160_7, checkPathQM_sound (by decide +kernel)⟩

private lemma arc160_7_ok : Path 322279795963125 (175713419,181940354041804,0) arc160_7 := checkedArc160_7.property

private def cycle160 : Orbit := (322279795963125, 186887808274883, (arc160_0 ++ (arc160_1 ++ (arc160_2 ++ (arc160_3 ++ (arc160_4 ++ (arc160_5 ++ (arc160_6 ++ arc160_7))))))))

set_option maxRecDepth 4096 in
private lemma cycle160_ok : OrbitValid cycle160 :=
  ⟨by decide, by decide, (joinPath arc160_0_ok (joinPath arc160_1_ok (joinPath arc160_2_ok (joinPath arc160_3_ok (joinPath arc160_4_ok (joinPath arc160_5_ok (joinPath arc160_6_ok arc160_7_ok rfl) rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc161_0 : List Point := [
  (403380,442468996667953,1), (4048499,423118553319089,0), (4996080,253468547155078,0), (5273219,564383014081514,0),
  (5783519,213387378591014,1), (8019119,28066313912264,0), (8845319,478271890733264,1), (12757500,297022896843928,0),
  (20888399,64006780674464,1), (26025300,230237642683303,1), (26185799,194014022288714,1), (27556200,469900257750178,1),
  (28372680,279924415969453,0), (29087100,53793548857303,0), (32309399,370676487517964,1), (32552280,405782600921953,1),
  (32965380,15258275230453,0), (34044419,413164283543639,1), (34083180,166229171556703,0), (34360319,356820995292389,0),
  (34797600,116651583972178,1), (35371199,484229617207964,0), (36328500,457201787340553,0), (40168019,9723116039264,0),
  (43229819,123276245729264,1), (47968200,563108451704053,0), (49669319,16598349028889,0), (52560900,121889031437428,0),
  (55112400,42110678783428,1), (56099099,461879477395964,0), (58334699,427889795169464,1), (64701180,217764822723703,1),
  (65114280,533453615142703,0), (67762980,470092979179078,0), (68346299,562985437100714,1), (69255119,331820935833014,1),
  (70824780,41429914599328,1), (71408099,146878728207839,0), (72355680,281092529666203,0), (75694619,250364936208014,0),
  (77055300,425425281954928,1), (78586200,538978411644928,0), (81648000,286868626592803,0), (83178900,198646579679803,1),
  (87261300,434196533318803,0), (88792200,345974486405803,1), (92218619,552921981623639,0), (93384900,257861625194428,0)
]

set_option maxRecDepth 4096 in
private def checkedArc161_0 : {xs : List Point // Path 580103632733625 (0,216698615681803,0) xs} :=
  ⟨arc161_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc161_0_ok : Path 580103632733625 (0,216698615681803,0) arc161_0 := checkedArc161_0.property

private def arc161_1 : List Point := [
  (94502700,534942006897553,1), (96850080,559406883108328,0), (97263180,143660660341453,1), (98658119,496687879074014,0),
  (99095400,270275866158553,1), (99168419,423133111412639,1), (99668999,94436662406714,1), (100626300,232497613396303,1),
  (102230219,208801579122764,0), (102973680,80409210079453,1), (105292019,120579532209764,1), (105792599,170211539334464,1),
  (106035480,4852704554953,0), (108854399,510761742702839,1), (109204200,313073194982803,1), (110735100,149185456843678,0),
  (113967119,80799541584389,1), (119070119,429793439211764,1), (119410200,195734960969803,1), (122472000,69734661294553,0),
  (124002900,410284864662928,0), (125193719,228127448310389,0), (125694299,151649970058214,0), (128595600,221284415150053,0),
  (129412080,31308573369328,1), (132060780,245388805234828,1), (134879699,416643667902089,0), (136653480,384273017701828,0),
  (136930619,478453866902639,0), (137440919,480564790467389,0), (139676519,219578034562514,0), (152545799,507737472078464,0),
  (154781399,423303995701214,1), (155607599,91630763185589,0), (156516419,440569894651514,0), (159213600,20601095563303,0),
  (159578219,276682156512389,0), (160331400,45462506512678,1), (160404419,146784100599764,0), (161147880,107705635485703,1),
  (161731199,293515125490214,0), (161862300,562565989408678,1), (162955919,535667174554139,1), (163091880,335172380991703,0),
  (163466219,310781024440514,0), (164792999,205293078577214,1), (165740580,549252612857203,0), (166455000,297899848669678,0)
]

set_option maxRecDepth 4096 in
private def checkedArc161_1 : {xs : List Point // Path 580103632733625 (93384900,257861625194428,0) xs} :=
  ⟨arc161_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc161_1_ok : Path 580103632733625 (93384900,257861625194428,0) arc161_1 := checkedArc161_1.property

private def arc161_2 : List Point := [
  (169079519,384444977803514,0), (170090399,511853599719089,0), (173152199,474075346956839,0), (175032900,403697327331553,0),
  (175203119,6225707374514,0), (176563800,340697177493928,1), (186429719,153553614100514,1), (186930299,152741827074464,0),
  (187586280,386489660755453,0), (189117180,146936231390203,1), (190949400,525770407961053,0), (191362500,437908847174053,0),
  (193053899,455513777680589,1), (193709880,538039414610953,1), (194011200,349326314135053,1), (194827680,411569443108078,1),
  (196115699,140294657089214,0), (196941899,565278336834839,0), (197073000,122438426158303,0), (197889480,310791040508203,0),
  (198166619,25551576562139,0), (198676919,128550088428389,0), (199177499,304291580929964,1), (200003699,325724907469589,0),
  (200912519,94560406201889,1), (201228419,265214191629014,0), (202482180,525340944201328,1), (203974319,359444918344139,1),
  (204290219,202214041791389,1), (205301099,506175943234589,0), (205650900,303901596046303,1), (207036119,523441842184889,0),
  (210243600,64457352382678,1), (215516819,349541948517389,0), (219735180,198471882557203,1), (220449600,527222751103303,1),
  (223511400,401222451428053,0), (224629200,249530582849803,1), (224702219,185763396079889,1), (225445680,362217505973578,0),
  (225858780,22136974432828,0), (226976580,299217356135953,1), (228507480,135329617996828,1), (229999619,366214431844889,1),
  (230315519,259427349442889,0), (230752800,426302233780678,0), (231326399,185060794755464,1), (234631080,488654548455328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc161_2 : {xs : List Point // Path 580103632733625 (166455000,297899848669678,0) xs} :=
  ⟨arc161_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc161_2_ok : Path 580103632733625 (166455000,297899848669678,0) arc161_2 := checkedArc161_2.property

private def arc161_3 : List Point := [
  (236439119,108205152692264,1), (242392500,431321309842678,1), (243923400,368321160005053,1), (245454300,204433421865928,0),
  (248992499,150045113554964,0), (251228099,343052505006839,1), (251884080,540113942941828,1), (253789319,457417421722889,0),
  (254289899,456605634696839,1), (255660300,213204673229803,0), (256024919,45099283365764,1), (256778100,288509878329928,0),
  (259912919,255751430821514,0), (261239699,326816764485839,1), (262187280,439193425619203,1), (262464419,442859328172889,1),
  (262901700,313950146808553,0), (262974719,495414045888389,1), (269948700,180085010403553,0), (274541400,571188193624303,1),
  (274711619,39527346370139,0), (284032980,478205650120453,1), (284203199,270476942447339,0), (284747400,75521503480678,0),
  (288625680,137873818155328,1), (289000019,149077000333889,0), (291235619,468193877162639,1), (291551519,260519206459139,0),
  (291988800,277154565360928,1), (293388599,535470640291214,0), (294297419,304306139023514,0), (296581500,37710321697303,1),
  (297675119,563291157065264,0), (298685999,488924602377839,1), (303482819,468412248565889,1), (303628500,483948818025928,0),
  (303798719,412068960314639,1), (305159400,370504874037553,1), (309752100,458945292353803,1), (311963519,395399943199889,0),
  (313290299,542130968090339,0), (314650980,252300433458328,0), (315365400,26169566346178,0), (318087119,395509128901514,0),
  (320322719,109300475921264,1), (321489000,278606908503178,1), (321649499,180365809585589,1), (323700419,469173082264514,1)
]

set_option maxRecDepth 4096 in
private def checkedArc161_3 : {xs : List Point // Path 580103632733625 (234631080,488654548455328,1) xs} :=
  ⟨arc161_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc161_3_ok : Path 580103632733625 (234631080,488654548455328,1) arc161_3 := checkedArc161_3.property

private def arc161_4 : List Point := [
  (323836380,202184196412453,0), (324711299,142587556823339,1), (325668600,914740249678,1), (328015980,50601513535828,1),
  (328730400,404574279157303,1), (329508119,399516070840514,1), (329546880,466817408130328,1), (332885819,53175559073264,0),
  (337308300,207708992914678,0), (347674799,388910499689339,0), (350576100,267033224130928,0), (350736599,552907423530089,0),
  (353297819,490719060718514,0), (353637900,216698615681803,1)
]

set_option maxRecDepth 4096 in
private def checkedArc161_4 : {xs : List Point // Path 580103632733625 (323700419,469173082264514,1) xs} :=
  ⟨arc161_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc161_4_ok : Path 580103632733625 (323700419,469173082264514,1) arc161_4 := checkedArc161_4.property

private def cycle161 : Orbit := (580103632733625, 216698615681803, (arc161_0 ++ (arc161_1 ++ (arc161_2 ++ (arc161_3 ++ arc161_4)))))

set_option maxRecDepth 4096 in
private lemma cycle161_ok : OrbitValid cycle161 :=
  ⟨by decide, by decide, (joinPath arc161_0_ok (joinPath arc161_1_ok (joinPath arc161_2_ok (joinPath arc161_3_ok arc161_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc162_0 : List Point := [
  (25719239,435370159580984,1), (32148900,363201078503518,1), (33679800,22760060836768,0), (47219879,569709820511459,1),
  (51744539,139476908177234,1), (54806339,253030037867234,1), (56405279,103268503169459,1), (81409860,562249038914818,1),
  (90017039,247352381382734,1), (91615979,223700332061834,1), (94677779,488584844204084,0), (96446700,239384492860768,0),
  (109918739,380122194558734,0), (112027860,538118998855693,0), (115089660,286009213803568,1), (118151460,538337370258943,0),
  (119104139,443340715799609,0), (121213260,109674305679193,1), (145707660,261879173744443,1), (148769460,9769388692318,1),
  (150300360,501650974512943,0), (154620900,317124712417768,0), (155913779,187013936315834,1), (157376639,551216189005109,0),
  (159213600,52458571678768,1), (162275400,506561904737143,1), (176325660,35973957082318,0), (177278339,103882369447484,1),
  (180918360,351411449076943,1), (183980160,225411149401693,1), (185000879,433446064883459,0), (191124479,130892485680584,0),
  (191362500,570653911591018,1), (214598160,75171623965693,1), (215550839,489198710482109,0), (223273379,490877743938209,0),
  (226573200,80082554189893,1), (243175079,472316174661959,1), (245216160,479813834187943,1), (246747060,13263331144318,1),
  (252360479,157206239772209,1), (255422279,522978340215959,0), (258722100,18174261368518,0), (282910439,212958885370859,1),
  (285972239,376955809211609,1), (287809200,435372827277643,0), (289034039,213068071072484,1), (302812139,17844036566984,0)
]

set_option maxRecDepth 4096 in
private def checkedArc162_0 : {xs : List Point // Path 580103632733625 (0,298999885948018,0) xs} :=
  ⟨arc162_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc162_0_ok : Path 580103632733625 (0,298999885948018,0) arc162_0 := checkedArc162_0.property

private def arc162_1 : List Point := [
  (305873939,434059931161484,0), (306452160,330666165768193,0), (313596479,460960861692959,0), (338022839,415716733288484,0),
  (344724660,395085729726943,1), (345745379,266064384292334,0), (347208239,251938180850984,1), (349045200,488000335460893,1),
  (352107000,59337270881143,0), (353637900,298999885948018,1)
]

set_option maxRecDepth 4096 in
private def checkedArc162_1 : {xs : List Point // Path 580103632733625 (302812139,17844036566984,0) xs} :=
  ⟨arc162_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc162_1_ok : Path 580103632733625 (302812139,17844036566984,0) arc162_1 := checkedArc162_1.property

private def cycle162 : Orbit := (580103632733625, 298999885948018, (arc162_0 ++ arc162_1))

set_option maxRecDepth 4096 in
private lemma cycle162_ok : OrbitValid cycle162 :=
  ⟨by decide, by decide, (joinPath arc162_0_ok arc162_1_ok rfl), by decide +kernel⟩


private def arc163_0 : List Point := [
  (1401419,9403970277329,0), (7620480,558837338137333,0), (10586819,299619565196579,1), (12213180,319393094473708,0),
  (16710419,22287883069079,0), (27120539,554655527052254,1), (30488519,482833172523329,0), (33679800,458318554872433,1),
  (39673919,92057546407454,0), (56888039,47245308111629,0), (58174200,383526349259308,1), (59705100,547523273100058,1),
  (59949839,463461202706129,0), (61236000,484523123262433,0), (64297800,434188514813308,0), (65828700,219856982523433,0),
  (68761019,313267777899704,1), (74884619,489930243128954,1), (74980080,6357687914833,0), (76109339,227644350685379,0),
  (76510980,246020302981708,1), (79171139,139422303772379,0), (81008219,565705120056704,1), (82913339,381899483592254,0),
  (85975139,268455539603879,1), (86921100,327101605008433,0), (88452000,11882484417058,1), (98222339,520892881760879,1),
  (99474480,158562555980083,0), (108659880,310221495537208,0), (110095319,232033615890704,0), (114381839,259854132664754,0),
  (115062239,161781109116254,1), (117443639,524738644807004,1), (118124039,502331312484629,0), (122131800,315746292039433,0),
  (123567239,524847830508629,1), (126935219,453025475979704,0), (127064700,575147255611183,0), (143468939,531508158307754,0),
  (145306019,327243547707704,1), (147211139,193881705394004,1), (151218900,127619328139558,0), (155811600,39506466928183,0),
  (159458339,168878179721879,0), (160744500,298907430499933,0), (169895880,514180386172708,1), (172957680,186404909894458,1)
]

set_option maxRecDepth 4096 in
private def checkedArc163_0 : {xs : List Point // Path 580103632733625 (0,154454747250058,0) xs} :=
  ⟨arc163_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc163_0_ok : Path 580103632733625 (0,154454747250058,0) arc163_0 := checkedArc163_0.property

private def arc163_1 : List Point := [
  (177454919,535897423513079,0), (179360039,503423169500879,1), (184898700,431483135761933,1), (186429600,191929706396683,1),
  (186769800,287224560426058,0), (188300700,47671131060808,1), (191022300,2929256883808,1), (191362500,199111699214683,1),
  (194669039,491085185217254,0), (203480219,340891760410829,1), (207766739,469599865486379,0), (210828539,255268333196504,1),
  (217047600,243465357563683,1), (218578500,155243310650683,1), (220013939,293264957362004,0), (220694339,296079522115004,0),
  (223171200,67130449439308,0), (226573200,162534489170308,0), (226817939,472741987344254,0), (228070080,163148355448333,1),
  (229600980,327145279289083,0), (231131880,264145129451458,0), (232567319,234217329923204,1), (236853839,514256817451004,1),
  (239915639,451256667613379,0), (241752719,423545336540954,1), (250727400,547329165186058,0), (255320100,106109744919433,0),
  (258722100,226735681725808,1), (260218980,227349548003833,0), (263280780,50905454177833,0), (264811680,568008937073833,1),
  (266342580,404121198934708,1), (269404380,303342796334833,0), (272064539,357247778514254,1), (275126339,193360040375129,1),
  (281345400,523199125126933,1), (283216500,378940549791058,0), (287469000,523417496530183,0), (288053939,19839697003754,0),
  (290871000,265714977205933,1), (291115739,259502312070629,1), (306050519,563412220322579,0), (307275239,175016842502129,0),
  (315365400,569251227723433,1), (316460639,11238290064629,0), (316556100,32627767725808,1), (319828619,519519568269329,0)
]

set_option maxRecDepth 4096 in
private def checkedArc163_1 : {xs : List Point // Path 580103632733625 (172957680,186404909894458,1) xs} :=
  ⟨arc163_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc163_1_ok : Path 580103632733625 (172957680,186404909894458,1) arc163_1 := checkedArc163_1.property

private def arc163_2 : List Point := [
  (323264639,518599982026754,1), (324516780,103532962361083,0), (325952219,368297371518704,1), (329014019,204409633379579,1),
  (329109480,494636145581833,1), (330640380,78529436688958,0), (333702180,431745181445833,0), (342485939,497223847997504,0),
  (345643200,21054083353558,0), (351977519,122847914265704,1), (352351739,437147448614504,1), (353637900,154454747250058,0)
]

set_option maxRecDepth 4096 in
private def checkedArc163_2 : {xs : List Point // Path 580103632733625 (319828619,519519568269329,0) xs} :=
  ⟨arc163_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc163_2_ok : Path 580103632733625 (319828619,519519568269329,0) arc163_2 := checkedArc163_2.property

private def cycle163 : Orbit := (580103632733625, 154454747250058, (arc163_0 ++ (arc163_1 ++ arc163_2)))

set_option maxRecDepth 4096 in
private lemma cycle163_ok : OrbitValid cycle163 :=
  ⟨by decide, by decide, (joinPath arc163_0_ok (joinPath arc163_1_ok arc163_2_ok rfl) rfl), by decide +kernel⟩


private def arc164_0 : List Point := [
  (510300,405810598651228,1), (1074060,304868244188278,1), (2041200,169532740334728,0), (3061800,440786418405103,1),
  (4592700,507171324993103,1), (11396819,329359019268164,1), (14609279,468430753844939,1), (16383060,388613677334653,0),
  (17913960,1004436565903,0), (18370800,45315807119353,1), (18881100,445772565445978,0), (19444860,370052108058403,0),
  (22914900,202728659841478,1), (23692619,292088566673789,1), (24445800,294335463504853,1), (25617060,324227042397028,1),
  (26705819,282955096077539,0), (28236719,467478931823789,1), (30379979,155797427965064,0), (32148900,441004789808353,0),
  (34753860,277244261677153,0), (36401519,568839658165664,1), (39463319,559558873527539,1), (40994219,138757179464789,0),
  (41285700,570575288616103,1), (42456960,20363234774653,0), (45076619,25495211645789,0), (45227279,451288598689814,1),
  (45688979,462500063829689,1), (51030000,74322808517728,0), (51593760,553484086788403,0), (52560900,418148582934853,1),
  (57372419,568328391785039,1), (64808100,293458511679103,0), (65371860,116850465990028,1), (74163719,50826294422789,1),
  (74776079,538274940757439,0), (75694619,311015821395164,0), (77376179,442116999753314,0), (77667660,235677438379153,0),
  (80437979,29285861909189,0), (80680860,150152104985653,1), (81137700,371016755066728,0), (81968879,440806771333814,0),
  (82211760,393090291101278,0), (82668600,109516999674853,0), (91003619,188946206978414,0), (92534519,449135733950789,1)
]

set_option maxRecDepth 4096 in
private def checkedArc164_0 : {xs : List Point // Path 580103632733625 (0,55797634475353,0) xs} :=
  ⟨arc164_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc164_0_ok : Path 580103632733625 (0,55797634475353,0) arc164_0 := checkedArc164_0.property

private def arc164_1 : List Point := [
  (92976660,268979077374778,1), (94216079,133279575314,1), (95989860,82566155679778,0), (98487900,265834529167978,1),
  (105292019,347411055270164,1), (106312619,495648842843039,1), (106754760,210673912707028,1), (106924979,478659547670189,1),
  (107843519,327066119534039,1), (107892119,402584496718289,1), (109525079,105060738836939,0), (109986779,267603586429064,1),
  (111055979,138253192130939,0), (112829760,358805980791028,0), (115891560,365466308590153,0), (116858700,28355628133603,0),
  (119070119,419146061237789,0), (120601019,99231955476539,1), (124732019,540704409273914,1), (126656460,241355094863653,1),
  (127895879,276373104686564,0), (131200560,398767947585778,1), (131657400,39528964933228,1), (132167700,238210546656853,0),
  (134379119,145745064368789,1), (134670600,407997778896478,0), (136201500,196941817655353,0), (141673979,45445345749689,1),
  (142135679,510650958246314,0), (146966400,526824751285603,0), (147476700,422843568104728,1), (148497300,315768790044478,0),
  (151510500,104133971274103,1), (152288219,154514582626289,0), (152749919,115282253615414,0), (154212660,301298045055778,1),
  (155301419,448043876934539,1), (155350019,246121386289664,1), (157444679,312915652603439,0), (160044779,519420476503814,0),
  (161575679,552612929797814,0), (161818560,36598975295653,0), (162275400,30466551698353,0), (164316600,118979760482353,0),
  (165337200,11904982422103,0), (166528019,540123818638289,1), (168058919,421984889480039,0), (169128119,292634495181914,1)
]

set_option maxRecDepth 4096 in
private def checkedArc164_1 : {xs : List Point // Path 580103632733625 (92534519,449135733950789,1) xs} :=
  ⟨arc164_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc164_1_ok : Path 580103632733625 (92534519,449135733950789,1) arc164_1 := checkedArc164_1.property

private def arc164_2 : List Point := [
  (170610419,300752365442414,0), (174114360,155425947684778,0), (175596660,154847090155528,1), (177584400,366430955598478,1),
  (181156500,395219585593603,0), (183659400,464119229531728,1), (186531779,489578117832689,0), (187450319,438872277998039,0),
  (187498919,262171684428539,1), (188981219,144180069312164,0), (194934600,210804935548978,1), (195955200,2842569187228,0),
  (196465500,378077430438478,1), (197146019,497759766407789,1), (200207819,236260011015914,0), (200499300,160255421909353,0),
  (201277019,106909616717789,0), (202759319,543799737259664,1), (202807919,568874320293164,0), (203201460,256531907389528,1),
  (210243600,168440883318478,1), (212338260,285214817895778,0), (214277400,253281639693853,1), (215516819,88968499523789,1),
  (215808300,496219825809478,0), (218116919,245029529273414,0), (219647819,126890600115164,1), (220211579,185714310210314,0),
  (221572260,246050080033528,1), (222661019,420419894423414,1), (225552600,75633036937228,0), (226573200,372108612082978,1),
  (229294919,438144373320539,1), (231117300,529521464805103,0), (234179100,132631439398228,0), (235350360,61635429988903,1),
  (235520579,139310387019689,0), (238582379,483136161436814,1), (239894460,219048282711028,0), (241182479,437422014583439,0),
  (241882200,304522662777103,0), (242713379,294061188349814,0), (242956260,99599125133278,1), (244487160,191205928796653,1),
  (246134819,576264285876164,1), (247665719,332015871341039,1), (251019000,408871264509478,1), (254809919,411248295486914,0)
]

set_option maxRecDepth 4096 in
private def checkedArc164_2 : {xs : List Point // Path 580103632733625 (169128119,292634495181914,1) xs} :=
  ⟨arc164_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc164_2_ok : Path 580103632733625 (169128119,292634495181914,1) arc164_2 := checkedArc164_2.property

private def arc164_3 : List Point := [
  (254960579,332603741023439,0), (256491479,491905679694314,0), (256734360,495288107822278,0), (257191200,9939639792853,1),
  (258022379,575541927139064,0), (259796160,375838950244528,1), (261783900,7319182953853,0), (262974719,134280565698164,0),
  (267669479,29251199781689,1), (270561060,201283942367278,0), (270731279,19970415143564,0), (272043360,452924055591778,0),
  (276636060,71975142622153,1), (281637000,198033674671603,1), (283945619,512097755448164,1), (284339160,571751027980903,1),
  (285476519,217405546762289,1), (287571179,158090327699189,0), (290171279,188041872071939,1), (290414160,467664125311153,1),
  (292912200,20385071914978,1), (295415100,139728510003853,1), (298185419,166271976274289,0), (299254619,36921581976164,0),
  (299648160,478943181599653,1), (300736919,19817555161289,0), (300785519,70114035270164,1), (302267819,456560361661289,1),
  (302418479,176140630594814,1), (302880179,111686404508564,0), (305480279,166859845956689,1), (307011179,326161784627564,0),
  (307710900,258555482392978,1), (309752100,296624897026228,0), (310724100,349583428527103,0), (313494419,548640303365039,0),
  (315316800,170409692160478,0), (316658279,183421410476189,1), (321032160,332492226699403,1), (323019900,468410400916228,0),
  (323530200,440094908961478,0), (329094900,112104527492728,1), (329872619,120667015122539,1), (330625800,102823742854603,1),
  (331354919,53119194156914,0), (331403519,557409821622539,0), (331797060,258824807123653,0), (332934419,313161407087414,1)
]

set_option maxRecDepth 4096 in
private def checkedArc164_3 : {xs : List Point // Path 580103632733625 (254809919,411248295486914,0) xs} :=
  ⟨arc164_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc164_3_ok : Path 580103632733625 (254809919,411248295486914,0) arc164_3 := checkedArc164_3.property

private def arc164_4 : List Point := [
  (334567379,192190928733689,1), (334858860,240263237847403,0), (336098279,452380455706064,1), (338328900,72939789630478,1),
  (338839200,473396547957103,1), (340370100,136231101339103,1), (341901000,76506522550228,1), (344112419,304501074531539,1),
  (345643319,388137321976289,1), (349725719,350541045383414,1), (351256619,434177292828164,0), (351407279,330310841289314,1),
  (352938179,10396735528064,0), (353637900,55797634475353,1)
]

set_option maxRecDepth 4096 in
private def checkedArc164_4 : {xs : List Point // Path 580103632733625 (332934419,313161407087414,1) xs} :=
  ⟨arc164_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc164_4_ok : Path 580103632733625 (332934419,313161407087414,1) arc164_4 := checkedArc164_4.property

private def cycle164 : Orbit := (580103632733625, 55797634475353, (arc164_0 ++ (arc164_1 ++ (arc164_2 ++ (arc164_3 ++ arc164_4)))))

set_option maxRecDepth 4096 in
private lemma cycle164_ok : OrbitValid cycle164 :=
  ⟨by decide, by decide, (joinPath arc164_0_ok (joinPath arc164_1_ok (joinPath arc164_2_ok (joinPath arc164_3_ok arc164_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc165_0 : List Point := [
  (11090520,27085677106258,1), (15309000,406743772447783,0), (42627179,542326458192404,1), (57017520,278321976545383,1),
  (60079320,32763333590758,0), (62562899,249856785121829,1), (73857420,554561801656633,1), (76306979,238462650570029,0),
  (76340999,220704202787954,1), (96446700,66193569079408,0), (108455879,178847257482779,1), (108489899,463751574605204,0),
  (113286600,342433394190658,0), (120703079,217389810156404,1), (121315320,65082301271758,0), (125329799,21767854427204,1),
  (153464220,324179971227883,1), (155913779,72827941204904,1), (157478699,542256094073579,0), (172753679,210947853760529,0),
  (174318599,100272373895579,1), (186565799,138814926569204,0), (200922120,86919441596758,1), (203371679,143361904454654,1),
  (203983920,572795813828008,1), (208202400,321906482285158,1), (217762020,363159266708008,1), (218714699,230530915934204,1),
  (220823820,268932006205633,1), (228104100,352587664441783,0), (233989679,353216822977904,0), (235554599,368650828489829,0),
  (237051479,419601729565904,0), (241882200,294282499774033,0), (248380020,354096853473133,0), (266750820,242727437815633,1),
  (267703499,258591641251829,1), (270765299,249310856613704,0), (274031100,200273610674908,0), (284509379,187472927911154,1),
  (284543399,396711553807454,1), (286074299,202906933423079,0), (289340100,384906632122783,0), (299818379,494175563775779,1),
  (301383299,534831466363079,1), (304649100,367764476967658,1), (316658279,52191843597779,1), (329517720,391875106235383,0)
]

set_option maxRecDepth 4096 in
private def checkedArc165_0 : {xs : List Point // Path 580103632733625 (0,449107824678283,0) xs} :=
  ⟨arc165_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc165_0_ok : Path 580103632733625 (0,449107824678283,0) arc165_0 := checkedArc165_0.property

private def arc165_1 : List Point := [
  (331048620,54709659617383,1), (331967279,308450685311654,1), (332001299,139360855077329,0), (332579520,575088713562133,1),
  (336798000,172867999567033,0), (338328900,340140494456533,1), (339859800,53418841989283,1), (347888520,330949484728633,1),
  (350372099,108898044323954,1), (353637900,449107824678283,1)
]

set_option maxRecDepth 4096 in
private def checkedArc165_1 : {xs : List Point // Path 580103632733625 (329517720,391875106235383,0) xs} :=
  ⟨arc165_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc165_1_ok : Path 580103632733625 (329517720,391875106235383,0) arc165_1 := checkedArc165_1.property

private def cycle165 : Orbit := (580103632733625, 449107824678283, (arc165_0 ++ arc165_1))

set_option maxRecDepth 4096 in
private lemma cycle165_ok : OrbitValid cycle165 :=
  ⟨by decide, by decide, (joinPath arc165_0_ok arc165_1_ok rfl), by decide +kernel⟩


private def arc166_0 : List Point := [
  (3061800,385939517306113,0), (8334900,236270183867488,1), (13444499,348414477645119,0), (13539960,325780622059663,0),
  (16506299,440021281308494,1), (18132660,20497400316163,1), (22113000,531071578254988,0), (38952900,227207770632613,1),
  (45688860,105662247583663,0), (46511939,187649450572469,1), (47219760,298156639548538,0), (47457900,495125218931113,0),
  (47702639,221873102159594,1), (49573739,430587636688094,0), (50281560,405704555649163,0), (55792800,503447595743863,0),
  (59949839,512634625586969,0), (61480739,117054828599594,1), (62433299,300809511736619,1), (62528760,381902072694913,1),
  (63964199,182670582578369,0), (65828700,535087185725863,1), (71101800,259308366910363,0), (78660839,279365439937469,0),
  (79273199,438929424292244,1), (79606800,476782021058113,1), (79851539,414476679826094,1), (81722639,43087581620969,1),
  (82334999,152207771824994,0), (84879900,528887864222488,0), (87941700,535548192021613,0), (96208560,354278090183788,0),
  (97643999,458910407689619,0), (109986660,447304307968288,0), (110809739,169306252699469,0), (111517560,110138861350288,1),
  (112952999,135065616669869,0), (114483899,16926687511619,0), (120090600,264986023394863,0), (127309439,485010643075844,1),
  (127649639,307426165255094,0), (128595600,78909324336613,0), (141087539,556745649043469,1), (145101899,125894017733369,0),
  (145435500,355149149447863,1), (146728260,22790300050288,1), (150708600,482920683838363,1), (159458339,374951455837844,1)
]

set_option maxRecDepth 4096 in
private def checkedArc166_0 : {xs : List Point // Path 580103632733625 (0,253169704130113,0) xs} :=
  ⟨arc166_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc166_0_ok : Path 580103632733625 (0,253169704130113,0) arc166_0 := checkedArc166_0.property

private def arc166_1 : List Point := [
  (159798539,323476463393969,1), (160506360,115816517834788,0), (169079400,169776091577863,0), (174284460,57511353167038,0),
  (175107539,50075466524969,1), (176298239,513071368393469,1), (177346260,392056342946038,1), (178781699,402133842844619,1),
  (179115300,327525166936738,0), (181326600,297304991075863,1), (191947439,188195379080594,0), (192893400,218776208118238,0),
  (205385339,235739686265969,1), (206337899,369050575252244,0), (206916239,117600757107719,1), (208202400,327743538339988,1),
  (208787339,326315291636219,1), (210318239,157732568327219,1), (210930599,65077581928244,1), (211264200,208294380762238,0),
  (220694339,88448174773844,1), (231846300,545920833675988,0), (238582260,424375310627038,1), (239065139,511979511377219,0),
  (240113160,515982114290413,1), (240596039,393840582218969,0), (242467139,22451484013844,1), (245624400,361506183631363,1),
  (255905039,69995791199219,1), (256857599,203306680185494,1), (260253000,163528243095988,0), (270635699,577704451057619,1),
  (272166599,182124654070244,0), (273792960,488358131779288,0), (280835100,501154696009738,0), (284992139,271880153503844,0),
  (286863239,480594688032344,0), (289006499,320244566625869,0), (290632860,184494324156913,0), (292401900,548735398428988,0),
  (302880060,488576503182538,1), (303703139,38610967854344,0), (304649100,524932915474738,0), (305234039,374466186052844,1),
  (307377299,37562785118744,0), (319012139,320091706643594,0), (320543039,176730880409969,1), (324550800,202507538576113,1)
]

set_option maxRecDepth 4096 in
private def checkedArc166_1 : {xs : List Point // Path 580103632733625 (159458339,374951455837844,1) xs} :=
  ⟨arc166_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc166_1_ok : Path 580103632733625 (159458339,374951455837844,1) arc166_1 := checkedArc166_1.property

private def arc166_2 : List Point := [
  (328293000,263894166378613,1), (334933499,483695561958494,0), (336798000,557033511752488,0), (337042739,441991476635594,0),
  (338328900,497308932963613,0), (339526199,154500671559119,1), (339621660,341503363093663,1), (342071100,558695560766113,1),
  (345132900,540133991489863,0), (349289939,303980749781594,0), (353399760,157088713049038,1), (353637900,253169704130113,0)
]

set_option maxRecDepth 4096 in
private def checkedArc166_2 : {xs : List Point // Path 580103632733625 (324550800,202507538576113,1) xs} :=
  ⟨arc166_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc166_2_ok : Path 580103632733625 (324550800,202507538576113,1) arc166_2 := checkedArc166_2.property

private def cycle166 : Orbit := (580103632733625, 253169704130113, (arc166_0 ++ (arc166_1 ++ arc166_2)))

set_option maxRecDepth 4096 in
private lemma cycle166_ok : OrbitValid cycle166 :=
  ⟨by decide, by decide, (joinPath arc166_0_ok (joinPath arc166_1_ok arc166_2_ok rfl) rfl), by decide +kernel⟩

private def cycle167 : Orbit := (580103632733625, 442819580971276, [
  (39293100,507275540163901,1), (91820099,461704362127763,0), (105292019,356733228585488,0), (126860580,302858069581576,0),
  (143700480,330482052092701,1), (223171319,163365351007613,0), (243379199,295960467061013,0), (353637900,442819580971276,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle167 : {o : Orbit // OrbitValid o} :=
  ⟨cycle167, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle167_ok : OrbitValid cycle167 := checkedCycle167.property

private def cycle168 : Orbit := (580103632733625, 459497332942156, [
  (105394079,531849624279728,0), (155913779,283233781679603,0), (269438400,321377420386531,0), (353637900,459497332942156,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle168 : {o : Orbit // OrbitValid o} :=
  ⟨cycle168, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle168_ok : OrbitValid cycle168 := checkedCycle168.property

private def cycle169 : Orbit := (580103632733625, 528298028060311, [
  (78211980,308533900527361,0), (108938639,171688490387168,1), (159043500,209087563487311,1), (159458339,503176280520668,1),
  (215591339,549216251372543,0), (243243000,347207476042936,0), (266111039,300600408772418,1), (269438400,390178115504686,0),
  (336838619,184579682225693,0), (353637900,528298028060311,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle169 : {o : Orbit // OrbitValid o} :=
  ⟨cycle169, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle169_ok : OrbitValid cycle169 := checkedCycle169.property

private def cycle170 : Orbit := (580103632733625, 378474540586651, [
  (22185900,83380251221776,0), (42661080,100393116641326,1), (50072699,525494808472388,1), (61479000,147836210414401,0),
  (75733499,215053862156888,0), (100592399,276878965872263,0), (151112099,28263123272138,0), (164584019,503395622463488,1),
  (190244819,192954676147988,1), (190584900,359620076333026,1), (207084719,496818483770363,1), (227292599,49309967090138,0),
  (227899980,404256924263701,0), (244739880,431880906774826,0), (246717900,451700018036776,0), (257604419,248202641170238,0),
  (291284219,275826623681363,0), (308124119,579690431303738,0), (312099480,542376836819326,0), (330917400,9716297858776,0),
  (334285380,247282547454451,1), (351125280,274906529965576,1), (353190899,194007018338888,1), (353637900,378474540586651,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle170 : {o : Orbit // OrbitValid o} :=
  ⟨cycle170, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle170_ok : OrbitValid cycle170 := checkedCycle170.property

private def cycle171 : Orbit := (580103632733625, 501233931340651, [
  (1496999,251740257902888,0), (31808819,450632931982988,0), (39827819,208594228075988,1), (42661080,223152507395326,0),
  (56133000,13210240310776,0), (62013600,354344500527526,0), (78853500,381968483038651,1), (82328519,202017089382863,1),
  (102536399,334612205436263,1), (132848219,533504879516363,1), (140332500,151330152866401,0), (153056099,85996362836138,1),
  (163053000,520088395594276,1), (166528019,561128862027488,0), (177914999,147821466551513,1), (191386919,42850333009238,1),
  (203575799,417484152969638,1), (205714080,242006971648951,0), (227899980,527016315017701,0), (230412600,50480692905151,0),
  (233887619,36273194316113,1), (244739880,554640297528826,0), (292426319,125722280542613,0), (306753480,407750866715701,0),
  (308731500,427569977977651,0), (325571400,455193960488776,1), (328939380,112656577350826,1), (329474099,562181204218388,1),
  (342946019,457210070676113,1), (353637900,501233931340651,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle171 : {o : Orbit // OrbitValid o} :=
  ⟨cycle171, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle171_ok : OrbitValid cycle171 := checkedCycle171.property

private def cycle172 : Orbit := (580103632733625, 400427868363031, [
  (81001739,379586523840278,0), (136012079,482716058548478,0), (186531779,234100215948353,0), (266818860,141990165314506,0),
  (269438400,262307955807406,1), (333600239,296714576306903,0), (334178460,252486095359006,1), (353637900,400427868363031,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle172 : {o : Orbit // OrbitValid o} :=
  ⟨cycle172, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle172_ok : OrbitValid cycle172 := checkedCycle172.property

private def cycle173 : Orbit := (580103632733625, 2180658907936, [
  (9355500,17527315858561,1), (55323119,247798203466568,0), (84199500,140300571463561,1), (85634939,446690877546668,1),
  (87567480,377866821059236,0), (130541339,483522854228168,0), (168399000,278420484019186,0), (185238900,306044466530311,1),
  (186674339,529562825080043,1), (188606880,543610716125986,1), (194594400,321391123480936,1), (206882219,82054308399818,0),
  (231580739,566394801761543,0), (237194039,280946982479918,0), (257401919,413542098533318,0), (272806380,101626995947986,1),
  (287713739,32331139879793,0), (307921619,164926255933193,0), (340165980,212122925992486,1), (353637900,2180658907936,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle173 : {o : Orbit // OrbitValid o} :=
  ⟨cycle173, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle173_ok : OrbitValid cycle173 := checkedCycle173.property

private def cycle174 : Orbit := (580103632733625, 470736458459776, [
  (5346000,148018186583776,0), (18784019,205074289028363,1), (69303719,536562079161863,0), (80690699,123254683685888,1),
  (81686880,505288360394326,0), (86143619,260322254050613,1), (106351499,392917370104013,0), (131210399,454742473819388,1),
  (160540380,386022912092326,0), (170343119,39330393961613,0), (190584900,451881994206151,0), (195202019,101155497676988,1),
  (274784400,9898274028151,1), (291624300,37522256539276,1), (308430299,558661265170763,1), (312099480,54535121958826,1),
  (321902219,453690131628488,0), (334285380,339544465327576,0), (347757300,129602198243026,1), (353637900,470736458459776,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle174 : {o : Orbit // OrbitValid o} :=
  ⟨cycle174, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle174_ok : OrbitValid cycle174 := checkedCycle174.property

private def cycle175 : Orbit := (580103632733625, 332732733355531, [
  (96208679,200689391251103,0), (101039400,498476628422281,1), (142237739,180431804076278,0), (247767779,34945496184353,0),
  (266818860,74295030307006,1), (353637900,332732733355531,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle175 : {o : Orbit // OrbitValid o} :=
  ⟨cycle175, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle175_ok : OrbitValid cycle175 := checkedCycle175.property

private def cycle176 : Orbit := (580103632733625, 209198574727651, [
  (16839900,236822557238776,1), (22720500,577956817455526,0), (40644299,85258059520388,1), (46097219,222325629885113,0),
  (65381580,299875393510201,0), (84199500,347318487283276,0), (91163999,416745849653888,0), (104407380,32405086656451,1),
  (104635919,311774716111613,0), (155155619,63158873511488,0), (166420980,465619288576951,1), (192203399,499617797187263,1),
  (213305400,559102353201901,0), (248176019,388069524951863,1), (250620480,23635568398951,1), (268383899,520664641005263,0),
  (281855819,415693507462988,0), (292158900,439836904899901,0), (293242799,2386111987013,1), (298695719,139453682351738,1),
  (334819980,161755480954576,0), (343762499,333873902120513,0), (351659880,189379463465701,1), (353637900,209198574727651,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle176 : {o : Orbit // OrbitValid o} :=
  ⟨cycle176, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle176_ok : OrbitValid cycle176 := checkedCycle176.property

private def cycle177 : Orbit := (580103632733625, 273050373037951, [
  (16839900,300674355549076,1), (19352520,404242366170151,1), (24698520,81524094294151,1), (52220819,424362852172013,1),
  (65692739,319391718629738,1), (77079719,486187955887388,1), (78853500,153784924735951,0), (82532639,43151893518488,1),
  (125737920,247267989360901,0), (204591420,128002541058901,0), (217251839,153647823562988,0), (226777320,413011884427651,1),
  (228638819,320444060820638,1), (242110739,215472927278363,0), (254299619,10003114505138,1), (267771539,485135613696488,0),
  (331452000,568144662402826,1), (343150139,298344874811738,1), (350269920,35484123442276,0), (353637900,273050373037951,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle177 : {o : Orbit // OrbitValid o} :=
  ⟨cycle177, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle177_ok : OrbitValid cycle177 := checkedCycle177.property

private def cycle178 : Orbit := (580103632733625, 321273087382756, [
  (155573579,482111897666153,0), (185238900,45033262271506,0), (206093279,233496055066028,0), (256612979,564983845199528,0),
  (269438400,183153174827131,0), (353637900,321273087382756,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle178 : {o : Orbit // OrbitValid o} :=
  ⟨cycle178, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle178_ok : OrbitValid cycle178 := checkedCycle178.property

private def cycle179 : Orbit := (580103632733625, 26747441773561, [
  (9355500,42094098724186,1), (177488939,425399665729793,0), (185238900,330611249395936,1), (228008639,176783823129668,1),
  (269438400,468731161951561,0), (278528339,508271613263168,1), (323434739,545103589944668,0), (353637900,26747441773561,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle179 : {o : Orbit // OrbitValid o} :=
  ⟨cycle179, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle179_ok : OrbitValid cycle179 := checkedCycle179.property

private def cycle180 : Orbit := (580103632733625, 87323669035111, [
  (5987520,445207709123686,1), (36646139,175080526184318,0), (165031020,125997244550686,1), (263423459,245061281879168,1),
  (319556459,291101252731043,1), (353637900,87323669035111,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle180 : {o : Orbit // OrbitValid o} :=
  ⟨cycle180, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle180_ok : OrbitValid cycle180 := checkedCycle180.property

private def cycle181 : Orbit := (580103632733625, 176857769906326, [
  (2512620,280425780527401,1), (4821239,536806447160738,0), (24698520,565435123896151,1), (30482039,226365500845238,0),
  (41869019,393161738102888,1), (67529819,82720791787388,0), (97841639,281613465867488,0), (105860639,39574761960488,1),
  (131521439,309237448378613,0), (156380339,371062552093988,1), (170911620,556665605638651,1), (193097520,261571316273776,0),
  (255111120,114681885460651,1), (271951020,142305867971776,0), (307939439,205318657027238,1), (331452000,471952059271201,0),
  (333430020,491771170533151,0), (353637900,176857769906326,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle181 : {o : Orbit // OrbitValid o} :=
  ⟨cycle181, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle181_ok : OrbitValid cycle181 := checkedCycle181.property

private def cycle182 : Orbit := (580103632733625, 95294225253736, [
  (97882139,354254262550943,1), (122580659,258491123179043,1), (185238900,399158032876111,0), (258586020,287434370275561,0),
  (350480639,271382315017568,1), (353637900,95294225253736,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle182 : {o : Orbit // OrbitValid o} :=
  ⟨cycle182, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle182_ok : OrbitValid cycle182 := checkedCycle182.property

private def cycle183 : Orbit := (580103632733625, 146198424890026, [
  (55282619,80275032070988,0), (65381580,236875243672576,1), (66669599,247071269328638,0), (84199500,284318337445651,1),
  (92330399,516733955746763,1), (122642219,135522997093238,1), (130661219,473587925919863,1), (156322019,163146979604363,1),
  (173161919,467010787226738,0), (191119500,211092859995526,0), (213305400,496102203364276,1), (233780580,513115068783826,1),
  (255966480,218020779418951,0), (268748399,412815164395388,1), (280665000,26494500675151,1), (319268099,164199321795263,1),
  (334819980,98755331116951,0), (353637900,146198424890026,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle183 : {o : Orbit // OrbitValid o} :=
  ⟨cycle183, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle183_ok : OrbitValid cycle183 := checkedCycle183.property

private def cycle184 : Orbit := (580103632733625, 313665628503736, [
  (1639559,72438687610043,0), (5987520,91446035858686,1), (7252859,367094501062043,1), (80831520,214219291463686,0),
  (84199500,451785541059361,0), (101039400,479409523570486,0), (128500139,2457931915193,0), (179019839,333945722048693,0),
  (330578939,168201826981943,0), (353637900,313665628503736,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle184 : {o : Orbit // OrbitValid o} :=
  ⟨cycle184, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle184_ok : OrbitValid cycle184 := checkedCycle184.property

private def cycle185 : Orbit := (580103632733625, 229374266849236, [
  (5987520,7154674204186,1), (32257559,149414607255668,0), (58078739,576665536761068,0), (84199500,367494179404861,1),
  (107026920,172898569270936,1), (159118139,79433851560818,0), (185238900,533238074471611,1), (191226420,311018481826561,1),
  (209637839,410921641694318,0), (234336359,315158502322418,1), (284856059,66542659722293,0), (353637900,229374266849236,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle185 : {o : Orbit // OrbitValid o} :=
  ⟨cycle185, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle185_ok : OrbitValid cycle185 := checkedCycle185.property

private def cycle186 : Orbit := (580103632733625, 555062482241776, [
  (56133000,67038791211901,0), (62426819,306616991539613,0), (72972900,94662773723026,1), (79266719,30377166428363,0),
  (87285719,368442095254988,1), (121514580,157715609994451,1), (137805419,119826252654863,1), (163466219,389488939072988,0),
  (185238900,278822657130526,0), (230825819,444736904095238,0), (238844819,202698200188238,0), (241371900,370902598834276,1),
  (247252500,131933226317401,1), (264092400,159557208828526,1), (275892599,59053491130388,0), (331452000,270053138873026,1),
  (331865219,527608851628613,0), (353637900,555062482241776,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle186 : {o : Orbit // OrbitValid o} :=
  ⟨cycle186, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle186_ok : OrbitValid cycle186 := checkedCycle186.property

private def cycle187 : Orbit := (580103632733625, 32754480901651, [
  (28066500,78794451753526,0), (65381580,123431299684201,1), (131827619,270913267108238,0), (143214599,437709504365888,1),
  (148667519,574777074730613,1), (193734299,189093661765763,0), (252598500,447114218568526,0), (257725919,415610318356988,0),
  (258479100,208144846051651,1), (334819980,565415019862201,0), (350746319,160417337063738,0), (353637900,32754480901651,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle187 : {o : Orbit // OrbitValid o} :=
  ⟨cycle187, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle187_ok : OrbitValid cycle187 := checkedCycle187.property

private def cycle188 : Orbit := (580103632733625, 552973996627561, [
  (244739,279454777891043,0), (58004100,68019636987811,1), (207936839,159750853676168,0), (308976239,242622801209543,1),
  (344282400,537627339676936,0), (353637900,552973996627561,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle188 : {o : Orbit // OrbitValid o} :=
  ⟨cycle188, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle188_ok : OrbitValid cycle188 := checkedCycle188.property

private def cycle189 : Orbit := (580103632733625, 374047147041076, [
  (3232019,463342147652138,1), (16703939,358371014109863,1), (28090919,525167251367513,0), (62013600,227157716227951,1),
  (80831520,274600810001026,0), (108898020,320640780852901,1), (163053000,392901611294701,1), (209937420,486384675919651,1),
  (218782739,524114909176613,1), (230169719,110807513700638,0), (235622639,247875084065363,1), (247252500,531021523850326,0),
  (280689419,442295303834138,0), (353637900,374047147041076,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle189 : {o : Orbit // OrbitValid o} :=
  ⟨cycle189, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle189_ok : OrbitValid cycle189 := checkedCycle189.property

private def cycle190 : Orbit := (580103632733625, 113815401597406, [
  (57936179,314351706642728,0), (353637900,113815401597406,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle190 : {o : Orbit // OrbitValid o} :=
  ⟨cycle190, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle190_ok : OrbitValid cycle190 := checkedCycle190.property

private def cycle191 : Orbit := (580103632733625, 5407702978186, [
  (16839900,33031685489311,1), (57908639,245570815153418,0), (78211980,365747208178861,1), (153334739,33786949234793,1),
  (260082900,432044766205561,1), (304893839,448146686901668,0), (330715019,295293983673443,0), (353637900,5407702978186,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle191 : {o : Orbit // OrbitValid o} :=
  ⟨cycle191, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle191_ok : OrbitValid cycle191 := checkedCycle191.property

private def cycle192 : Orbit := (580103632733625, 409312303127236, [
  (4497239,48315926597693,1), (34809059,247208600677793,1), (79715459,284040577359293,0), (101039400,575056198193986,0),
  (156056339,462675664264568,1), (198710820,503233843665061,0), (202078800,160696460527111,0), (206576039,214059821664443,1),
  (208066320,518580500615686,1), (275425920,48972797926561,0), (332313959,201168629825918,1), (353637900,409312303127236,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle192 : {o : Orbit // OrbitValid o} :=
  ⟨cycle192, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle192_ok : OrbitValid cycle192 := checkedCycle192.property

private def cycle193 : Orbit := (580103632733625, 277812325438156, [
  (28951139,95594513913653,0), (33441779,447339891221978,1), (148939560,406110377545381,1), (168399000,554052150549406,0),
  (180510239,509954251580528,1), (231029939,261338408980403,1), (233139060,544230290101006,1), (249978960,571854272612131,1),
  (286040279,364467943688603,1), (353637900,277812325438156,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle193 : {o : Orbit // OrbitValid o} :=
  ⟨cycle193, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle193_ok : OrbitValid cycle193 := checkedCycle193.property

private def cycle194 : Orbit := (580103632733625, 215908885314631, [
  (67359600,326404815359131,1), (147817019,403119682063853,1), (193846079,382862094889028,1), (255218040,170482780740781,0),
  (294885479,465734042422403,0), (353637900,215908885314631,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle194 : {o : Orbit // OrbitValid o} :=
  ⟨cycle194, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle194_ok : OrbitValid cycle194 := checkedCycle194.property

private def cycle195 : Orbit := (580103632733625, 199675756007236, [
  (25623659,164664210249293,1), (146870939,380131273836068,0), (151559100,448291598607361,1), (177182759,579023947916168,1),
  (197390639,131515431235943,0), (249230520,376469244078436,1), (272608859,367240081997543,1), (342785520,529935813584686,1),
  (350269920,542213139145186,1), (353637900,199675756007236,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle195 : {o : Orbit // OrbitValid o} :=
  ⟨cycle195, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle195_ok : OrbitValid cycle195 := checkedCycle195.property

private def cycle196 : Orbit := (580103632733625, 248004628894531, [
  (15173039,555484689158153,1), (168399000,524244454005781,1), (221742479,492870328799603,0), (249978960,542046576068506,0),
  (318291239,223996899024653,0), (322781879,575742276332978,0), (334178460,100062855890506,0), (353637900,248004628894531,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle196 : {o : Orbit // OrbitValid o} :=
  ⟨cycle196, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle196_ok : OrbitValid cycle196 := checkedCycle196.property

private def cycle197 : Orbit := (580103632733625, 314498721184156, [
  (93146879,295680951664853,1), (139175939,275423364490028,1), (165779460,470420755802506,1), (189695639,26807521889903,0),
  (249978960,28437035624506,1), (353637900,314498721184156,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle197 : {o : Orbit // OrbitValid o} :=
  ⟨cycle197, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle197_ok : OrbitValid cycle197 := checkedCycle197.property

private def cycle198 : Orbit := (580103632733625, 411897219731506, [
  (163228079,71682845257778,0), (353637900,411897219731506,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle198 : {o : Orbit // OrbitValid o} :=
  ⟨cycle198, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle198_ok : OrbitValid cycle198 := checkedCycle198.property

private def cycle199 : Orbit := (1826252177124375, 283413545411012, [
  (15040080,1285740250515737,0), (15717240,867814242090812,0), (20557919,1198580423488456,0), (26266680,1181382983251487,1),
  (30686040,1337421944779937,0), (34428240,85134737608937,1), (39268919,1720366759809706,0), (57979919,415900919006581,1),
  (63688680,1442276151412112,0), (65998919,1161309970894081,1), (68108040,1598315112940562,0), (76690919,937687255327831,1),
  (82328400,126877644514637,0), (82399680,659596646930237,1), (84709919,1683096307215331,1), (103420919,378630466412206,1),
  (119750400,387770812675262,0), (122131919,900416802733456,0), (124241040,1076528776619312,0), (130977000,283413545411012,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle199 : {o : Orbit // OrbitValid o} :=
  ⟨cycle199, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle199_ok : OrbitValid cycle199 := checkedCycle199.property

private def cycle200 : Orbit := (1826252177124375, 241876878163937, [
  (2993760,701048854126637,1), (15046679,1383164917957831,1), (21704760,1744621526769137,0), (23065679,302321792720956,1),
  (33757679,78699077154706,0), (40415760,961942022287262,0), (41776679,824108129042206,0), (45227160,395431142852762,0),
  (52468679,600485413475956,1), (55455840,138016550267612,0), (56133000,1546342718967062,1), (60487679,1345894465363456,0),
  (63938160,1439003815495262,0), (85393440,1077231955645862,0), (89890679,1644058086118456,1), (92877840,398909718428237,1),
  (97909679,563214960881581,1), (101360160,1699896983655887,1), (104104440,294552451163987,0), (108601679,339592245315331,1),
  (116620679,1085001297202831,0), (122744160,805406121390887,1), (122815440,1338125123806487,0), (127312679,861378581636581,1),
  (130299840,659802886588862,0), (130977000,241876878163937,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle200 : {o : Orbit // OrbitValid o} :=
  ⟨cycle200, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle200_ok : OrbitValid cycle200 := checkedCycle200.property

private def cycle201 : Orbit := (1826252177124375, 1794945967660862, [
  (23130360,1168305424707437,0), (26610239,1089273404417206,1), (29866320,375190193499137,1), (34629239,8430279180331,1),
  (45904320,1530574223924762,1), (48577320,1418762866141637,1), (53340239,530216615501581,1), (56133000,1273159631339612,1),
  (64032239,306593899935331,1), (72099720,69572482225262,0), (79263360,646519088386187,0), (82328400,1638410066764487,1),
  (85999320,1679656034302262,0), (90762239,1573789288144081,0), (90810720,1113145154867762,1), (93483720,1001333797084637,0),
  (97974360,1690091761028687,1), (101454239,1350166572577831,1), (109473239,269323447340956,0), (112266000,751373295018362,1),
  (120165239,45700731774706,0), (128184239,791109783662206,1), (128232720,1374038323028387,0), (130977000,1794945967660862,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle201 : {o : Orbit // OrbitValid o} :=
  ⟨cycle201, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle201_ok : OrbitValid cycle201 := checkedCycle201.property

private def cycle202 : Orbit := (1826252177124375, 79678225497887, [
  (2332919,488968683776581,0), (2673000,1794119044839137,1), (13024919,265345968210331,0), (17713080,970193572819487,1),
  (18390240,552267564394562,1), (21043919,1010755020097831,0), (21384000,1011439540357262,1), (26195400,444928660922762,1),
  (31735919,787132304531581,1), (39754919,1532541356419081,1), (44906400,1488501333565262,1), (47650680,83156801073362,1),
  (50446919,1308918640852831,1), (58465919,228075515615956,1), (58806000,1272332708517887,1), (66290400,594010471300262,1),
  (66361680,1126729473715862,0), (69157919,4452800049706,0), (73846080,448407236498237,0), (77176919,749861851937206,0),
  (87868919,526239136370956,0), (89492040,500088930762437,0), (95887919,1271648188258456,0), (101039400,966714997244012,0),
  (103712400,854903639460887,0), (103783680,1387622641876487,1), (106579919,1048025472692206,1), (111945240,291374396233937,1),
  (114598919,1793434524579706,0), (114939000,750546372196637,1), (119750400,184035492762137,1), (125290919,1569811809013456,0),
  (130977000,79678225497887,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle202 : {o : Orbit // OrbitValid o} :=
  ⟨cycle202, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle202_ok : OrbitValid cycle202 := checkedCycle202.property

private def cycle203 : Orbit := (1826252177124375, 78205085079137, [
  (6949919,366403400936581,0), (14968919,1111812452824081,0), (18711000,1121777757721637,0), (23522400,555266878287137,1),
  (25660919,888189737257831,1), (26195400,443455520504012,0), (26266680,976174522919612,0), (33679919,1633598789145331,0),
  (33751080,297852285701987,0), (34749000,450909611022887,1), (37422000,339098253239762,1), (44371919,1409976073579081,1),
  (44906400,1487028193146512,1), (49397040,349533979966187,0), (52390919,329132948342206,1), (56133000,1382670925882262,0),
  (60944400,816160046447762,1), (63082919,105510232775956,0), (63617400,704348688664637,1), (63688680,1237067691080237,1),
  (68108040,1393106652608687,1), (71101919,850919284663456,0), (71173080,558745453862612,1), (72171000,711802779183512,0),
  (81793919,627296569097206,0), (90882000,1755375451826012,1), (93555000,1643564094042887,1), (100504919,1149082905418456,0),
  (108523919,68239780181581,1), (108595080,819638622023237,0), (109272240,401712613598312,1), (109593000,972695947344137,1),
  (119750400,182562352343387,1), (127234919,590026116502831,1), (130977000,78205085079137,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle203 : {o : Orbit // OrbitValid o} :=
  ⟨cycle203, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle203_ok : OrbitValid cycle203 := checkedCycle203.property

private def cycle204 : Orbit := (1826252177124375, 1131801005130812, [
  (320760,1702784338876637,0), (2993760,1590972981093512,0), (8242679,530363929543456,0), (10549440,1445369746291487,0),
  (16261679,1275772981430956,1), (18033840,767047509073862,1), (26953679,1052150265864706,1), (29260440,662690241809612,1),
  (37742760,137425329912887,0), (40415760,25613972129762,1), (45227160,1285355269819637,0), (45664679,1573936602185956,1),
  (47900160,1173543912036512,0), (47971440,1706262914452112,1), (53683679,493093476949081,0), (55455840,1027940677234487,1),
  (56133000,610014668809562,0), (64375679,269470761382831,1), (66682440,923583409970237,0), (72394679,1014879813270331,1),
  (75164760,398318498073512,0), (83086679,791257097704081,1), (89812800,296942867016812,1), (101797679,1313043434025331,1),
  (104104440,1184476578130862,1), (108523800,1340515539659312,1), (111588840,506154340913237,0), (112586760,659211666234137,1),
  (115259760,547400308451012,1), (120508679,8577593222206,0), (128527679,753986645109706,1), (130299840,1549727013555737,0),
  (130977000,1131801005130812,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle204 : {o : Orbit // OrbitValid o} :=
  ⟨cycle204, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle204_ok : OrbitValid cycle204 := checkedCycle204.property

private def cycle205 : Orbit := (1826252177124375, 651993278182262, [
  (10157400,1688111860305887,1), (10228680,394578685597112,1), (14239919,237356300254081,0), (14648040,550617647125562,1),
  (21384000,1583754593041637,1), (24931919,13733584687831,1), (32950919,759142636575331,0), (40095000,801075088559762,0),
  (44906400,234564209125262,1), (47650680,655471853757737,0), (51661919,1280928972896581,0), (58806000,18395584077887,1),
  (62353919,1057306257330331,0), (66361680,1699044526400237,1), (70372919,1802715309217831,1), (70781040,28831310804312,1),
  (81064919,1579092593651581,0), (89083919,498249468414706,0), (96228000,279288752238512,1), (99775919,274626752848456,1),
  (101039400,1539030049928387,1), (103712400,1427218692145262,0), (107794919,1020035804735956,0), (118486919,796413089169706,1),
  (122494680,1177258190078987,0), (126505919,1541822141057206,0), (130656240,81009944436437,1), (130977000,651993278182262,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle205 : {o : Orbit // OrbitValid o} :=
  ⟨cycle205, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle205_ok : OrbitValid cycle205 := checkedCycle205.property

private def cycle206 : Orbit := (1826252177124375, 1048562678909762, [
  (4811400,482051799475262,0), (23522400,1525624472117762,1), (32464919,1083086214658456,0), (40483919,2243089421581,0),
  (42233400,742944967635887,1), (51175919,1604872550979706,0), (59194919,524029425742831,1), (63688680,381173107786487,0),
  (72171000,1682160373014137,0), (74844000,1570349015231012,1), (77905919,1045815762064081,1), (82328400,892026778013387,0),
  (88597919,822193046497831,1), (89884080,746423543211362,1), (93555000,787669510749137,0), (96616919,1567602098385331,1),
  (98366400,221158631314637,1), (105530040,798105237475562,0), (107308919,1343979382819081,0), (108595080,1789996215853862,0),
  (115327919,263136257582206,1), (117077400,1264731303957137,0), (126019919,39513542015956,1), (128304000,1160374036692887,0),
  (130977000,1048562678909762,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle206 : {o : Orbit // OrbitValid o} :=
  ⟨cycle206, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle206_ok : OrbitValid cycle206 := checkedCycle206.property

private def cycle207 : Orbit := (1826252177124375, 416644364882762, [
  (8553600,424098455401637,0), (11226600,312287097618512,1), (19877519,996465558035956,1), (26943840,896687794298312,0),
  (27264600,1467671128044137,1), (27896519,1741874609923456,1), (34749000,789348890826512,0), (38588519,1518251894357206,0),
  (41912640,1366295496987437,1), (45654840,114008289816437,0), (46607519,437408769120331,1), (65318519,959195105441581,1),
  (67359600,1616752938421637,0), (74915280,1471149703619612,0), (76010519,735572389875331,0), (84029519,1480981441762831,1),
  (86070600,834073433939762,1), (93555000,155751196722137,0), (93626280,688470199137737,0), (101110680,10147961920112,0),
  (102740519,176515600959706,1), (104781600,51393929457887,1), (116756640,61829656184312,0), (121451519,698301937280956,0),
  (128304000,528455722665887,1), (130977000,416644364882762,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle207 : {o : Orbit // OrbitValid o} :=
  ⟨cycle207, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle207_ok : OrbitValid cycle207 := checkedCycle207.property

private def cycle208 : Orbit := (1826252177124375, 314351458391987, [
  (3670920,355597425929762,1), (3816839,477772816594081,1), (22381920,1399170098572262,0), (29937600,1253566863770237,1),
  (30546839,1744968204802831,0), (38099160,157318618127687,0), (38419920,728301951873512,0), (41092920,616490594090387,0),
  (41238839,1521345489236581,0), (49257839,440502363999706,0), (57130920,1771874624516012,0), (74844000,836137794713237,0),
  (78660839,738665984754706,1), (86679839,1484075036642206,0), (94552920,206515615552262,0), (97225920,94704257769137,1),
  (97371839,1260452321075956,0), (104781600,1775353200091487,1), (105390839,179609195839081,0), (112266000,1097030962873862,1),
  (115936920,1138276930411637,1), (116082839,1782238657397206,1), (120748320,571766050977137,0), (123492600,992673695609612,1),
  (124101839,701395532160331,1), (130977000,314351458391987,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle208 : {o : Orbit // OrbitValid o} :=
  ⟨cycle208, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle208_ok : OrbitValid cycle208 := checkedCycle208.property

private def cycle209 : Orbit := (1826252177124375, 1357922166847262, [
  (6463919,1092219685254706,0), (17155919,868596969688456,1), (35866919,1390383306009706,0), (42233400,1052304455573387,0),
  (54577919,85917465206581,0), (62596919,831326517094081,0), (63688680,690532595723987,0), (72171000,165267683827262,0),
  (73288919,607703801527831,0), (81307919,1353112853415331,0), (82399680,1734105268366487,1), (93555000,1097028998686637,0),
  (110710919,1651276474170331,0), (112266000,314349494204762,1), (117077400,1574090791894637,0), (119821680,168746259402737,1),
  (130977000,1357922166847262,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle209 : {o : Orbit // OrbitValid o} :=
  ⟨cycle209, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle209_ok : OrbitValid cycle209 := checkedCycle209.property


private def arc210_0 : List Point := [
  (899100,376200715500728,1), (2187119,1005500644628539,0), (2211419,2421112330366789,0), (13982339,190948274046589,0),
  (31517100,2224168715503853,0), (39171600,1078264776949478,1), (50620259,800195939122639,1), (91854000,1884282291877103,1),
  (94551419,2797638355867414,1), (96547259,641330743258264,1), (99609059,2707342589406514,0), (102205919,17770392494914,1),
  (106822919,2262429110671789,1), (114477419,1500312913329289,1), (121621619,1781065747441039,0), (122472000,1462279555096478,1),
  (123371100,2597583815061353,1), (123866939,1530608306006839,0), (125169419,1136377905643039,0), (133384320,1243924558586828,0),
  (144108839,2242001679072214,0), (149007600,449181824951978,0), (149788559,1340398263784639,1), (152239619,2641995004754164,0),
  (157443059,956610522572764,0), (158193000,360413849530853,1), (161643600,2542990964248853,1), (162931619,2278059997067914,0),
  (170125920,6086259264203,1), (174726839,580741228847839,0), (184490460,749432799025028,1), (188811000,442849054257728,1),
  (196465500,1945244308617728,0), (209929320,2521943196107453,1), (211364759,1189988893923889,0), (211653000,1555260712115228,1),
  (216052920,1579998148188578,0), (234738000,2521198884689603,0), (241982759,1924808665860139,0), (249637259,910473497763889,0),
  (252699059,1463171519389639,0), (261035460,766356582776903,1), (274711619,2176317987323539,1), (277749119,1313404323211039,1),
  (278259419,2540506028540539,0), (283216500,224113698668978,0), (283317059,54130039919014,0), (284115600,981089502503228,1)
]

set_option maxRecDepth 4096 in
private def checkedArc210_0 : {xs : List Point // Path 2900518163668125 (0,2267524104580853,0) xs} :=
  ⟨arc210_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_0_ok : Path 2900518163668125 (0,2267524104580853,0) arc210_0 := checkedArc210_0.property

private def arc210_1 : List Point := [
  (285403619,1812382979637289,0), (287911260,1515503945115278,0), (295565760,369600006560903,1), (295852500,174061586558978,1),
  (298185419,864852129871789,1), (299307960,1468420644225653,0), (300712619,35931614198539,0), (302878559,2492307415928389,0),
  (308391419,1319974529478664,1), (309752100,1354877219931353,1), (312984119,1644583620409789,1), (314733600,2702948017129478,1),
  (327816839,1984869351745339,0), (331354919,420830276596789,0), (332401320,77275336723703,0), (337580460,1413827793413153,1),
  (357210000,580968966813353,0), (360660600,493575344747603,1), (367416000,1743432736780853,0), (369142920,857188803431078,0),
  (395072759,554528110466389,0), (395482500,1283033028262103,0), (398933100,1321748891573228,0), (405688500,1688839885968353,0),
  (410670000,1775815829397728,1), (413002919,2800714619683039,0), (415069920,2178881721601703,1), (416040419,1685581984816789,1),
  (418036259,2429792535875764,0), (418037760,1834326193860278,0), (430046939,2195003300394964,1), (431349419,35240104754914,0),
  (433755000,1228440177449603,1), (435966419,1523241910670539,0), (443620919,2400549023227414,1), (443961000,1508137549778978,0),
  (444860100,2012894382859478,0), (445687920,2135207440951703,1), (451275419,1638432825884914,1), (454873320,280906670254328,1),
  (456597000,953647496161478,0), (458929919,2767958909195539,0), (460052460,2752444495335653,1), (471277559,1111108290372139,1),
  (472027500,1047737841260228,1), (473252339,1881142935201589,1), (479682000,2802352066373978,0), (484420619,1670441567524789,0)
]

set_option maxRecDepth 4096 in
private def checkedArc210_1 : {xs : List Point // Path 2900518163668125 (284115600,981089502503228,1) xs} :=
  ⟨arc210_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_1_ok : Path 2900518163668125 (284115600,981089502503228,1) arc210_1 := checkedArc210_1.property

private def arc210_2 : List Point := [
  (484444919,59425604218039,0), (487215000,2423287040033978,1), (491614920,304163224700453,0), (496215839,603670226189089,1),
  (510300000,362597563563353,1), (540508259,2090225003822014,0), (562886820,2074524454337453,1), (566433000,2342316310193978,0),
  (568159920,2591057745236078,0), (571127760,1994283246740903,1), (577345320,2376180284438078,0), (578780759,2062928578415764,0),
  (581842559,471765348634639,1), (584439419,304382859260539,0), (594499500,1881916601675228,0), (598445939,813804174838714,0),
  (599238119,1714661776682914,1), (601159320,2272150574278703,0), (603855119,1815459243452914,1), (604705500,2539942430135228,1),
  (605604600,1909713894823853,0), (608813820,1378465606478078,0), (609400260,2444128337435903,1), (611509619,2314437899879164,0),
  (612360000,1646257462334603,0), (614547119,1451524235766664,1), (615057419,2678625941096164,0), (616713059,629053417697764,1),
  (622711919,655414889984914,0), (629856119,2071153092488539,0), (629880419,207918158428039,0), (633996839,2649264346133464,0),
  (636222600,1487711158043228,0), (639431820,199805957436203,1), (641651339,499943809645339,1), (642127619,653177449654789,1),
  (642978000,467597813292728,0), (645189419,1458094442034289,0), (647086320,693325328781203,1), (647959500,176245300591478,0),
  (650632500,961117184637728,1), (652359420,1209858619679828,0), (653890320,2519213553566828,1), (655614000,2561406952589603,0),
  (668152919,558950189152414,1), (669513600,841704422293853,1), (678699000,500717476118978,0), (693599760,1062929211879653,1)
]

set_option maxRecDepth 4096 in
private def checkedArc210_2 : {xs : List Point // Path 2900518163668125 (484420619,1670441567524789,0) xs} :=
  ⟨arc210_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_2_ok : Path 2900518163668125 (484420619,1670441567524789,0) arc210_2 := checkedArc210_2.property

private def arc210_3 : List Point := [
  (693886500,2380704616400228,0), (704996460,2403050250135653,0), (708907259,709025878265764,1), (716971500,698343596060228,1),
  (727278059,872476873598389,0), (731872260,2899978641720278,0), (739813500,1180207827033353,0), (755244000,1526517142885853,0),
  (759982619,591140906961664,1), (762148559,1912531340299639,0), (765550559,2736822728845264,1), (767176920,2811612862518578,1),
  (767637119,333462651126664,0), (770144760,1584290937139028,0), (776362320,1083421577198078,1), (781541460,780550723988153,1),
  (782946119,70325110210414,0), (790600619,569303766636664,0), (790624919,2741572364636164,1), (795217619,2057305572552289,0),
  (798255119,689953966932289,0), (800176320,1105501352415578,0), (800421059,371921090370889,1), (805933919,2478434823719914,1),
  (810050339,2019262847757214,0), (813588419,76895316478039,1), (814634820,902719241008703,1), (816358500,314365213147103,1),
  (837912600,979824334849478,0), (842894100,1066800278278853,1), (849649500,1055562816543353,1), (851376420,1430413736962328,1),
  (854344260,203091811582778,0), (859030920,32290827654203,0), (884375820,2624820390527453,0), (887922000,2892612246383978,1),
  (895236419,2078451203433664,1), (896971439,1231439483554339,0), (898834320,2422038279120578,1), (900269759,2211967061133889,1),
  (910545419,806437779502414,0), (919439100,1714271488915103,1), (921237419,442502771816164,1), (922112100,2499143372961353,0),
  (922648320,1309132685946203,0), (922893059,789010470578389,1), (925854419,2056614063108664,1), (927093600,2586119316390728,0)
]

set_option maxRecDepth 4096 in
private def checkedArc210_3 : {xs : List Point // Path 2900518163668125 (693599760,1062929211879653,1) xs} :=
  ⟨arc210_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_3_ok : Path 2900518163668125 (693599760,1062929211879653,1) arc210_3 := checkedArc210_3.property

private def arc210_4 : List Point := [
  (927921420,2077884947598578,1), (928891919,1193700398996164,1), (929452320,1243378630078703,1), (931176000,1790009970608978,0),
  (933508919,2177264263404289,0), (936036119,1852781689238539,1), (936546419,1692679055422414,1), (941163419,280162697669914,0),
  (942285960,2821231487359403,0), (959023919,1360373239079914,0), (960384600,2318441036771978,0), (960920820,1885087262018078,1),
  (961165559,887823530549014,1), (961915500,2114482146136478,0), (965366100,387665214171353,0), (972121500,1511413120827728,0),
  (974332919,1097235698163664,1), (975379320,1934524121364953,0), (981987419,1596214354589914,1), (986103839,1137042378627214,0),
  (988212960,2755720066384403,0), (989641919,1716864554885539,1), (992533500,1692479409355853,1), (1015375500,408810845052728,1),
  (1045705259,847145790821389,1), (1053361260,2441398694895278,0), (1053648000,2245860274893353,1), (1056421559,889946585858389,0),
  (1063635419,697252077877414,0), (1071730559,2014013384087764,1), (1073024939,979766441308714,0), (1080679439,595978700096839,0),
  (1083637559,2061569823017764,1), (1086088619,1093195827203539,1), (1087039559,2129204299302139,0), (1088333939,842738385769339,1),
  (1089636419,1961821809928039,1), (1090196820,2149074025058078,0), (1091047320,1447252598501828,0), (1096320420,2216004860154203,1),
  (1104435119,471582563682289,0), (1104945419,311479929866164,0), (1106601059,1036316084759014,0), (1108575839,2815226612603464,0),
  (1110684960,58833236246903,1), (1112089619,2357765559254164,1), (1113474600,208427352868853,1), (1114255559,1787513711939014,0)
]

set_option maxRecDepth 4096 in
private def checkedArc210_4 : {xs : List Point // Path 2900518163668125 (927093600,2586119316390728,0) xs} :=
  ⟨arc210_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_4_ok : Path 2900518163668125 (927093600,2586119316390728,0) arc210_4 := checkedArc210_4.property

private def arc210_5 : List Point := [
  (1116706619,1071358686878539,0), (1121129100,449727753460103,0), (1131539339,2420520301229089,1), (1156728600,493029416239478,0),
  (1171138500,1731968238110228,0), (1172865420,1350162246267953,0), (1174396320,767874899501828,0), (1175831759,2015432798208889,0),
  (1191140759,365090918147014,1), (1202655600,1184174907525728,0), (1217166059,1910286967544014,0), (1221758759,1604348631590764,1),
  (1222047000,2383980187448978,0), (1232034419,2216571115989289,0), (1239688919,1958892860154289,0), (1242216119,1256081829857914,0),
  (1242726419,1852636108303039,0), (1244382059,1064158438673389,1), (1247343419,944557692058039,0), (1248582600,2505867825696353,1),
  (1249078439,2115297738208714,0), (1249410420,2375961913034828,0), (1250380919,1594957852468039,0), (1250941320,28141770992453,1),
  (1251791820,82977256697453,0), (1252665000,2466415392175853,0), (1254997919,1695755319238039,0), (1257064920,2869481284379828,0),
  (1258595820,2287193937613703,1), (1274219100,2249108116240103,1), (1275750000,1919039740227728,0), (1276974839,1434027487047214,0),
  (1281873600,346547265424478,1), (1282654559,406314586382764,1), (1283404500,2790887567703353,1), (1285105619,2590677724990414,0),
  (1290064320,785041318146203,1), (1302047460,542525894445653,0), (1321677000,592433465483978,1), (1328336820,730448467333703,1),
  (1336577760,1659083142752153,0), (1359539759,1884409956258889,0), (1359949500,537840614671478,0), (1363400100,1080994419490103,0),
  (1371550439,1649620720778089,1), (1375137000,1787280328068353,1), (1377910559,2678408378475889,0), (1385565059,529087841987764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc210_5 : {xs : List Point // Path 2900518163668125 (1114255559,1787513711939014,0) xs} :=
  ⟨arc210_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_5_ok : Path 2900518163668125 (1114255559,1787513711939014,0) arc210_5 := checkedArc210_5.property

private def arc210_6 : List Point := [
  (1394513939,750476467896214,0), (1401672600,17525685662603,1), (1402168439,2888878434221839,0), (1402960619,636998901644164,0),
  (1404881820,2765124017115578,1), (1407577619,1368343795298539,1), (1409822939,1117886353864339,1), (1410154920,381139144346078,1),
  (1410615119,2775400867969789,1), (1411685820,1690494078233078,1), (1413122760,2684882809519028,1), (1413409500,1732687477255853,1),
  (1418779919,213758726911789,1), (1425924119,620621046400414,0), (1432173960,861348143190653,0), (1433602919,2282992417811164,0),
  (1434963600,884832774435728,1), (1438195619,2859820479496039,1), (1441233119,609702476237914,0), (1441257419,512000337453664,1),
  (1442618100,2387228028795728,0), (1443154320,62231973388703,0), (1443399059,1174435997314639,1), (1444149000,2057159652783353,1),
  (1454355000,2336857025112728,1), (1460682839,2816318469619714,0), (1473236100,1586896835884478,0), (1475991839,1544305045688464,1),
  (1502008920,1132882700034203,1), (1531000559,2569222676850889,1), (1538554500,955657899556478,0), (1543247759,1627277628932014,1),
  (1546309559,1297209252919639,1), (1546991460,193131649245653,0), (1548906419,1760374190429914,0), (1555258439,1392488393451214,1),
  (1558966500,1388943158838353,1), (1561177919,2107931342872414,1), (1562417100,797111595265103,0), (1563705119,1279010827199164,1),
  (1569273059,2668035736821514,0), (1573525559,72752267918389,1), (1579014119,1394201742413539,1), (1591285619,2750634777871039,1),
  (1595708100,151104859515728,0), (1598940119,2492956522036039,1), (1600689600,238080802945103,1), (1602001919,901793292254914,1)
]

set_option maxRecDepth 4096 in
private def checkedArc210_6 : {xs : List Point // Path 2900518163668125 (1385565059,529087841987764,1) xs} :=
  ⟨arc210_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_6_ok : Path 2900518163668125 (1385565059,529087841987764,1) arc210_6 := checkedArc210_6.property

private def arc210_7 : List Point := [
  (1603898820,2859569649021203,0), (1607445000,226843341209603,0), (1617310919,1647531634353664,1), (1624965419,1894291320026164,0),
  (1629081839,1435119344063464,0), (1631190960,1712450687357528,1), (1632619919,1636613064191164,0), (1638962100,940144864393853,0),
  (1641635100,1725016748440103,1), (1653372000,1296317288626478,1), (1658065259,1797607323467014,0), (1658066760,2209379078942153,1),
  (1661808960,407681552938778,0), (1662753420,2038578095013578,0), (1681028759,772353585208264,1), (1684889100,1757399841056978,1),
  (1688683259,1523551212388264,1), (1696626000,1202590895866478,0), (1698958919,2766321123671164,1), (1699299000,1987462779912728,1),
  (1699399559,1188023551294639,1), (1707735960,89951161210028,0), (1714708559,2816528291031514,0), (1717305419,379175064873664,0),
  (1718180100,1489721561438228,0), (1731643920,2823077361189203,0), (1734025320,2547844470881828,0), (1734270059,2354187503372764,1),
  (1736721119,376937624543539,1), (1737231419,973491902988664,0), (1740829320,212119678230578,0), (1742553000,2524283814037103,0),
  (1755091919,2305921415152414,0), (1762722119,758740958956039,0), (1762746419,282710364041164,1), (1768189500,2267524104580853,0)
]

set_option maxRecDepth 4096 in
private def checkedArc210_7 : {xs : List Point // Path 2900518163668125 (1602001919,901793292254914,1) xs} :=
  ⟨arc210_7, checkPathQM_sound (by decide +kernel)⟩

private lemma arc210_7_ok : Path 2900518163668125 (1602001919,901793292254914,1) arc210_7 := checkedArc210_7.property

private def cycle210 : Orbit := (2900518163668125, 2267524104580853, (arc210_0 ++ (arc210_1 ++ (arc210_2 ++ (arc210_3 ++ (arc210_4 ++ (arc210_5 ++ (arc210_6 ++ arc210_7))))))))

set_option maxRecDepth 4096 in
private lemma cycle210_ok : OrbitValid cycle210 :=
  ⟨by decide, by decide, (joinPath arc210_0_ok (joinPath arc210_1_ok (joinPath arc210_2_ok (joinPath arc210_3_ok (joinPath arc210_4_ok (joinPath arc210_5_ok (joinPath arc210_6_ok arc210_7_ok rfl) rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc211_0 : List Point := [
  (39898980,1142207690907728,0), (249366719,2379303672612589,0), (392931000,826621960547828,1), (451540980,1940233852340228,1),
  (458929919,596022134949964,1), (616102319,1433949604454089,0), (618211440,2455209196148153,1), (762286140,1574311087182278,1),
  (830768400,937117890592328,0)
]

set_option maxRecDepth 4096 in
private def checkedArc211_0 : {xs : List Point // Path 2900518163668125 (0,2438020940363453,0) xs} :=
  ⟨arc211_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc211_0_ok : Path 2900518163668125 (0,2438020940363453,0) arc211_0 := checkedArc211_0.property

private def arc211_1 : List Point := [
  (881893980,2247166991352728,0), (1035228719,767904692796964,0), (1057777380,531410744272853,0), (1183283640,2126790737404778,0),
  (1291807440,2178969371036903,1), (1401964319,2723068788306589,0), (1544405940,1350249895703153,0), (1637722919,2529700910728714,1),
  (1672763400,2042077191037328,0)
]

set_option maxRecDepth 4096 in
private def checkedArc211_1 : {xs : List Point // Path 2900518163668125 (830768400,937117890592328,0) xs} :=
  ⟨arc211_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc211_1_ok : Path 2900518163668125 (830768400,937117890592328,0) arc211_1 := checkedArc211_1.property

private def arc211_2 : List Point := [
  (1768189500,2438020940363453,1)
]

set_option maxRecDepth 4096 in
private def checkedArc211_2 : {xs : List Point // Path 2900518163668125 (1672763400,2042077191037328,0) xs} :=
  ⟨arc211_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc211_2_ok : Path 2900518163668125 (1672763400,2042077191037328,0) arc211_2 := checkedArc211_2.property

private def cycle211 : Orbit := (2900518163668125, 2438020940363453, (arc211_0 ++ (arc211_1 ++ arc211_2)))

set_option maxRecDepth 4096 in
private lemma cycle211_ok : OrbitValid cycle211 :=
  ⟨by decide, by decide, (joinPath arc211_0_ok (joinPath arc211_1_ok arc211_2_ok rfl) rfl), by decide +kernel⟩


private def arc212_0 : List Point := [
  (142816079,561543716725714,1), (509551679,2516707812235339,1), (548844779,2001060138694339,0), (624804840,430316916312728,1),
  (673596000,1138660137698528,1), (742078260,501466941108578,0), (745310279,2323339934657464,1), (793203840,1811516041868978,0)
]

set_option maxRecDepth 4096 in
private def checkedArc212_0 : {xs : List Point // Path 2900518163668125 (0,1414899962809778,0) xs} :=
  ⟨arc212_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc212_0_ok : Path 2900518163668125 (0,1414899962809778,0) arc212_0 := checkedArc212_0.property

private def arc212_1 : List Point := [
  (869045760,2141366855261078,0), (969087240,95759794789103,1), (1125143579,2172942696541339,0), (1221685740,2167558483123478,0),
  (1289045340,399623602411478,1), (1290043260,2693846505483578,0), (1334706779,389661158878714,1), (1426900860,2831089466213453,0),
  (1474284240,1338839007789728,0), (1542641760,1865127030149828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc212_1 : {xs : List Point // Path 2900518163668125 (793203840,1811516041868978,0) xs} :=
  ⟨arc212_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc212_1_ok : Path 2900518163668125 (793203840,1811516041868978,0) arc212_1 := checkedArc212_1.property

private def arc212_2 : List Point := [
  (1651432860,2739009524509703,1), (1679499360,2002369990879703,1), (1768189500,1414899962809778,0)
]

set_option maxRecDepth 4096 in
private def checkedArc212_2 : {xs : List Point // Path 2900518163668125 (1542641760,1865127030149828,1) xs} :=
  ⟨arc212_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc212_2_ok : Path 2900518163668125 (1542641760,1865127030149828,1) arc212_2 := checkedArc212_2.property

private def cycle212 : Orbit := (2900518163668125, 1414899962809778, (arc212_0 ++ (arc212_1 ++ arc212_2)))

set_option maxRecDepth 4096 in
private lemma cycle212_ok : OrbitValid cycle212 :=
  ⟨by decide, by decide, (joinPath arc212_0_ok (joinPath arc212_1_ok arc212_2_ok rfl) rfl), by decide +kernel⟩


private def arc213_0 : List Point := [
  (93969839,2419896490127839,0), (157314960,481131710768153,1), (175883400,905371772338478,0), (411642000,518636017182728,1),
  (508066020,308284505912828,0), (513096239,1753851578470714,0), (665238420,1984139444921078,0), (673596000,2344888194307103,1),
  (830910960,204891885656903,1)
]

set_option maxRecDepth 4096 in
private def checkedArc213_0 : {xs : List Point // Path 2900518163668125 (0,2621128019418353,0) xs} :=
  ⟨arc213_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc213_0_ok : Path 2900518163668125 (0,2621128019418353,0) arc213_0 := checkedArc213_0.property

private def arc213_1 : List Point := [
  (919124939,292849836771214,1), (1026628020,2029302463947203,1), (1054694520,1292662930317203,0), (1085238000,242396192071478,0),
  (1086235920,2536619095143578,1), (1115590439,615129632734339,0), (1223093520,2673862055873453,0), (1251908460,757371535879403,0),
  (1338834420,1707899619809828,1), (1495423739,464732394618214,1), (1508521439,1259689224660589,0), (1632864420,620479355879828,0)
]

set_option maxRecDepth 4096 in
private def checkedArc213_1 : {xs : List Point // Path 2900518163668125 (830910960,204891885656903,1) xs} :=
  ⟨arc213_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc213_1_ok : Path 2900518163668125 (830910960,204891885656903,1) arc213_1 := checkedArc213_1.property

private def arc213_2 : List Point := [
  (1700224020,1753062638835953,0), (1704986939,1581969020623714,1), (1768189500,2621128019418353,1)
]

set_option maxRecDepth 4096 in
private def checkedArc213_2 : {xs : List Point // Path 2900518163668125 (1632864420,620479355879828,0) xs} :=
  ⟨arc213_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc213_2_ok : Path 2900518163668125 (1632864420,620479355879828,0) arc213_2 := checkedArc213_2.property

private def cycle213 : Orbit := (2900518163668125, 2621128019418353, (arc213_0 ++ (arc213_1 ++ arc213_2)))

set_option maxRecDepth 4096 in
private lemma cycle213_ok : OrbitValid cycle213 :=
  ⟨by decide, by decide, (joinPath arc213_0_ok (joinPath arc213_1_ok arc213_2_ok rfl) rfl), by decide +kernel⟩


private def arc214_0 : List Point := [
  (30204900,688174490887328,1), (125290919,466091150016214,1), (157172400,2328074405039828,0), (505124219,315693911900089,1),
  (509812380,2354266032902228,1), (518221919,1110650741942464,1), (518562000,2373237424065953,1), (546628500,1636597890435953,0),
  (577171980,586331152190228,1), (578169900,2880554055262328,1), (714687419,1432930537905589,1), (829770480,2658129840524603,0)
]

set_option maxRecDepth 4096 in
private def checkedArc214_0 : {xs : List Point // Path 2900518163668125 (0,652219466031578,0) xs} :=
  ⟨arc214_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc214_0_ok : Path 2900518163668125 (0,652219466031578,0) arc214_0 := checkedArc214_0.property

private def arc214_1 : List Point := [
  (871859819,2270858007409714,1), (939559500,25198910620328,1), (956399400,2483733354110453,1), (967626000,2189077540658453,0),
  (996440940,272587020664403,1), (1007524980,893264291202728,1), (1015009380,696827082234728,1), (1056316140,1601607512588528,1),
  (1083366900,1223115104594828,0), (1251765900,2604314230151078,1), (1290986219,1604813095752589,0), (1308914640,772888037254778,1),
  (1613155500,2649477249177203,1), (1657721819,659459027594089,1)
]

set_option maxRecDepth 4096 in
private def checkedArc214_1 : {xs : List Point // Path 2900518163668125 (829770480,2658129840524603,0) xs} :=
  ⟨arc214_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc214_1_ok : Path 2900518163668125 (829770480,2658129840524603,0) arc214_1 := checkedArc214_1.property

private def arc214_2 : List Point := [
  (1697014919,143811354053089,0), (1768189500,652219466031578,1)
]

set_option maxRecDepth 4096 in
private def checkedArc214_2 : {xs : List Point // Path 2900518163668125 (1657721819,659459027594089,1) xs} :=
  ⟨arc214_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc214_2_ok : Path 2900518163668125 (1657721819,659459027594089,1) arc214_2 := checkedArc214_2.property

private def cycle214 : Orbit := (2900518163668125, 652219466031578, (arc214_0 ++ (arc214_1 ++ arc214_2)))

set_option maxRecDepth 4096 in
private lemma cycle214_ok : OrbitValid cycle214 :=
  ⟨by decide, by decide, (joinPath arc214_0_ok (joinPath arc214_1_ok arc214_2_ok rfl) rfl), by decide +kernel⟩


private def arc215_0 : List Point := [
  (28814940,225637168965653,0), (30543480,1091860950713978,1), (39898980,846314439503978,0), (157172400,917464464299828,0),
  (197213940,1606836294521903,0), (215782380,2031076356092228,0), (224532000,2050047747255953,1), (310602719,2654451640707589,0),
  (323700419,548890307081839,0), (409770900,88744988966078,1), (509687640,2107137311112278,0), (520165919,871170103044964,0),
  (547965000,1433989089666578,0), (578169900,1469944114522328,0), (645529500,2602527397478453,0), (677338319,1709097572549089,0),
  (800563500,605269614332828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc215_0 : {xs : List Point // Path 2900518163668125 (0,2142127688959703,0) xs} :=
  ⟨arc215_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc215_0_ok : Path 2900518163668125 (0,2142127688959703,0) arc215_0 := checkedArc215_0.property

private def arc215_1 : List Point := [
  (889378380,1754836530980978,0), (968962500,1986468739889078,0), (1066527000,254488884032828,1), (1083366900,2713023327522953,0),
  (1096464719,1043052660891964,0), (1141976880,926117055647228,1), (1319125500,2326287572367203,1), (1378733400,2833604203563578,0),
  (1463200319,97698592733464,1), (1474159500,329029789221578,1), (1502493419,2482569082860589,1), (1631331900,2004884728229828,0)
]

set_option maxRecDepth 4096 in
private def checkedArc215_1 : {xs : List Point // Path 2900518163668125 (800563500,605269614332828,1) xs} :=
  ⟨arc215_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc215_1_ok : Path 2900518163668125 (800563500,605269614332828,1) arc215_1 := checkedArc215_1.property

private def arc215_2 : List Point := [
  (1698958919,2804848878823714,0), (1768189500,2142127688959703,0)
]

set_option maxRecDepth 4096 in
private def checkedArc215_2 : {xs : List Point // Path 2900518163668125 (1631331900,2004884728229828,0) xs} :=
  ⟨arc215_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc215_2_ok : Path 2900518163668125 (1631331900,2004884728229828,0) arc215_2 := checkedArc215_2.property

private def cycle215 : Orbit := (2900518163668125, 2142127688959703, (arc215_0 ++ (arc215_1 ++ arc215_2)))

set_option maxRecDepth 4096 in
private lemma cycle215_ok : OrbitValid cycle215 :=
  ⟨by decide, by decide, (joinPath arc215_0_ok (joinPath arc215_1_ok arc215_2_ok rfl) rfl), by decide +kernel⟩


private def arc216_0 : List Point := [
  (108523800,2328007853755028,0), (127092240,2752247915325353,0), (173434079,446898730019464,1), (194451840,984313034613353,0),
  (206676360,83361960565328,1), (304240860,1251900268377203,0), (379690740,1923528439991603,0), (459274860,2155160648899703,0),
  (540169679,2402062825529089,0), (579462779,1886415151988089,1), (615449340,1536792684835853,0), (673596000,1999589395011653,1),
  (775928279,2208694947951214,1)
]

set_option maxRecDepth 4096 in
private def checkedArc216_0 : {xs : List Point // Path 2900518163668125 (0,2275829220122903,0) xs} :=
  ⟨arc216_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc216_0_ok : Path 2900518163668125 (0,2275829220122903,0) arc216_0 := checkedArc216_0.property

private def arc216_1 : List Point := [
  (869045760,101777948906078,1), (880272360,2707640299122203,0), (1005903360,239020909635953,0), (1036446840,2089272335058353,1),
  (1132870860,1878920823788453,1), (1155761579,2058297709835089,1), (1168859279,2853254539877464,0), (1298400840,1015006348514603,1),
  (1365324779,275016172172464,0), (1415674260,1086156373310453,1), (1426900860,791500559858453,0), (1474284240,2199768265102853,0),
  (1522497179,1112943641676589,0)
]

set_option maxRecDepth 4096 in
private def checkedArc216_1 : {xs : List Point // Path 2900518163668125 (775928279,2208694947951214,1) xs} :=
  ⟨arc216_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc216_1_ok : Path 2900518163668125 (775928279,2208694947951214,1) arc216_1 := checkedArc216_1.property

private def arc216_2 : List Point := [
  (1642683240,680449226990978,1), (1708314300,946808728198778,1), (1710042840,1813032509947103,1), (1719398340,1567485998737103,0),
  (1768189500,2275829220122903,1)
]

set_option maxRecDepth 4096 in
private def checkedArc216_2 : {xs : List Point // Path 2900518163668125 (1522497179,1112943641676589,0) xs} :=
  ⟨arc216_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc216_2_ok : Path 2900518163668125 (1522497179,1112943641676589,0) arc216_2 := checkedArc216_2.property

private def cycle216 : Orbit := (2900518163668125, 2275829220122903, (arc216_0 ++ (arc216_1 ++ arc216_2)))

set_option maxRecDepth 4096 in
private lemma cycle216_ok : OrbitValid cycle216 :=
  ⟨by decide, by decide, (joinPath arc216_0_ok (joinPath arc216_1_ok arc216_2_ok rfl) rfl), by decide +kernel⟩


private def arc217_0 : List Point := [
  (30204900,918556321316078,1), (155908919,603665134063714,0), (282803400,89836845982328,0), (294030000,2695699196198453,0),
  (535742219,453267895947589,0), (548839919,1248224725989964,1), (575443440,2851007364538778,1), (577171980,816712982618978,0),
  (745305419,1570504521953089,0), (771160500,1774899779160953,0)
]

set_option maxRecDepth 4096 in
private def checkedArc217_0 : {xs : List Point // Path 2900518163668125 (0,882601296460328,0) xs} :=
  ⟨arc217_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc217_0_ok : Path 2900518163668125 (0,882601296460328,0) arc217_0 := checkedArc217_0.property

private def arc217_1 : List Point := [
  (887917140,450790217461028,0), (902477819,2408431991457214,0), (967626000,2419459371087203,1), (1007524980,1123646121631478,0),
  (1220224500,1590739895753453,0), (1250767980,540473157507728,0), (1251765900,2834696060579828,0), (1321604219,1742387079800089,1),
  (1388623500,71420857641578,1)
]

set_option maxRecDepth 4096 in
private def checkedArc217_1 : {xs : List Point // Path 2900518163668125 (771160500,1774899779160953,0) xs} :=
  ⟨arc217_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc217_1_ok : Path 2900518163668125 (771160500,1774899779160953,0) arc217_1 := checkedArc217_1.property

private def arc217_2 : List Point := [
  (1670036940,226729025981903,1), (1671765480,1092952807730228,0), (1688339819,797033011641589,1), (1727632919,281385338100589,1),
  (1756962900,1177257109912328,0), (1768189500,882601296460328,0)
]

set_option maxRecDepth 4096 in
private def checkedArc217_2 : {xs : List Point // Path 2900518163668125 (1388623500,71420857641578,1) xs} :=
  ⟨arc217_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc217_2_ok : Path 2900518163668125 (1388623500,71420857641578,1) arc217_2 := checkedArc217_2.property

private def cycle217 : Orbit := (2900518163668125, 882601296460328, (arc217_0 ++ (arc217_1 ++ arc217_2)))

set_option maxRecDepth 4096 in
private lemma cycle217_ok : OrbitValid cycle217 :=
  ⟨by decide, by decide, (joinPath arc217_0_ok (joinPath arc217_1_ok arc217_2_ok rfl) rfl), by decide +kernel⟩


private def arc218_0 : List Point := [
  (155034000,1810133831764703,1), (312206400,585470607104828,1), (405348419,453352818159964,0), (437837400,1017369381286703,1),
  (477878940,1706741211508778,1), (488962980,2327418482047103,1), (564804900,2657269295439203,1), (601813919,775632614123089,0),
  (733203900,1137950257327328,1), (828630000,1533894006653453,0)
]

set_option maxRecDepth 4096 in
private def checkedArc218_0 : {xs : List Point // Path 2900518163668125 (0,906873451242203,0) xs} :=
  ⟨arc218_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc218_0_ok : Path 2900518163668125 (0,906873451242203,0) arc218_0 := checkedArc218_0.property

private def arc218_1 : List Point := [
  (926194500,2702432314465328,0), (981647219,625235376006964,0), (985802400,309230781993578,1), (994744919,1420192206049339,1),
  (1094593500,1183113276353453,0), (1122660000,446473742723453,0), (1170043380,1854741447967853,1), (1191210419,1742472002012464,1),
  (1348382819,2580399471516589,0), (1406799900,861710432216078,1), (1591040880,2407221098190353,0)
]

set_option maxRecDepth 4096 in
private def checkedArc218_1 : {xs : List Point // Path 2900518163668125 (828630000,1533894006653453,0) xs} :=
  ⟨arc218_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc218_1_ok : Path 2900518163668125 (828630000,1533894006653453,0) arc218_1 := checkedArc218_1.property

private def arc218_2 : List Point := [
  (1767509219,1914354559859464,0), (1768189500,906873451242203,1)
]

set_option maxRecDepth 4096 in
private def checkedArc218_2 : {xs : List Point // Path 2900518163668125 (1591040880,2407221098190353,0) xs} :=
  ⟨arc218_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc218_2_ok : Path 2900518163668125 (1591040880,2407221098190353,0) arc218_2 := checkedArc218_2.property

private def cycle218 : Orbit := (2900518163668125, 906873451242203, (arc218_0 ++ (arc218_1 ++ arc218_2)))

set_option maxRecDepth 4096 in
private lemma cycle218_ok : OrbitValid cycle218 :=
  ⟨by decide, by decide, (joinPath arc218_0_ok (joinPath arc218_1_ok arc218_2_ok rfl) rfl), by decide +kernel⟩


private def arc219_0 : List Point := [
  (5443319,1513097106387589,1), (95426100,1979440993538453,1), (125969580,929174255292728,1), (372178919,567743038229089,1),
  (411472019,52095364688089,0), (607937519,374375160651214,1), (808921080,407387918971478,1)
]

set_option maxRecDepth 4096 in
private def checkedArc219_0 : {xs : List Point // Path 2900518163668125 (0,1583497244212328,0) xs} :=
  ⟨arc219_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc219_0_ok : Path 2900518163668125 (0,1583497244212328,0) arc219_0 := checkedArc219_0.property

private def arc219_1 : List Point := [
  (857712240,1115731140357278,1), (926194500,478537943767328,0), (966236040,1167909773989403,1), (987770819,223977922535089,1),
  (1000868519,1018934752577464,0), (1197334019,1341214548540589,0), (1221561000,599118819807953,0), (1278709740,1668210790579778,0),
  (1316987100,995062569134078,0), (1354506419,2179142018044714,1), (1358418600,736361780537828,1), (1474159500,2670917508142328,0),
  (1582950600,644281838834078,0), (1611017100,2808160468872203,0), (1639832040,891669948878153,1), (1658400480,1315910010448478,0)
]

set_option maxRecDepth 4096 in
private def checkedArc219_1 : {xs : List Point // Path 2900518163668125 (808921080,407387918971478,1) xs} :=
  ⟨arc219_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc219_1_ok : Path 2900518163668125 (808921080,407387918971478,1) arc219_1 := checkedArc219_1.property

private def arc219_2 : List Point := [
  (1737984600,1547542219356578,1), (1768189500,1583497244212328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc219_2 : {xs : List Point // Path 2900518163668125 (1658400480,1315910010448478,0) xs} :=
  ⟨arc219_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc219_2_ok : Path 2900518163668125 (1658400480,1315910010448478,0) arc219_2 := checkedArc219_2.property

private def cycle219 : Orbit := (2900518163668125, 1583497244212328, (arc219_0 ++ (arc219_1 ++ arc219_2)))

set_option maxRecDepth 4096 in
private lemma cycle219_ok : OrbitValid cycle219 :=
  ⟨by decide, by decide, (joinPath arc219_0_ok (joinPath arc219_1_ok arc219_2_ok rfl) rfl), by decide +kernel⟩


private def arc220_0 : List Point := [
  (205215120,1009326034600328,0), (237704339,1937283557200714,1), (332182620,2649225948752828,0), (489355020,1424562724092953,0),
  (497712600,1785311473478978,1), (546503760,2493654694864778,0), (604439939,991929489042214,1), (643733039,476281815501214,0),
  (682345620,88526617562828,1), (840198539,798561611464339,0)
]

set_option maxRecDepth 4096 in
private def checkedArc220_0 : {xs : List Point // Path 2900518163668125 (0,345795051510353,0) xs} :=
  ⟨arc220_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc220_0_ok : Path 2900518163668125 (0,345795051510353,0) arc220_0 := checkedArc220_0.property

private def arc220_1 : List Point := [
  (918710100,2337791123701478,0), (1094593500,622034876621603,1), (1103343120,641006267785328,1), (1171308600,1509071648367728,1),
  (1220031839,648164373348214,0), (1233129539,1443121203390589,0), (1258377120,1544266648307828,1), (1347192000,2693833564955978,1),
  (1426776120,24947610195953,1), (1429595039,1765400999353714,0), (1524340620,1193485918007828,0), (1552407120,456846384377828,1)
]

set_option maxRecDepth 4096 in
private def checkedArc220_1 : {xs : List Point // Path 2900518163668125 (840198539,798561611464339,0) xs} :=
  ⟨arc220_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc220_1_ok : Path 2900518163668125 (840198539,798561611464339,0) arc220_1 := checkedArc220_1.property

private def arc220_2 : List Point := [
  (1768189500,345795051510353,1)
]

set_option maxRecDepth 4096 in
private def checkedArc220_2 : {xs : List Point // Path 2900518163668125 (1552407120,456846384377828,1) xs} :=
  ⟨arc220_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc220_2_ok : Path 2900518163668125 (1552407120,456846384377828,1) arc220_2 := checkedArc220_2.property

private def cycle220 : Orbit := (2900518163668125, 345795051510353, (arc220_0 ++ (arc220_1 ++ arc220_2)))

set_option maxRecDepth 4096 in
private lemma cycle220_ok : OrbitValid cycle220 :=
  ⟨by decide, by decide, (joinPath arc220_0_ok (joinPath arc220_1_ok arc220_2_ok rfl) rfl), by decide +kernel⟩


private def arc221_0 : List Point := [
  (58609980,434017098423353,0), (227008980,1815216223979603,0), (376941719,1565324266998214,1), (390039419,2360281097040589,0),
  (586504919,2682560893003714,0), (733203900,2452000176384203,0), (744430500,2157344362932203,0)
]

set_option maxRecDepth 4096 in
private def checkedArc221_0 : {xs : List Point // Path 2900518163668125 (0,2220923370299078,0) xs} :=
  ⟨arc221_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc221_0_ok : Path 2900518163668125 (0,2220923370299078,0) arc221_0 := checkedArc221_0.property

private def arc221_1 : List Point := [
  (1162558980,464710412324603,1), (1162803719,2854443450850714,1), (1406799900,2175760351272953,0), (1515591000,149124681964703,0),
  (1543657500,2313003312002828,1), (1568832419,1393441709151214,1)
]

set_option maxRecDepth 4096 in
private def checkedArc221_1 : {xs : List Point // Path 2900518163668125 (744430500,2157344362932203,0) xs} :=
  ⟨arc221_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc221_1_ok : Path 2900518163668125 (744430500,2157344362932203,0) arc221_1 := checkedArc221_1.property

private def arc221_2 : List Point := [
  (1765297919,1715721505114339,1), (1768189500,2220923370299078,0)
]

set_option maxRecDepth 4096 in
private def checkedArc221_2 : {xs : List Point // Path 2900518163668125 (1568832419,1393441709151214,1) xs} :=
  ⟨arc221_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc221_2_ok : Path 2900518163668125 (1568832419,1393441709151214,1) arc221_2 := checkedArc221_2.property

private def cycle221 : Orbit := (2900518163668125, 2220923370299078, (arc221_0 ++ (arc221_1 ++ arc221_2)))

set_option maxRecDepth 4096 in
private lemma cycle221_ok : OrbitValid cycle221 :=
  ⟨by decide, by decide, (joinPath arc221_0_ok (joinPath arc221_1_ok arc221_2_ok rfl) rfl), by decide +kernel⟩


private def arc222_0 : List Point := [
  (1231200,946873036145651,0), (3204360,2826376293127001,1), (4082400,2137042822326026,0), (7354800,841072091271026,0),
  (8505000,1830364449950651,1), (11907119,2830570139202613,1), (13199760,486754321940501,1), (14628600,438246754231901,1),
  (15208679,60590818644163,1), (16329719,1605300327311488,0), (18513360,2347487805799751,0), (19359119,1997882427972238,0),
  (21364560,250403673156251,1), (23473800,682434510043901,1), (24636960,669521943226751,1), (26746200,1387400946968651,0),
  (28787400,1542699409913276,0), (29565119,1171273876203238,1), (29597519,1073820727034863,0), (30585719,745595220801238,0),
  (33339719,1752142964252488,0), (34020000,3128436861336401,0), (34632360,1188381640582751,0), (34911000,7657630767401,1),
  (35863560,1452201447708626,1), (37904760,1750423994080376,0), (38374679,1129010459682913,0), (38682479,703439834578288,1),
  (39395279,989179971135163,0), (39803519,104288091838738,0), (40143600,3022635916461776,1), (40755960,2940593780260751,1),
  (40791719,3206240587856113,0), (42525119,3066302069010988,0), (42865200,228294781751651,0), (46137600,790337135249276,0),
  (48988919,1561371280024363,0), (49909079,2738406546231163,1), (50997719,1522087535524363,0), (51030000,563640466675901,0),
  (52731119,2239693517241988,1), (54302400,1840303237309151,0), (56064960,1604160792370751,0), (57296160,295815681798251,1),
  (59194919,3164472146516488,0), (60215519,309084072853363,0), (61135679,1486119339060163,0), (61236119,3170659336275238,0)
]

set_option maxRecDepth 4096 in
private def checkedArc222_0 : {xs : List Point // Path 3287253918823875 (0,397205062165526,0) xs} :=
  ⟨arc222_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc222_0_ok : Path 3287253918823875 (0,397205062165526,0) arc222_0 := checkedArc222_0.property

private def arc222_1 : List Point := [
  (61576200,437009316280151,1), (62188560,1355435764069001,0), (63419760,2190951904903376,1), (64229760,939037893305126,1),
  (64297800,644073933539651,0), (70013279,510291483807913,0), (70321079,2085658026683038,0), (70421400,395348905237901,0),
  (71442119,2344050784506238,1), (72054479,659402756993788,0), (72462600,3266204953297901,1), (72462719,1918372129104238,1),
  (73143119,2015717247975238,1), (74163719,2590507176563113,1), (74471519,2736632885166988,1), (76545000,2576333295197276,1),
  (78926400,2971900960440026,0), (80967600,1555034505686276,0), (81547679,833370819512038,0), (81648119,659897732174488,0),
  (82568279,2408629332089788,1), (89002800,335578687981151,0), (91445879,1575725560264663,1), (91753679,1007230851732913,1),
  (91854000,1525748474161526,0), (93487079,3154077667721788,1), (93895319,3126730288988113,1), (95904119,3087446544488113,1),
  (96616919,85932762221113,1), (96888960,279483465022376,0), (96924719,232058470824988,0), (97167600,528000289478276,0),
  (98120160,257455105294001,1), (100359000,1386742944248276,0), (102202560,139279780901876,0), (103080719,867787308068488,0),
  (104000879,1616050323993913,0), (104101319,1442577236656363,0), (106822919,1546109545286113,0), (107130719,1835159337317113,0),
  (110367360,2189714466951626,1), (111245400,2500849580140526,0), (112165679,1069102749320413,0), (112476600,2335897136985026,1),
  (112878479,1354842885877288,1), (114517800,1919499266221151,0), (114919679,2075650492771663,0), (116316119,2148849858085738,1)
]

set_option maxRecDepth 4096 in
private def checkedArc222_1 : {xs : List Point // Path 3287253918823875 (61236119,3170659336275238,0) xs} :=
  ⟨arc222_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc222_1_ok : Path 3287253918823875 (61236119,3170659336275238,0) arc222_1 := checkedArc222_1.property

private def arc222_2 : List Point := [
  (117028919,2434589994642613,0), (117369000,3109669052401526,0), (118321560,1981579367654501,1), (119410200,2264498931356276,1),
  (123084479,528234334108288,0), (123492719,357962871947488,1), (125433479,537623149043788,0), (125676360,1139129645915876,1),
  (127234919,1036285109165113,0), (127542719,896562650914738,0), (130568760,2627521978468001,1), (130636800,3047178435838151,1),
  (133909200,179042787084776,0), (134311079,2563201045761163,1), (134618879,1851782253802288,1), (136352279,3141084569228413,0),
  (137100600,2181178109271776,0), (137991600,2347652797526651,1), (139482119,3217269499124488,1), (141795360,122947564126001,0),
  (142074000,371464388581901,0), (143026560,100919204397626,1), (143224200,1360756747261526,0), (144824879,1025173702033288,1),
  (145067760,2114230751894876,1), (145265400,1230207043351901,0), (145845479,599495046631288,1), (148667519,2387567352476113,0),
  (149150160,3139448094919751,1), (149995919,1679242155396613,0), (153232560,1877880103110626,0), (157072079,2634461758284163,0),
  (157172519,3175609088082238,0), (158193119,34372847564863,0), (159181319,849540008748238,0), (161222519,426954948225613,0),
  (162275400,2953133151505151,1), (162417960,218475809813876,1), (165236879,801197432766538,1), (165269160,1408645595994251,0),
  (166698000,2360606612275526,1), (167990879,2093593343072038,0), (168298679,1382174551113163,1), (168739200,2658829158647276,0),
  (170100119,22823426681863,1), (170582760,982593745019501,1), (171120719,3170246856957988,1), (171392760,731148317411126,1)
]

set_option maxRecDepth 4096 in
private def checkedArc222_2 : {xs : List Point // Path 3287253918823875 (116316119,2148849858085738,1) xs} :=
  ⟨arc222_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc222_2_ok : Path 3287253918823875 (116316119,2148849858085738,1) arc222_2 := checkedArc222_2.property

private def arc222_3 : List Point := [
  (171428519,2315903981571988,1), (172623960,1280816291391251,0), (173502000,448558737163151,1), (174665160,3151203755461376,0),
  (174733200,1855771211706026,1), (176463479,2836164144419413,1), (177176279,3121904280976288,1), (177584400,3045940997886401,1),
  (177584519,1379467901117113,0), (178504679,555565999344163,1), (178605119,1239637412569363,0), (180856800,320729432560151,0),
  (182898000,2191116896630276,1), (184048200,1322396170757276,1), (184660560,2955443035681751,0), (189831719,3274604124222238,0),
  (190171800,1073671142455526,1), (190444079,2876272847553913,0), (191532719,2517498337409863,0), (191840519,519762794606863,0),
  (194056560,2982912194023376,0), (194124600,2973796401112151,1), (196097760,2566514323259501,0), (196975800,876712268468651,1),
  (198207000,997607992167401,0), (198608879,2758097523161788,0), (198916679,331589730077413,1), (199017000,174466230850526,0),
  (201058200,2187777778347776,1), (201058319,2022316917051238,0), (201738719,2691358369630738,0), (202046519,979470993681988,1),
  (203439600,1439952776173526,0), (203779919,2840469642816613,0), (205283160,478337779681376,1), (205480800,594782655128276,0),
  (209122679,1220070179433913,1), (209563200,762455497590401,0), (210243719,2621855604674113,0), (211163879,2941346370318163,1),
  (211406760,2659322169640751,1), (211604400,2204070711379151,1), (212252519,1153331025902863,1), (214257960,562238036997251,1),
  (215006519,1588182435645613,1), (215489160,826057844123126,0), (216367200,708420707030651,0), (219328679,3109019212780288,0)
]

set_option maxRecDepth 4096 in
private def checkedArc222_3 : {xs : List Point // Path 3287253918823875 (171392760,731148317411126,1) xs} :=
  ⟨arc222_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc222_3_ok : Path 3287253918823875 (171392760,731148317411126,1) arc222_3 := checkedArc222_3.property

private def arc222_4 : List Point := [
  (221470319,1369568397503113,1), (222831000,2986750215861026,0), (223171319,469538527263613,1), (224872200,3284972762232776,0),
  (226233119,335895228474613,0), (226913400,1868106307479026,0), (227525760,1357291920996626,1), (229534679,2425334744438413,1),
  (230247479,2711074880995288,0), (230555279,1856732005609288,1), (232839360,3075101321428751,1), (234705719,1936010530384738,1),
  (235418519,2221750666941613,1), (235758600,397205062165526,1)
]

set_option maxRecDepth 4096 in
private def checkedArc222_4 : {xs : List Point // Path 3287253918823875 (219328679,3109019212780288,0) xs} :=
  ⟨arc222_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc222_4_ok : Path 3287253918823875 (219328679,3109019212780288,0) arc222_4 := checkedArc222_4.property

private def cycle222 : Orbit := (3287253918823875, 397205062165526, (arc222_0 ++ (arc222_1 ++ (arc222_2 ++ (arc222_3 ++ arc222_4)))))

set_option maxRecDepth 4096 in
private lemma cycle222_ok : OrbitValid cycle222 :=
  ⟨by decide, by decide, (joinPath arc222_0_ok (joinPath arc222_1_ok (joinPath arc222_2_ok (joinPath arc222_3_ok arc222_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc223_0 : List Point := [
  (2041200,1960278935711711,0), (6123600,2985496278736586,0), (11544120,1115878776058661,0), (13585320,2557493989847411,0),
  (19391400,64523993630711,0), (23473800,2661906254353961,0), (26807879,320955227603818,0), (27828479,895745156191693,1),
  (29597400,1126864475208086,0), (38034479,2355921939256693,0), (40075679,75323794181443,0), (49238399,2986987796028043,1),
  (54409320,946968495644786,1), (58423799,2157285649379668,0), (59467079,1992115181442193,1), (68629799,1044828930756418,0),
  (70693679,739827974271193,1), (79856399,3079795642409293,0), (87771600,336141624039836,0), (95233320,1480304252849036,1),
  (99315720,790432594748411,0), (102332279,692805332104693,0), (105439320,2542644734426411,0), (107163000,167850062601836,0),
  (112515599,1034929427142418,0), (112538279,2867602532305318,1), (116665920,38070320084411,1), (122721599,1208789459363293,1),
  (123742199,3069896138795293,1), (126554400,3143888336560586,0), (133948199,3243756171016168,0), (134968799,1817608931624293,1),
  (136012079,223197629415568,0), (140139720,1323768351952661,1), (142180920,478598230907411,0), (144154199,2274223535820043,1),
  (146263320,646271073369536,0), (155403479,996596349259318,1), (167695920,3062987393137286,0), (169419600,2974978056146711,0),
  (175792799,1226732309663668,1), (176813399,801053654261668,0), (176836079,2062030425716068,1), (177833999,1804615833130918,1),
  (177856679,1779275853741193,1), (178922520,558412978795286,0), (183004920,1583630321820161,1), (187087320,322062330011036,1)
]

set_option maxRecDepth 4096 in
private def checkedArc223_0 : {xs : List Point // Path 3287253918823875 (0,3234221307038336,0) xs} :=
  ⟨arc223_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc223_0_ok : Path 3287253918823875 (0,3234221307038336,0) arc223_0 := checkedArc223_0.property

private def arc223_1 : List Point := [
  (189060599,552328625959918,0), (190852200,103503289110836,0), (191169720,489735172473161,1), (192893400,2116814836608086,0),
  (199289279,2844709930197943,1), (216367200,2830816534767836,0), (228863999,2673915994235293,1), (231925799,1539804111456418,1),
  (231993720,165526429114661,0), (235758600,3234221307038336,0)
]

set_option maxRecDepth 4096 in
private def checkedArc223_1 : {xs : List Point // Path 3287253918823875 (187087320,322062330011036,1) xs} :=
  ⟨arc223_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc223_1_ok : Path 3287253918823875 (187087320,322062330011036,1) arc223_1 := checkedArc223_1.property

private def cycle223 : Orbit := (3287253918823875, 3234221307038336, (arc223_0 ++ arc223_1))

set_option maxRecDepth 4096 in
private lemma cycle223_ok : OrbitValid cycle223 :=
  ⟨by decide, by decide, (joinPath arc223_0_ok arc223_1_ok rfl), by decide +kernel⟩


private def arc224_0 : List Point := [
  (113400,2972695539645446,0), (2766960,2903027782961921,1), (4808160,1629085411635296,0), (6237000,1580577843926696,1),
  (7264199,927353773637098,0), (8284799,1502143702224973,1), (9305399,1934009547385723,1), (19919639,1080053616883048,0),
  (20940239,511450878053923,0), (21432600,1688578678493321,1), (28696799,563547015822598,0), (30352439,3001451023186423,0),
  (30737999,2284823206706848,0), (32364360,795670951131671,0), (32393639,1149625128392548,1), (34405560,2666058415201796,1),
  (36446760,1963812377583671,1), (39923399,2598513727475473,1), (40943999,457746070947973,0), (41352239,2002563609912673,1),
  (41579039,1749163816015423,1), (41964599,1032535999535848,0), (42978600,1660392591814571,0), (49102200,2269212064075571,0),
  (51030000,1868007181497071,0), (51143400,1424041943030321,0), (51785039,1923023848236298,1), (52578839,750276402741673,1),
  (62376599,93939313133473,0), (62784839,1209984601816798,0), (63805439,2785243114394548,0), (65052839,819847914251173,1),
  (66339000,1532042777596946,1), (71561999,2551491085308973,0), (72990839,1383844634037673,0), (74011439,3244951313469673,0),
  (74623799,3275392287082723,1), (83689200,1494300920068571,0), (84444239,1736170717522048,0), (85843800,2777799062244821,0),
  (88497360,1421814554717171,1), (91967400,2529074033943071,1), (93895200,269856066811946,0), (94008600,2112676163179196,0),
  (94620960,1316013609842546,1), (96056399,2911585529268223,1), (109929960,3123910457349296,0), (114012360,1862342465540171,0)
]

set_option maxRecDepth 4096 in
private def checkedArc224_0 : {xs : List Point // Path 3287253918823875 (0,415255026142571,0) xs} :=
  ⟨arc224_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc224_0_ok : Path 3287253918823875 (0,415255026142571,0) arc224_0 := checkedArc224_0.property

private def arc224_1 : List Point := [
  (115441200,670442230414571,1), (116876639,3231958214976298,0), (126554400,181997972237696,0), (129350639,14275807661923,0),
  (131362560,967056107449046,0), (132791400,1347320790021821,1), (135444960,3135666117890921,0), (135859799,1602994895292598,1),
  (136880399,176847655900723,1), (137486160,2433420080272796,0), (138915000,1956140262282821,1), (138921599,1612275679930723,0),
  (143609760,2184695051971046,0), (147987000,883625290879946,0), (148742039,3074459862339673,1), (149762639,219071788676548,1),
  (150028200,895999670397446,1), (150783239,3080647052098423,1), (154110600,2635837430557946,0), (154224000,2048948108664071,0),
  (156151800,1218970975804196,0), (157700639,3212777926724173,1), (158193000,516724938186071,1), (158948039,1247382726580798,0),
  (159741839,932179781648923,0), (159968639,1822172655168673,0), (169419600,1299404442667946,1), (177697800,1190784889125446,0),
  (178724999,2447546297361973,1), (179133239,2848971168909673,1), (180380639,883575968766298,0), (182421839,2604852159650548,0),
  (190852200,571790927038946,1), (193006800,2998681736632196,0), (195660360,1785621312531671,0), (200157599,368650538421973,1),
  (200565839,198379076261173,0), (201171600,1904786587285196,0), (201178199,3230225801843848,1), (201586439,344396754567673,0),
  (201813239,1520237794941673,0), (202833839,1666255473248173,1), (207907560,1716943506209546,1), (212813039,2379363466220548,1),
  (215081039,1560454528373548,1), (216367200,3156180089268821,1), (217092960,2487248631173921,1), (220449600,894143513469821,1)
]

set_option maxRecDepth 4096 in
private def checkedArc224_1 : {xs : List Point // Path 3287253918823875 (114012360,1862342465540171,0) xs} :=
  ⟨arc224_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc224_1_ok : Path 3287253918823875 (114012360,1862342465540171,0) arc224_1 := checkedArc224_1.property

private def arc224_2 : List Point := [
  (221175360,653984305656296,0), (221998439,1549661319572173,0), (222490800,477745642705946,0), (222604200,1034248988229071,1),
  (223216560,952206852028046,0), (224039639,1127076259049548,0), (224645400,2190016035163571,1), (224651999,1729213566371098,0),
  (225257760,2822594316098171,1), (229340160,846405907153421,1), (233837399,3186296754556723,1), (235758600,415255026142571,0)
]

set_option maxRecDepth 4096 in
private def checkedArc224_2 : {xs : List Point // Path 3287253918823875 (220449600,894143513469821,1) xs} :=
  ⟨arc224_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc224_2_ok : Path 3287253918823875 (220449600,894143513469821,1) arc224_2 := checkedArc224_2.property

private def cycle224 : Orbit := (3287253918823875, 415255026142571, (arc224_0 ++ (arc224_1 ++ arc224_2)))

set_option maxRecDepth 4096 in
private lemma cycle224_ok : OrbitValid cycle224 :=
  ⟨by decide, by decide, (joinPath arc224_0_ok (joinPath arc224_1_ok arc224_2_ok rfl) rfl), by decide +kernel⟩


private def arc225_0 : List Point := [
  (8845319,2397803759701709,1), (19112760,820590783595993,0), (24154319,1897355295753584,1), (27011999,1102510824330659,0),
  (80348760,2424024806459743,0), (99059760,999146734197868,1), (124581359,3271539659925434,1), (137440919,601757760271334,1),
  (137781000,626539813250068,0), (152749919,2080258143775709,1), (216270000,2612367093273193,1), (219905399,3768094953702284,1),
  (241337999,2012027718866909,0), (260253000,1689546607570693,1), (288625680,465615767001718,1), (296042159,3405468521318684,1),
  (330334319,1288393042190459,1), (345643319,952856982196709,1), (347065560,1539716744043118,1), (352009800,3456585338970943,0),
  (359312760,2619000606805993,0), (359387280,1442604759086593,1), (365374800,1896960245790943,0), (371219760,2701734439092868,1),
  (389930760,1276856366830993,0), (390005280,1749584558655343,0), (401837760,3008714238661618,0), (420623280,1396914742406593,1),
  (443863800,2563488294179068,1), (458929919,1141471082303834,0), (474238919,2949796273716959,1), (474481800,396782034432193,0),
  (476523000,3407658946109443,0), (487846800,2630142232202818,0), (507141000,1735689898225693,1), (535717800,2824778077067818,0),
  (541394399,2658684236191034,1), (551124000,2132168644158193,0), (562826999,2057003829036284,1), (568377000,2679474305271943,1),
  (576700560,2357853605219368,0), (598995000,1337330065296943,0), (612360000,3570690263067568,0), (629613000,1644309864865693,1),
  (637936560,168302337132493,0), (642978000,84684771685693,0), (651823319,3477230403766709,0), (656245800,1185195454697818,0)
]

set_option maxRecDepth 4096 in
private def checkedArc225_0 : {xs : List Point // Path 3792985290950625 (0,1718816774506318,0) xs} :=
  ⟨arc225_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_0_ok : Path 3792985290950625 (0,1718816774506318,0) arc225_0 := checkedArc225_0.property

private def arc225_1 : List Point := [
  (667132319,3636431555636084,1), (669989999,2511762276304409,0), (673498800,3381625155355318,0), (692708760,2626774255477243,0),
  (723326760,624980399684743,1), (772655760,2805330206079118,0), (780418919,691709980610084,0), (780759000,2125743485562568,1),
  (790965000,29238032693818,1), (821583000,666042640171318,1), (833891760,3089464997307868,1), (862883399,1054536306816659,0),
  (867571560,2800475641806868,1), (872613000,1232646440770693,0), (884315999,123031091753159,0), (891725760,2973018913130368,0),
  (903231000,2858925471974443,1), (964467000,1493936223659443,1), (973312319,388870838802959,0), (988621319,2032283626261709,0),
  (991478999,2062001174610659,1), (994987800,2811927759876568,1), (1008352800,1252302666696568,1), (1032908760,632198787736618,1),
  (1032983280,3248788230967843,0), (1044815760,714932620023493,1), (1051279560,1179193956177493,0), (1063526760,3083039838712243,1),
  (1063601280,3555768030536593,1), (1094144760,3390019638280993,0), (1101907919,1066510898688209,1), (1112454000,1108664676758818,1),
  (1117216919,3039748494055709,0), (1130824800,2810046672880318,1), (1150119000,1420857127040068,0), (1161442800,643340413133443,1),
  (1163484000,3654217324810693,0), (1173690000,2547186295668193,0), (1184372399,1759162032803534,1), (1205804999,3631167684964409,0),
  (1222474680,923229840312343,1), (1250296560,371051786149993,1), (1253092680,3703895699196718,1), (1255338000,2926032683973193,1),
  (1260509159,736885984602434,1), (1262618280,1758151436782843,1), (1265544000,1654089250876318,0), (1280914560,2162243221308118,0)
]

set_option maxRecDepth 4096 in
private def checkedArc225_1 : {xs : List Point // Path 3792985290950625 (656245800,1185195454697818,0) xs} :=
  ⟨arc225_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_1_ok : Path 3792985290950625 (656245800,1185195454697818,0) arc225_1 := checkedArc225_1.property

private def arc225_2 : List Point := [
  (1294801319,433846948972334,0), (1310110319,2736909352248584,1), (1312967999,2436802092688784,0), (1354397760,2371275047619118,1),
  (1372768560,2258620600242493,0), (1410537359,1967232465013559,1), (1423396919,122012585131334,1), (1423737000,1481085906468193,1),
  (1433943000,209142473371318,1), (1438705919,3414549412133834,1), (1438948800,1326288311265943,0), (1476869760,2939544630076618,1),
  (1482931800,1722767057198443,0), (1500184800,2270072718312193,1), (1505861399,1804138142972909,0), (1513345680,871114665036718,0),
  (1525797000,470432256260068,1), (1527293999,707720523955034,0), (1581998159,287124882908684,1), (1587033000,2403691087032568,0),
  (1616290319,2292859502639834,0), (1631599319,2781885462417959,0), (1634456999,1492303779131909,1), (1637965800,1837445372873443,1),
  (1645268760,1494597852571618,0), (1694257560,1359098396854993,0), (1699201800,3275966991782818,1), (1706504760,2438382259617868,1),
  (1729819800,3582946791351568,0), (1732026359,2506945787046059,1), (1742980680,205039890623593,0), (1744885919,2805587158570709,1),
  (1760194919,2470051098576959,0), (1773802800,1670651881922818,0), (1786050000,2914848148640068,0), (1791055800,2382869946990943,0),
  (1827350399,3663150696640409,0), (1832038560,761558647461868,0), (1834834680,2445278520964843,1), (1847286000,560384476598818,1),
  (1848782999,1247433845987534,0), (1856192760,2418313554374743,0), (1884951000,3511175390150068,1), (1893274560,1540430650553743,1),
  (1898316000,1951550296970068,1), (1903487159,661925800986809,0), (1936214280,3564334908664093,1), (1953088319,847912725134834,0)
]

set_option maxRecDepth 4096 in
private def checkedArc225_2 : {xs : List Point // Path 3792985290950625 (1280914560,2162243221308118,0) xs} :=
  ⟨arc225_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_2_ok : Path 3792985290950625 (1280914560,2162243221308118,0) arc225_2 := checkedArc225_2.property

private def arc225_3 : List Point := [
  (1955945999,382893061620659,0), (1959454800,937923169485943,1), (1985128560,3780669280894993,0), (1990072800,2564202200689693,0),
  (2003437800,1004577107509693,1), (2051308800,1199212952374693,1), (2053515359,2057184685352309,0), (2066374919,1201439229196334,1),
  (2081683919,1360640381065709,1), (2081926800,1011455540080318,0), (2089304280,2790460251146593,1), (2095291800,3244815737850943,0),
  (2097333000,3287269378349443,0), (2107539000,2015325945252568,1), (2112544800,3132471783147193,1), (2119847760,2624711858890993,1),
  (2138157000,3641604976456318,1), (2143162800,1295590331309068,1), (2153527560,2335722503389993,0), (2156323680,3029967953166718,0),
  (2158569000,2252104937943193,1), (2168775000,485424292983193,0), (2170271999,797672744293784,1), (2206440000,2611653186762568,0),
  (2208299760,1001209130784118,1), (2224976159,3510412778380559,1), (2237058000,444946927015693,1), (2257703280,1345513473641593,1),
  (2267676000,1081751534493193,0), (2269535760,2604643153647868,1), (2274577319,563064027395459,1), (2275999560,265393622577493,1),
  (2277434999,2571730423196909,1), (2311561800,3643628844754693,1), (2324926800,2084003751574693,1), (2349482760,1463899872614743,1),
  (2349557280,617328832804093,0), (2372797800,1289165172713443,1), (2375004359,2431985603430434,0), (2387863919,1906064955183209,0),
  (2398410000,643911538341943,0), (2403172919,3549477742641959,0), (2405457000,2792985440461318,0), (2416780800,36519879102193,1),
  (2436075000,3429790047938818,0), (2449440000,1870164954758818,1), (2459646000,928046329570693,0), (2470328399,454854837891659,0)
]

set_option maxRecDepth 4096 in
private def checkedArc225_3 : {xs : List Point // Path 3792985290950625 (1953088319,847912725134834,0) xs} :=
  ⟨arc225_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_3_ok : Path 3792985290950625 (1953088319,847912725134834,0) arc225_3 := checkedArc225_3.property

private def arc225_4 : List Point := [
  (2480058000,3661356389916943,1), (2491760999,1172473662371909,1), (2497311000,1240238779851943,0), (2508430680,458476701895468,1),
  (2510676000,3473598977622568,1), (2541294000,1801629929738818,0), (2546465159,2401002060869309,1), (2566870560,3346614122434993,0),
  (2580757319,3417262256874209,1), (2596066319,1432602157336709,1), (2597488560,190433438961868,0), (2598923999,3276356149183784,0),
  (2615797800,2031888576299068,1), (2621642760,2836662769600993,0), (2633050800,2744106641367193,1), (2640353760,1411784697339118,1),
  (2640428280,730126061482843,0), (2658724560,1793867461825618,1), (2696493359,1487487289873559,1), (2709352919,1951041065352584,0),
  (2719899000,1228600970543818,1), (2738065680,3090650006569843,0), (2738269800,1445771331075943,1), (2750517000,875931154295068,0),
  (2762825760,825667452115993,0), (2770929000,1300467559280068,1), (2791817399,994568159924159,1), (2796505560,536678096614993,1),
  (2811753000,1654803157386943,0), (2813249999,227975348815034,1), (2818800000,1824928212053818,0), (2820659760,544308963984118,1),
  (2860537680,690496317848593,1), (2867954159,796854131494934,0), (2880036000,624851367693193,1), (2902246319,2967501155180459,1),
  (2910654000,2251130398896943,0), (2961842760,2985948553267243,1), (2973749760,2738857577645368,0), (2980213560,2378556894027493,1),
  (2985157800,1656827025685318,1), (2992535280,3435831736751593,0), (3017982359,378076572362309,1), (3023153280,2423512304685343,0),
  (3029140800,2877867791389693,0), (3030841919,17068328069459,0), (3046150919,506094287847584,0), (3102624000,778125962339443,1)
]

set_option maxRecDepth 4096 in
private def checkedArc225_4 : {xs : List Point // Path 3792985290950625 (2470328399,454854837891659,0) xs} :=
  ⟨arc225_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_4_ok : Path 3792985290950625 (2470328399,454854837891659,0) arc225_4 := checkedArc225_4.property

private def arc225_5 : List Point := [
  (3109671000,1442988228869443,0), (3120790680,661226150912968,1), (3134738999,2911549922254409,0), (3151408680,2452417586071093,0),
  (3163860000,1721910369385693,1), (3170907000,3046422251733193,0), (3172766760,3250014639252868,0), (3222170280,3429406578155968,1),
  (3223735319,3342302073258584,1), (3239044319,1522554377675459,0), (3241901999,1387359522070034,1), (3245410800,1957381666658443,1),
  (3258775800,397756573478443,0), (3301702560,3787808346001243,0), (3306646800,757304822297818,1), (3339471359,2566913933938559,0),
  (3344642280,369603273617218,1), (3352330919,3525204921280709,1), (3367639919,2365106841515084,0), (3398500800,1018594605186568,0),
  (3434795399,919607976308534,0), (3456227999,1307401992880034,1), (3463637760,3197899463977243,0), (3485349000,3460986629268193,1),
  (3503515680,2849349605978593,1), (3510932159,1546455967651184,1), (3513041280,2717641787062843,0), (3515967000,304805945795068,0),
  (3524873760,183786176118493,0), (3536379000,1718816774506318,1)
]

set_option maxRecDepth 4096 in
private def checkedArc225_5 : {xs : List Point // Path 3792985290950625 (3102624000,778125962339443,1) xs} :=
  ⟨arc225_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc225_5_ok : Path 3792985290950625 (3102624000,778125962339443,1) arc225_5 := checkedArc225_5.property

private def cycle225 : Orbit := (3792985290950625, 1718816774506318, (arc225_0 ++ (arc225_1 ++ (arc225_2 ++ (arc225_3 ++ (arc225_4 ++ arc225_5))))))

set_option maxRecDepth 4096 in
private lemma cycle225_ok : OrbitValid cycle225 :=
  ⟨by decide, by decide, (joinPath arc225_0_ok (joinPath arc225_1_ok (joinPath arc225_2_ok (joinPath arc225_3_ok (joinPath arc225_4_ok arc225_5_ok rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle226 : Orbit := (5478756531373125, 3098565574584499, [
  (18847199,4529345472204062,0), (22453200,2942029673688124,1), (32182920,1230570490554424,0), (43545719,3621437247005087,0),
  (65998919,803791030870337,1), (80831520,3630787637632174,1), (86206799,1555163355172937,0), (98223840,1213674552044974,1),
  (113192640,1109317284780724,0), (126194879,1650575713814537,1), (182327879,85216704850787,1), (188036640,587530948459474,1),
  (200581920,2795929499518174,0), (211944719,4404116751486962,1), (246985200,1376670664724374,0), (254605799,2337842859654812,1),
  (256714920,5143968012963799,0), (272140679,5250901434431162,0), (294593879,2433255218296412,1), (299512199,2181306958758437,1),
  (310738799,772483850691062,1), (337724640,5022714807190099,1), (361496520,4413467142114049,0), (392931000,3098565574584499,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle226 : {o : Orbit // OrbitValid o} :=
  ⟨cycle226, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle226_ok : OrbitValid cycle226 := checkedCycle226.property

private def cycle227 : Orbit := (5478756531373125, 4725920224930924, [
  (427680,2061828273484999,0), (32361120,2204449872079474,0), (33116159,2522350750822412,1), (45091199,3576359150191337,0),
  (51506399,2771317374152837,1), (55569359,5183461066060787,0), (73525320,4656845652789349,1), (116620679,3366153797559062,1),
  (129658320,1526127634861849,0), (143700480,2628339152919499,1), (157357199,445641132263837,1), (167835359,2052743048133287,1),
  (172753679,1800794788595312,0), (197452199,892886563396337,0), (201515159,3305030255304287,1), (213490199,4359038654673212,1),
  (219905399,3553996878634712,1), (224959680,496469264521249,0), (255966480,1845659648437624,0), (281092680,2844507777966874,0),
  (298057320,3091486643825599,1), (313026120,2987129376561349,1), (331737120,117304526794474,1), (332171399,423278860707212,1),
  (336234359,2835422552615162,0), (336798000,2377881711485299,1), (368232480,1062980143955749,1), (369914159,4087709759786162,0),
  (390685680,906444243059374,0), (392931000,4725920224930924,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle227 : {o : Orbit // OrbitValid o} :=
  ⟨cycle227, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle227_ok : OrbitValid cycle227 := checkedCycle227.property

private def cycle228 : Orbit := (5478756531373125, 3079937222942599, [
  (3836279,4448045798774087,1), (18711000,210112373175724,1), (24044159,5199418123076687,1), (31256280,2418510924234424,0),
  (74844000,2558150886621349,1), (80332560,2154636119866249,0), (87389280,4766549437680049,0), (97712039,1068361157516162,1),
  (109687079,2122369556885087,1), (116102279,1317327780846587,0), (120165239,3729471472754537,0), (133792560,3347290602886249,1),
  (153430200,4749653499170599,0), (167472360,373108485855124,1), (172235279,5230725303255962,0), (176298239,2164112463790787,1),
  (205915079,1004255979053837,1), (221953079,4470408070330712,1), (223605360,2721146999300749,0), (232431239,598753454827037,1),
  (278086079,2905049061366962,1), (282411360,745813011798874,1), (300539279,87402845232212,0), (304709159,2851379609631062,1),
  (304864560,589277110902499,1), (335871360,1938467494818874,0), (336798000,731898709496974,1), (360842159,1286020600667312,0),
  (360997560,2937315624348124,0), (368054280,70472410788799,1), (392931000,3079937222942599,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle228 : {o : Orbit // OrbitValid o} :=
  ⟨cycle228, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle228_ok : OrbitValid cycle228 := checkedCycle228.property

private def cycle229 : Orbit := (5478756531373125, 5336707812791374, [
  (5968199,5182093991752187,1), (22025520,2365507331967799,0), (29509920,2313328698335674,0), (34729679,1207572927088037,1),
  (46704719,2261581326456962,0), (53460000,1050605764438249,1), (57182879,3868683242326412,1), (78586200,2049453893967499,0),
  (86799719,2708826757589462,0), (90862679,5120970449497412,0), (95550840,2296432759826224,0), (109252919,5369937072827837,1),
  (125290919,3357332632731587,1), (129230640,4801007174168224,0), (134719200,4397492407413124,0), (151683840,4644471273271849,1),
  (165726000,267926259956374,1), (169448879,737965224398912,0), (174367199,486016964860937,1), (188179200,111390359059999,1),
  (190424520,3930866340931549,0), (190852200,1266774389485624,0), (221518919,2239219054900337,1), (225581879,4651362746808287,0),
  (246985200,3614812902931249,0), (271236719,1478901821975087,0), (277651919,673860045936587,1), (278918640,3757434501525724,0),
  (297859799,1425232370239187,0), (311331719,1926147253107587,1), (327369719,5392299344384462,1), (333784919,4587257568345962,1),
  (334125000,1833285268920124,0), (353762640,3235648165204474,1), (356578200,1676749368023749,1), (383502719,3826940335420712,0),
  (390258000,4181323782365749,0), (392931000,5336707812791374,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle229 : {o : Orbit // OrbitValid o} :=
  ⟨cycle229, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle229_ok : OrbitValid cycle229 := checkedCycle229.property

private def cycle230 : Orbit := (5478756531373125, 2012713771923874, [
  (2673000,3168097802349499,1), (14968919,4509917696361587,1), (25126200,3011561901453124,1), (35176799,5261290020664187,0),
  (42090840,3258540767311849,0), (48648719,283448372159462,0), (75770640,284358650280724,0), (78586200,4204216384473124,0),
  (112266000,1230034267441999,1), (113192640,23465482120099,1), (114939000,2385418297867624,1), (120819719,2184241454472587,1),
  (127234919,1379199678434087,1), (136964520,4892974348417174,0), (143272919,4845351769710962,1), (144448920,4840795714785049,1),
  (164977679,5043630577513037,0), (168399000,3578072780887624,1), (171072000,4733456811313249,0), (183367919,5292597200843462,1),
  (187430879,2225984361378287,1), (190852200,3421536879991249,0), (199405919,3279992760747212,0), (210489840,4823899776275599,1),
  (217047719,1066127876641337,1), (221110679,3478271568549287,0), (224532000,447354762960124,1), (227205000,1602738793385749,0),
  (246985200,290818862063749,0), (249658200,1446202892489374,0), (255538919,1714633751783462,0), (256714920,4058116210303174,0),
  (266622840,1693181758348099,1), (273180719,4979525399050712,1), (295633919,2161879182915962,0), (303118200,2638857375509374,1),
  (304615199,4322074615285937,0), (315841799,2913251507218562,0), (329313719,3414166390086962,1), (336798000,5143431789851374,0),
  (345351719,1401561949990712,1), (351766919,596520173952212,1), (355829879,3008663865860162,1), (367804919,4062672265229087,0),
  (389509679,4260951073031162,0), (392931000,2012713771923874,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle230 : {o : Orbit // OrbitValid o} :=
  ⟨cycle230, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle230_ok : OrbitValid cycle230 := checkedCycle230.property

private def cycle231 : Orbit := (5478756531373125, 1681822863625924, [
  (7601159,325898386466162,1), (17392320,4743466309411849,0), (30054359,2987008701704537,1), (31434480,366921296096374,0),
  (46199279,1326237334099187,0), (51072120,1769284192380724,0), (63734159,4239295908875537,1), (73525320,1612748291484349,0),
  (82124399,4488262532205962,0), (86187359,1421649692740787,0), (88494120,1508391024220099,0), (90240480,3870343839967624,0),
  (98162399,2475658092109712,1), (107205120,4117322705826349,1), (119750400,846964725511924,1), (119867159,2673936899911787,0),
  (129658320,3960786804929974,0), (142320359,5335047215150162,1), (143700480,5062998322987624,0), (146373480,739625822040124,1),
  (147238679,5083098955612187,0), (154295399,910299083145962,0), (158465279,3674275847544812,1), (187975199,2162586290316962,0),
  (194390399,1357544514278462,1), (203371679,3517739946648437,1), (232016400,64285221030049,1), (241924320,3178107300448099,0),
  (250523399,5270942036687837,0), (254586359,2204329197222662,1), (275604120,203925183416974,1), (281092680,5279166948034999,0),
  (284203199,1044472712485712,0), (288266159,3456616404393662,0), (310719359,638970188258912,1), (314772480,2304984831003874,1),
  (322694399,1692978587627837,1), (334552680,993064899681874,1), (336798000,4812540881553424,1), (368232480,3497639314023874,0),
  (369159120,2291070528701974,0), (370905480,4653023344449499,1), (378827399,127619578664087,0), (387870120,4900002210308224,0),
  (392931000,1681822863625924,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle231 : {o : Orbit // OrbitValid o} :=
  ⟨cycle231, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle231_ok : OrbitValid cycle231 := checkedCycle231.property

private def cycle232 : Orbit := (5478756531373125, 2054403645774499, [
  (19780200,742483714452499,1), (21189719,5305678687761962,1), (27604919,4500636911723462,0), (31667879,1434024072258287,1),
  (47812799,5252009236026062,0), (73097640,4649421025078849,1), (83737919,2935277902759712,0), (87800879,5347421594667662,1),
  (117417719,4187565109930712,1), (129230640,1518703007151349,0), (134719200,1115188240396249,1), (139870919,1369918893795962,1),
  (143933879,3782062585703912,1), (155908919,4836070985072837,1), (165726000,2464378624312624,1), (185363640,3866741520596974,0),
  (188179200,2307842723416249,0), (190852200,3463226753841874,0), (200066879,2216703576740162,0), (221859000,4812417137758249,0),
  (277992000,1681699119830749,1), (278918640,475130334508849,0), (285816719,4970244614412587,0), (302690520,5344639200805924,1),
  (308269919,2152598398277837,0), (310174920,5292460567173799,1), (317251199,4312793830647812,0), (357987719,1392281165352587,0),
  (366307920,2161742549246299,0), (384610799,1338611713616687,0), (390258000,899019615348874,0), (392931000,2054403645774499,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle232 : {o : Orbit // OrbitValid o} :=
  ⟨cycle232, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle232_ok : OrbitValid cycle232 := checkedCycle232.property

private def cycle233 : Orbit := (5478756531373125, 1279531785511999, [
  (2673000,2434915815937624,0), (22453200,1122995884615624,0), (25126200,2278379915041249,1), (34068719,2645187091499462,1),
  (40483919,1840145315460962,1), (44546879,4252289007368912,1), (56133000,3627570298957624,1), (56521919,5306297406737837,0),
  (81259200,4626418428486874,0), (88315920,1759575214927549,0), (112654919,3740938397774087,0), (137392200,1495700410559374,1),
  (146334719,4993225604945087,1), (152749919,4188183828906587,1), (154356840,1742679276418099,1), (168399000,2844890794475749,0),
  (172957799,4939556153209187,0), (186429719,5440471036077587,1), (193525200,3843738924004999,0), (208882919,2622824819942837,0),
  (246625679,808499187648662,1), (258600719,1862507587017587,0), (266622840,959999771936224,1), (305791200,3061059419523124,1),
  (314733719,297148578053837,0), (337724640,3203681018117599,0), (339471000,86877302491999,0), (358891679,3156537701094287,1),
  (370866719,4210546100463212,1), (392931000,1279531785511999,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle233 : {o : Orbit // OrbitValid o} :=
  ⟨cycle233, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle233_ok : OrbitValid cycle233 := checkedCycle233.property

private def cycle234 : Orbit := (5478756531373125, 2481084036661249, [
  (12927719,3885011530727837,1), (21908999,566450431724687,0), (33135599,4636383855030437,0), (46607519,5137298737898837,1),
  (69060719,2319652521764087,0), (89268599,3071024846066687,0), (89812800,1854940433075749,0), (92485800,3010324463501374,1),
  (114511320,39123982677799,0), (118778519,1559335288838837,1), (125193719,754293512800337,0), (145945800,4202978946521374,1),
  (168399000,4046443045624999,1), (171072000,5201827076050624,0), (178128720,2334983862491299,1), (185389679,1601078195744537,1),
  (202078800,1072260928593874,0), (203005440,5344448674645099,0), (204751800,2227644959019499,1), (215006519,441221711007587,1),
  (219069479,2853365402915537,1), (221716440,2474623824878224,1), (226777320,4735201009569049,1), (234261720,4683022375936924,0),
  (253497719,1089727586149712,1), (287177519,2342014793320712,1), (293592719,1536973017282212,0), (297655679,3949116709190162,1),
  (300302640,4666126437427474,0), (302573999,3697168449652187,0), (314344800,289581424111999,0), (339471000,1288429553641249,0),
  (365763719,3437766099595337,1), (392931000,2481084036661249,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle234 : {o : Orbit // OrbitValid o} :=
  ⟨cycle234, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle234_ok : OrbitValid cycle234 := checkedCycle234.property

private def cycle235 : Orbit := (5478756531373125, 2256216026394349, [
  (3496079,2245406244659087,1), (7559039,4657549936567037,1), (14042160,3358427544451999,1), (41238839,431080612364912,1),
  (56133000,4604254539839974,0), (75667079,4146199326972212,0), (94873680,3890649607499674,1), (115762079,4593444758104712,0),
  (119825039,1526831918639537,0), (126308160,2575748039970124,0), (127234800,1369179254648224,1), (128981160,3731132070395749,0),
  (153504839,2779119125810537,0), (165479879,3833127525179462,1), (175958039,5440229441048912,1), (182441160,4923786553415749,1),
  (183367800,3717217768093849,0), (185114160,600414052468249,1), (187933079,1015481309044712,0), (207567360,443878151571874,0),
  (228028079,1462726740177212,1), (238574160,1793068535488249,1), (244066079,4928878831454087,1), (280665000,3038895530876224,0),
  (284161079,5376124262586587,0), (294707160,4141107048933874,1), (295633800,2934538263611974,0), (297380160,5296491079359499,1),
  (340294079,3810765253622837,0), (349275359,492204154619687,1), (378036839,1996439621328662,1), (392931000,2256216026394349,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle235 : {o : Orbit // OrbitValid o} :=
  ⟨cycle235, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle235_ok : OrbitValid cycle235 := checkedCycle235.property

private def cycle236 : Orbit := (5478756531373125, 4469028106147624, [
  (2673000,145655605200124,0), (25174919,862569333578462,0), (29237879,3274713025486412,1), (41212919,4328721424855337,0),
  (75770640,2740672984504474,1), (85370879,1709354016522662,1), (137392200,4685196731194999,0), (168399000,555630583738249,1),
  (188036640,1957993480022599,0), (193525200,1554478713267499,1), (193573919,1645248838060337,0), (243291719,884931605135087,1),
  (280665000,5251707610629499,1), (281591640,4045138825307599,0), (299424719,4798329127544462,0), (305839919,3993287351505962,1),
  (309902879,926674512040787,1), (392931000,4469028106147624,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle236 : {o : Orbit // OrbitValid o} :=
  ⟨cycle236, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle236_ok : OrbitValid cycle236 := checkedCycle236.property


private def arc237_0 : List Point := [
  (3538199,2786496362159584,1), (9661799,5327575196078209,1), (23133719,9460122979742509,1), (26088599,853117413783709,1),
  (28333919,4829129296551634,0), (32455080,9473183220295943,1), (34156199,2199950773030084,0), (35273999,7451755291490584,1),
  (38578680,7694984883631193,1), (39463319,7232115947616634,1), (53751719,7587260639768884,0), (55890119,1042569164196634,1),
  (58174200,2605031356697918,1), (59875319,1981666718341384,1), (62830199,9239234412793459,0), (63957719,1531858022880259,0),
  (64297800,8115961274816543,0), (70081319,6645570358487134,0), (73959599,3924320558793709,0), (89569919,1512176866885759,0),
  (90386399,9740396783252209,1), (96752880,5809129445164193,1), (101515799,3139166178408334,1), (122472000,7516422587193668,0),
  (124066199,348242729469709,1), (126311519,4324254612237634,1), (128595600,7882085501935793,1), (130189799,316688061700084,0),
  (156929519,2451392272264009,0), (157745999,817850432158834,1), (157852919,1476792034027384,0), (159991319,4793862314926759,1),
  (161050680,1716303419751068,0), (163869599,786295764389209,0), (164997119,2940681130947634,0), (167174280,3368283085337318,1),
  (168058919,1424200921078009,1), (182347319,8210929367450884,1), (184485719,1666237891878634,1), (185409119,9267082659269509,0),
  (186769800,9855180316001168,1), (190609319,2920999974953134,1), (191425799,1287458134847959,0), (192893400,6361892978210918,1),
  (195615119,3640452292662259,0), (196431599,9296038707340459,1), (202555199,4547989286475709,0), (218981999,9077748760090084,1)
]

set_option maxRecDepth 4096 in
private def checkedArc237_0 : {xs : List Point // Path 9861761756471625 (0,6634748046571793,0) xs} :=
  ⟨arc237_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc237_0_ok : Path 9861761756471625 (0,6634748046571793,0) arc237_0 := checkedArc237_0.property

private def arc237_1 : List Point := [
  (219088919,9736690361958634,1), (225348480,9629100402216443,0), (228167399,3670763629918459,1), (231472080,9565991066677193,0),
  (236234999,5017596989164834,0), (249706919,9150144772829134,0), (251067600,5333582040306668,1), (251845319,2605453297256884,1),
  (254907119,3661606589075509,1), (257191200,1411522452235043,1), (258785399,2226673540226209,1), (262974719,4579667698040509,1),
  (266036519,4349504239015009,0), (282463319,6306630210941134,1), (283386719,9619752475518259,1), (286341599,155202408996709,0),
  (289403399,353811200252584,1), (293592719,1849260857504134,0), (295769880,5473165041264068,0), (310942919,4975647842600509,1),
  (314004719,3459167632730884,1), (315365400,5528478517707293,1), (316959599,9430418576338834,0), (317066519,227598421735759,0),
  (320021399,624810111685834,0), (321489000,3750280181042543,0), (331150799,1312707761625334,0), (352884719,4014276405324259,0),
  (353944080,8303804355892193,0), (358706999,8674226136586084,1), (360067680,3524200267257818,1), (360952319,2788476262882384,1),
  (385446719,6521207844336259,0), (385786800,9090443661819668,1), (386564519,4483884108013384,0), (389324999,3371185794361459,0),
  (408920519,6614634409693384,0), (411058919,69942934121134,1), (411875399,5725529348799334,0), (414120719,9701541231567259,1),
  (415044119,4867990740798259,1), (417998999,977479927934584,1), (418241880,8069928583011443,1), (419126519,6990815547025384,0),
  (422188319,5045563086874384,0), (424365480,717690992688818,1), (439538519,3884227569157009,0), (443961000,7633360473634043,1)
]

set_option maxRecDepth 4096 in
private def checkedArc237_1 : {xs : List Point // Path 9861761756471625 (218981999,9077748760090084,1) xs} :=
  ⟨arc237_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc237_1_ok : Path 9861761756471625 (218981999,9077748760090084,1) arc237_1 := checkedArc237_1.property

private def arc237_2 : List Point := [
  (444738719,539550636810259,0), (450084600,9285340139220293,1), (452806319,7460423249714509,0), (458929919,8286413082507634,1),
  (473218319,4353835271846134,0), (476173199,6894908213203084,0), (476280119,7553849815071634,0), (481480319,778994880473884,0),
  (482296799,5148264544307959,1), (482539680,6549736059286568,0), (493426199,690895190870959,1), (506898119,4823442974535259,0),
  (508258800,5684395699627793,0), (512914799,7134352456866709,1), (514382400,5621286364088543,0), (515976599,5617872246997084,0),
  (517920599,4423626772324834,0), (523227719,6454386194941759,0), (524044199,5249616605117959,0), (537516119,9382164388782259,0),
  (540470999,4634109075355834,0), (543639719,8493065220449884,0), (546837480,1599365533310693,0), (550783919,6955548565400509,1),
  (552961080,1965028448052818,1), (553845719,8869246357781884,1), (574150799,5103716778044959,1), (576396119,9079728660812884,1),
  (578340119,4884077434171009,0), (578680200,1528460338675418,1), (579457919,2417981447566759,0), (581401919,5082686225426884,1),
  (588341999,3417589717552084,0), (607830599,5573324480734084,1), (611135280,3938123262118193,1), (617258880,444835924327943,0),
  (618959999,5832449880392209,1), (636854400,4359099653303543,0), (642978000,9441257321140793,1), (648761519,6021901630805134,1),
  (669173519,8489352906594634,0), (675433080,9278286742895318,0), (681556680,5356227154823693,0), (696729719,8990515277053384,0),
  (701152200,4125223880422793,0), (707275800,6634748046571793,0)
]

set_option maxRecDepth 4096 in
private def checkedArc237_2 : {xs : List Point // Path 9861761756471625 (443961000,7633360473634043,1) xs} :=
  ⟨arc237_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc237_2_ok : Path 9861761756471625 (443961000,7633360473634043,1) arc237_2 := checkedArc237_2.property

private def cycle237 : Orbit := (9861761756471625, 6634748046571793, (arc237_0 ++ (arc237_1 ++ arc237_2)))

set_option maxRecDepth 4096 in
private lemma cycle237_ok : OrbitValid cycle237 :=
  ⟨by decide, by decide, (joinPath arc237_0_ok (joinPath arc237_1_ok arc237_2_ok rfl) rfl), by decide +kernel⟩

private def cycle238 : Orbit := (9861761756471625, 2071052131758758, [
  (4626839,8402740499558479,0), (34292160,7205924656340558,1), (38306639,8872348202247604,0), (64297800,7839987862817258,0),
  (96480839,1069064478512104,0), (98589960,4399415381771558,1), (128595600,5891023088811008,1), (130160639,1538672181201229,1),
  (166902239,7780927928804104,1), (192893400,3084513814242008,1), (218680679,6127752073197829,1), (227185560,5646752837135558,1),
  (231200039,2947495289268604,1), (279916679,4097116394376079,1), (282978479,7297130937601579,0), (286040279,7066967478576079,0),
  (291483360,4126560313410683,1), (355781160,9037951543906433,0), (359795639,3999936267231979,1), (380956079,5505939502443454,0),
  (385786800,2811658745881133,0), (387351839,213376134876979,0), (390413639,2555846177539729,1), (393475439,4469543969921104,1),
  (411574079,202899160218829,0), (420078960,1514947516242308,1), (450084600,7723049976376883,0), (451649639,953982748999354,0),
  (478933679,1142114565597079,0), (482267639,367437159869854,0), (485329439,1423590451688479,1), (509551679,8702241731813704,1),
  (514382400,200045948712758,1), (519009239,1893198154377604,0), (543231479,9171849434502829,0), (548674560,7050007474420058,1),
  (555750839,2561414648322604,1), (578680200,5540209429489883,1), (607529279,2194555543560454,1), (650666639,2715475673315479,0),
  (668765279,8739364870366204,0), (677270160,9154889430346808,1), (696321479,7954210489980829,0), (702445079,9208972573055329,0),
  (707275800,2071052131758758,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle238 : {o : Orbit // OrbitValid o} :=
  ⟨cycle238, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle238_ok : OrbitValid cycle238 := checkedCycle238.property


private def arc239_0 : List Point := [
  (210719,4119818863160074,1), (21432600,9803034680714423,1), (26270039,2256154811961124,1), (29331839,5456169355186624,1),
  (32393639,5226005896161124,0), (47362439,8721974349513499,0), (50424239,7205494139643874,0), (55323119,3407054602952074,1),
  (56888039,6814876226208124,1), (63011639,5925777057875749,1), (64297800,5502319079407298,0), (85730400,1422486152487548,1),
  (121185839,4982849338642249,1), (124309080,6341673242079323,1), (128595600,1409493053994173,0), (128806319,3028398589716574,1),
  (142278239,7160946373380874,1), (156362519,4815877711019449,1), (172896239,1857906031156249,1), (185483639,7867317204171499,1),
  (188606880,6536569719479948,1), (191607239,8693307036964624,0), (192893400,9322290036459548,0), (214326000,9530179612353548,0),
  (243317639,8569769481448249,0), (248216519,3913785444193699,1), (249781439,6892834817168374,1), (252904680,2872515944348198,0),
  (257191200,6515780761890548,1), (257401919,6224700819086824,1), (267812039,2440739306430499,0), (278623800,4579809086377673,1),
  (289584839,7330887852087874,1), (301491839,2910347009119624,0), (317202480,8641451675406698,1), (318637919,7195470892234699,0),
  (321489000,7996993990135298,1), (335171639,3379954711808749,1), (342921600,6918566815185173,0), (349255919,5322608552261074,1),
  (371913239,1904309954346874,0), (381500280,6692486901400448,0), (385786800,7763118217254548,1), (385997519,8134686297612949,0),
  (415118639,6898403287951249,1), (416615519,6261823957639324,1), (430087439,532609984831999,0), (444171719,5476669577253949,1)
]

set_option maxRecDepth 4096 in
private def checkedArc239_0 : {xs : List Point // Path 9861761756471625 (0,9166372854539048,0) xs} :=
  ⟨arc239_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc239_0_ok : Path 9861761756471625 (0,9166372854539048,0) arc239_0 := checkedArc239_0.property

private def arc239_1 : List Point := [
  (445798080,3885977626831448,1), (447233519,6532822869072574,0), (450084600,6242925693529673,0), (450295319,6731431660328449,1),
  (463767239,1002217687521124,0), (471517200,2591865016891298,0), (477851519,5946277279943074,1), (482478239,7837618693329499,1),
  (494385239,1273216598954374,1), (497447039,1471825390210249,1), (510034439,7052464312944124,0), (513096239,8108617604762749,0),
  (514382400,1292555167553798,1), (528065039,1742824301643499,0), (535815000,8789572998231173,0), (546776039,8578225307451874,1),
  (558683039,1156278712513999,1), (564806639,2411040795588499,0), (574393680,5133315082195448,0), (578680200,3631312896361298,1),
  (578890919,7355100388010449,0), (589301039,4857455626198249,1), (600112800,4696746972818048,1), (603385319,2941159214118199,1),
  (634003319,210752373581824,1), (637065119,3410766916807324,0), (638691480,3613122558470573,1), (642978000,8971476377138423,0),
  (664410600,2747782198811798,1), (669248039,4516953949808374,0), (675371639,2770310280913249,1), (698301119,5239081490517949,0),
  (702989280,8524513788966323,1), (704424719,4349982322185574,0), (707275800,9166372854539048,0)
]

set_option maxRecDepth 4096 in
private def checkedArc239_1 : {xs : List Point // Path 9861761756471625 (444171719,5476669577253949,1) xs} :=
  ⟨arc239_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc239_1_ok : Path 9861761756471625 (444171719,5476669577253949,1) arc239_1 := checkedArc239_1.property

private def cycle239 : Orbit := (9861761756471625, 9166372854539048, (arc239_0 ++ arc239_1))

set_option maxRecDepth 4096 in
private lemma cycle239_ok : OrbitValid cycle239 :=
  ⟨by decide, by decide, (joinPath arc239_0_ok arc239_1_ok rfl), by decide +kernel⟩


private def arc240_0 : List Point := [
  (12247319,12637451435014501,1), (13583160,13107582682181177,1), (13608000,2812736629740227,0), (17074919,13699458004763626,1),
  (19456319,14455945072600126,0), (21747960,3083716554030302,0), (21772800,2078935924352477,1), (22162799,10365534342744676,1),
  (34020000,10268300289033977,0), (37671480,12635835324874952,1), (45927000,13545448464585227,1), (47677799,2340749225645926,1),
  (50871359,10498842420247276,0), (56881559,4581276641873026,1), (60280319,6904479972045751,0), (62596800,15560822408668727,1),
  (62986799,9960273413546551,0), (65383319,3012737613792001,1), (72802800,7140057147009977,1), (73079399,10648151421613801,1),
  (76852800,3174608663138102,1), (79922160,7681417263757427,0), (86751000,13449547023324602,0), (88701480,4833789039091202,0),
  (89812919,219142870227376,1), (90695160,12926435515355552,0), (98998319,13652150555449501,0), (110224919,3946924699874251,0),
  (111107160,10377313334750552,1), (111925919,16227465172699876,1), (120771000,10153837278497102,1), (124237919,576428526454876,1),
  (125243399,2070987752164426,0), (128910960,3993233448566552,0), (130977000,15310859942415227,1), (137440919,1771096301380501,1),
  (137622359,10084300706411026,0), (141831000,5969774756482727,0), (144834480,6399148048054952,1), (151389000,2757051921911477,0),
  (152134319,5456677568498251,1), (152749919,10105240906416751,0), (167443319,6644618002178251,0), (171170399,10637151973153801,0),
  (174837960,9691635216375302,1), (175452480,16153252702724327,1), (178446359,3962076440127901,1), (179965800,4476471955868102,1)
]

set_option maxRecDepth 4096 in
private def checkedArc240_0 : {xs : List Point // Path 16436269594119375 (0,700842525420227,0) xs} :=
  ⟨arc240_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_0_ok : Path 16436269594119375 (0,700842525420227,0) arc240_0 := checkedArc240_0.property

private def arc240_1 : List Point := [
  (180242399,5385946531796926,0), (183708000,3485077916857727,1), (185473919,16047496518209251,1), (192958319,15056102479198876,1),
  (194221800,8526527804456852,0), (195249960,13574096789990927,0), (196975919,12107827991665501,0), (201058319,1562381766852001,1),
  (204120000,6652919073337727,1), (214326000,1805255897357102,1), (216076799,4688787739091551,0), (225280559,6929315155318651,1),
  (225867960,1889588930591552,0), (226573319,13546968329550751,1), (228476160,6439167053306177,0), (242902919,7096204287078001,1),
  (245692559,10657096984965526,0), (248346000,5655750323885852,0), (248994000,6879291651018977,1), (251812919,9046691306183626,0),
  (254194319,4800835454070751,0), (259200000,14894795983479602,0), (259297319,8055297267173251,1), (260253000,8218278082301477,1),
  (262003799,12540331542945301,1), (263314919,7250884031046751,1), (265015919,11670599915380501,1), (265197359,7120636811969776,0),
  (268758000,2392007726145227,1), (269406000,5759410304685227,1), (271207559,11207756873494276,0), (272224919,9201371050152376,1),
  (272409480,14764228601884952,1), (274606319,3526274363768251,1), (276922800,9519031609249352,1), (280972800,8412064793919977,0),
  (282000960,3454947939555302,0), (283726919,973980020794876,1), (287405399,7984566230471926,0), (290871000,4394594811393977,1),
  (291619559,14220918286005526,1), (292508399,6951305540760676,0), (294815160,3871483303424927,0), (297470880,6219238319181077,1),
  (301077000,12410099143854602,1), (301384800,9436044698993102,0), (302827799,14278931865154051,0), (304454160,13942853299612427,0)
]

set_option maxRecDepth 4096 in
private def checkedArc240_1 : {xs : List Point // Path 16436269594119375 (179965800,4476471955868102,1) xs} :=
  ⟨arc240_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_1_ok : Path 16436269594119375 (179965800,4476471955868102,1) arc240_1 := checkedArc240_1.property

private def arc240_2 : List Point := [
  (305839919,4119134814826126,0), (307676880,8517779314556702,1), (315333000,23885398323977,0), (319157399,6398926988410051,0),
  (320533319,7804716081943876,1), (321489000,7717115711842727,0), (322824960,14078352755329052,0), (324550919,9858784514359876,1),
  (325539000,7324769313648977,1), (326251919,10705398313015501,0), (329653919,5967042156106126,0), (332002800,12758565599441852,1),
  (333332399,114460857341926,1), (333736319,9714004274005126,0), (339569399,12985190486599426,0), (345845160,13220327028896177,1),
  (345951000,4775647133043977,1), (353467800,14966852191828727,1), (359981399,10996008979161301,1), (372360359,2573052339288526,0),
  (375921000,9018487957766477,0), (380393399,3289864134638176,1), (384085800,3282344332429352,0), (384475799,7036826252537176,1),
  (386127000,16319371873091477,0), (387828000,2290950293418977,0), (389778480,3679878149084327,0), (390889919,7860322222283626,0),
  (391205160,8826047369126177,0), (394427880,11261797972562327,1), (394568399,6295463426333176,0), (398782559,13961056316138026,0),
  (399984480,5978419144459952,0), (401411160,9695347530230552,0), (407284319,8819415202378876,0), (412184160,9223402444743677,1),
  (418446000,12045054948088352,0), (419781960,3399263231726552,1), (420083399,9704604983404426,0), (429987960,10700147147051552,1),
  (430402799,14888370056390926,1), (435796319,1911957988221376,1), (446732399,16298430602410051,0), (450399960,8151024966446552,0),
  (453114000,12116747781800852,0), (454008359,13196457155062276,0), (458929919,10281575814541126,0), (460630800,12303267000686852,1)
]

set_option maxRecDepth 4096 in
private def checkedArc240_2 : {xs : List Point // Path 16436269594119375 (304454160,13942853299612427,0) xs} :=
  ⟨arc240_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_2_ok : Path 16436269594119375 (304454160,13942853299612427,0) arc240_2 := checkedArc240_2.property

private def arc240_3 : List Point := [
  (466138919,3524624446499251,1), (466323480,8413078314528077,1), (470972880,273348961022327,0), (471226799,190700784480301,1),
  (473526000,13140727686873977,1), (474238919,6467173328271751,1), (474579000,13610413957052102,1), (476329799,2015921763311551,0),
  (479341919,2575430970018001,0), (483732000,4719962425215227,1), (491248800,10623444981186227,1), (492659399,4855223143601926,0),
  (495298800,3084894411636227,0), (496326960,271638808678427,0), (496741799,8602185261500926,0), (498052919,8315080669551751,0),
  (499935359,324008861982901,1), (501590880,5025110695742327,0), (506962919,10265567688657376,1), (507147480,12604899376081202,1),
  (509141160,14265962098124927,1), (512065919,11376168250353001,0), (514447319,9274173649647001,0), (518464919,7755139996384876,1),
  (520165919,740929206548626,0), (522547319,10072861280012626,1), (525916800,15697480734848102,1), (527650319,16185804761657626,1),
  (528986160,3768019741348052,1), (529553160,1712154077621177,0), (534859319,8714232976480126,1), (536122800,7276715473189352,1),
  (538876919,6480578906082376,1), (539759160,9013037992946177,0), (540759359,4921090852734151,0), (543979919,11164281553456126,1),
  (548062319,3477316997185126,1), (549398160,11223583400641802,1), (550071000,13586205349503977,0), (555271319,7439671886177626,1),
  (556534800,2583732041177477,1), (557562960,15492125615203427,1), (557587800,909557059948727,1), (560171160,6463915812341177,0),
  (560989919,6052631614435501,1), (563280480,14170258385044952,1), (566092919,5019370924724251,1), (566274359,14761816164026026,0)
]

set_option maxRecDepth 4096 in
private def checkedArc240_3 : {xs : List Point // Path 16436269594119375 (460630800,12303267000686852,1) xs} :=
  ⟨arc240_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_3_ok : Path 16436269594119375 (460630800,12303267000686852,1) arc240_3 := checkedArc240_3.property

private def arc240_4 : List Point := [
  (568474319,5061237575425126,1), (570483000,11037083168898977,1), (572284559,1698046214295526,1), (574307399,8332423788019426,0),
  (575683319,11167453715824501,1), (584803919,10759020624258001,0), (586686359,16345736742266026,1), (588482399,12052643496850051,0),
  (592696559,8284309712484901,0), (596095319,12751374294064501,0), (598411800,99035201552477,1), (601198319,11718113604353251,0),
  (602461800,16142958397478102,1), (606916919,14618795835424876,0), (608753880,12366211344499202,1), (613108559,6295128205046776,1),
  (613997399,4027858379751301,0), (615737160,15087483404981177,0), (625943160,15956783566085552,1), (627510359,10223512475982901,1),
  (632772000,16007949988567727,1), (634409399,2038676872313176,0), (634537919,5872662959944876,1), (636149160,11109120390104927,1),
  (639640919,11270986024454251,0), (656586000,409013408465852,1), (657128160,2216410042959302,1), (660052919,9996424934151751,1),
  (664725960,4967715835569677,1), (666792000,7709897323790852,0), (667334160,13805016461098052,1), (671554919,11773719744693001,1),
  (690655799,15073985749153426,0), (690855480,14674514350383077,1), (695368800,4426974437798102,1), (695645399,8934299858440051,1),
  (699111000,3435580398787727,1), (701061480,9826851174402452,0), (703258319,11062271489925751,0), (709624800,8477030286386852,0),
  (711267480,14983873838320577,1), (716461319,5825355510630751,1), (719523000,15893486978030852,1), (721160399,7341098495561926,0),
  (721288919,15462807086007376,1), (722900160,5277694042483052,1), (726122880,11286546731597327,0), (734491919,7367409438169876,1)
]

set_option maxRecDepth 4096 in
private def checkedArc240_4 : {xs : List Point // Path 16436269594119375 (566274359,14761816164026026,0) xs} :=
  ⟨arc240_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_4_ok : Path 16436269594119375 (566274359,14761816164026026,0) arc240_4 := checkedArc240_4.property

private def arc240_5 : List Point := [
  (736873319,7409276088870751,1), (749185319,8194509036745126,0), (762388319,9389176811670751,0), (763724160,6611033435493677,1),
  (763749000,14181697811443352,0), (764291160,15274474028801177,1), (764397000,12546757470033977,0), (771913800,2013970431885602,1),
  (774497160,3280606681464302,1), (784161000,913269373803977,0), (788633399,2810356928335051,1), (800830919,4654326728958001,1),
  (802667880,3871199805735452,1), (814148399,6934118902541926,0), (814779000,13525855697015852,0), (815524319,12627630498889501,0),
  (816480000,926674951614602,0), (819541919,10393976428491751,1), (819857160,8176392444457427,1), (821242919,8382108558604876,0),
  (826686000,5369077198397102,1), (830630160,4845965690428052,0), (833554919,591896500851751,0), (836892000,14813822365128977,1),
  (838642799,2260315758782176,0), (840269160,4912649846716802,1), (843491880,7348400450152952,0), (847098000,11395400023419602,0),
  (848863919,16072245277244251,0), (851148000,2427608619598352,1), (857611800,580316899352,0), (858639960,7906630970975927,0),
  (861354000,15445455872008352,1), (862066919,10120708880813626,1), (869147399,15966041019259426,0), (870912000,15091214705979602,0),
  (878023800,13173107313278102,1), (879466799,4713536498126551,1), (881660160,8477846078814302,1), (881766000,12181713274267727,0),
  (891972000,13051013435372102,0), (893773559,10208525727456151,1), (894790919,3199796984164876,0), (895796399,6123597044145676,0),
  (901530000,1977466012308977,1), (902178000,8203350259391477,1), (904981799,5264196386655301,0), (915387480,4499680792118702,1)
]

set_option maxRecDepth 4096 in
private def checkedArc240_5 : {xs : List Point // Path 16436269594119375 (734491919,7367409438169876,1) xs} :=
  ⟨arc240_5, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_5_ok : Path 16436269594119375 (734491919,7367409438169876,1) arc240_5 := checkedArc240_5.property

private def arc240_6 : List Point := [
  (917584319,10542547550190751,1), (921942000,8003788837331477,0), (923643000,9697016434642727,0), (923950800,12439925326866227,1),
  (925593480,16088287210257452,1), (930242880,3660835353937952,0), (935184960,8352108633605927,1), (935486399,14682199144318801,0),
  (940448880,8103237600720452,1), (944362800,15607766483346227,1), (948817919,8276926332706126,0), (954568800,10760103307365602,1),
  (955596960,5802986453000927,0), (961129919,1201334692088626,0), (967528919,14016576032239876,0), (969411359,13171708396027276,0),
  (974980800,11784083212438727,0), (978050160,16290891813058052,1), (982547399,9282157415987551,1), (983923319,14975669012335126,0),
  (986239800,13123069643721227,0), (988281000,4006864253178977,1), (989823359,11182526888589151,1), (991932480,6374399289019952,1),
  (996722399,139209616376926,1), (1000936559,4946320837639276,1), (1002959399,13009939245634426,0), (1004335319,13701107922032626,1),
  (1008693000,7174705409658977,0), (1010053919,12314067650290501,0), (1013455919,11148813579059251,0), (1023371399,14593859823874426,1),
  (1027063800,878621111154977,1), (1027453799,3333793181925301,1), (1028474399,13560599134163176,1), (1031113800,13349442221402477,0),
  (1032141960,14823909121258427,1), (1041319800,4928676959743727,1), (1041760559,14545745748339901,0), (1042649399,3703030917416926,1),
  (1052968799,1740591819047176,1), (1054595160,8875544887196177,0), (1057817880,8452813822089827,0), (1058362319,5200449344997001,1),
  (1061731800,235693527731852,1), (1069298399,6723754450744426,0), (1070674319,4556441458600126,0), (1071937800,9680438694463727,0)
]

set_option maxRecDepth 4096 in
private def checkedArc240_6 : {xs : List Point // Path 16436269594119375 (915387480,4499680792118702,1) xs} :=
  ⟨arc240_6, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_6_ok : Path 16436269594119375 (915387480,4499680792118702,1) arc240_6 := checkedArc240_6.property

private def arc240_7 : List Point := [
  (1073380799,7612234900100926,1), (1074691919,10183611976694251,0), (1075680000,8689044655453352,0), (1076574359,48678917718526,0),
  (1079794919,15581935041203626,0), (1081677359,14737067404991026,1), (1082143800,6262016352754352,1), (1083196800,2443980120118727,1),
  (1083877319,1463386730712001,0), (1088704919,1096152466189876,0), (1092349800,699732759638102,1), (1093377960,5747301745172177,1),
  (1095444000,4916381147715227,0), (1105650000,12931885480175852,0), (1108099559,7544940536314276,1), (1115856000,3796499801381477,0),
  (1116601319,15266466930996376,1), (1119307799,6173713281191551,1), (1120618919,1598886186428626,1), (1122319919,13879426659254251,1),
  (1129528919,3549373205534251,0), (1134616799,15222478303363426,0), (1142731919,14034106403223001,1), (1142913359,4481800379862901,0),
  (1145113319,8359009716838876,1), (1148482800,2265091768601852,1), (1151552160,13918104540577427,1), (1152119160,15435340962528677,0),
  (1159716960,14613544669460927,1), (1161442919,3337486508637376,1), (1164980880,14364673636575452,1), (1168894800,5432932925081852,0),
  (1169922960,2619677322124052,1), (1170224399,13602534531416926,1), (1175455919,7113194506574251,1), (1178793000,700842525420227,1)
]

set_option maxRecDepth 4096 in
private def checkedArc240_7 : {xs : List Point // Path 16436269594119375 (1071937800,9680438694463727,0) xs} :=
  ⟨arc240_7, checkPathQM_sound (by decide +kernel)⟩

private lemma arc240_7_ok : Path 16436269594119375 (1071937800,9680438694463727,0) arc240_7 := checkedArc240_7.property

private def cycle240 : Orbit := (16436269594119375, 700842525420227, (arc240_0 ++ (arc240_1 ++ (arc240_2 ++ (arc240_3 ++ (arc240_4 ++ (arc240_5 ++ (arc240_6 ++ arc240_7))))))))

set_option maxRecDepth 4096 in
private lemma cycle240_ok : OrbitValid cycle240 :=
  ⟨by decide, by decide, (joinPath arc240_0_ok (joinPath arc240_1_ok (joinPath arc240_2_ok (joinPath arc240_3_ok (joinPath arc240_4_ok (joinPath arc240_5_ok (joinPath arc240_6_ok arc240_7_ok rfl) rfl) rfl) rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc241_0 : List Point := [
  (157852919,39937592755723163,0), (162032519,15505323208287413,0), (163976519,26627091427724288,0), (166114919,9490137324830663,0),
  (168058919,1317154281605663,1), (218680679,9481893631047338,1), (222225239,611217536191763,1), (249706919,3213527942662538,1),
  (253886519,2363732160702413,1), (280059239,38310795934548638,1), (280324919,13840026353315663,1), (283461239,34727381865939263,0),
  (288586919,39132963459001913,0), (314079239,11052100254082388,0), (458929919,4723202243797538,0), (509551679,6456357839018588,1),
  (513096239,29743600515266138,1), (518221919,42724627113956288,1), (520165919,28120060316510663,1), (540169679,47096913769367963,1),
  (540312239,3220149217798013,0), (548839919,19049345502099413,1), (601405679,31904269316757338,1), (601813919,6433960212091913,1),
  (607937519,16705932649568663,0), (610250879,8866680729368963,0), (632166239,13661031935688638,1), (632431919,40642932388220663,1),
  (774392519,26512333789103663,0), (776070839,49241704081332263,0), (800422679,27013295812465463,0), (806954519,13958820396683663,1),
  (811036919,16519079518854413,0), (834585239,37344563133890513,0), (835628519,41333746856189288,0), (839710919,35318560972732538,1),
  (839885879,36040818149798963,0)
]

set_option maxRecDepth 4096 in
private def checkedArc241_0 : {xs : List Point // Path 49308808782358125 (0,1,0) xs} :=
  ⟨arc241_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc241_0_ok : Path 49308808782358125 (0,1,0) arc241_0 := checkedArc241_0.property

private def arc241_1 : List Point := [
  (861658679,7532928857041088,1), (861801239,12964973087829263,1), (862066919,14220538523478788,0), (870503879,25228704046383338,0),
  (900946919,26557500274342538,0), (953512679,9398366569304213,1), (953920919,39668450001217538,1), (958100519,8804596699561163,0),
  (959778839,18670799483348513,1), (962182919,15652578324545663,0), (1097559839,9677719169005388,1), (1101907919,2774237469791288,0),
  (1128443519,2265031752646163,0), (1152937919,34777476496925663,0), (1158795839,26642993487497888,0), (1183555919,34684668650544413,0),
  (1187735519,44554179125618663,0), (1189413839,11543156881268513,0), (1213908239,29048572865699888,1), (1220031839,17881932789107888,1),
  (1224379919,10978451089893788,1), (1244791919,43074497963409413,0), (1250915519,12613106624155538,1), (1275409919,32262383859993788,0),
  (1278546239,3840930590259263,1), (1281267839,6977010839311013,1), (1419048839,34429571798884763,0), (1423396919,27526090099670663,0),
  (1443543239,32640236520654263,0), (1443808919,1737883185200663,1), (1447988519,3031948654647413,0), (1449666839,25761318946876013,1),
  (1449932519,12009855622677413,0), (1452070919,44181710302141913,1), (1474426919,35946855361329413,0), (1478606519,43672504584996788,0),
  (1482863879,34091853375792713,1), (1505044919,42285631269168788,0), (1508181239,13864177999434263,1), (1515250919,3665192795051288,1),
  (1539842519,28479860132386163,0), (1541786519,13875293334940538,1), (1543924919,46047148014405038,0), (1545868919,29298719965552538,1),
  (1566015239,17261976375281138,0), (1574542919,3077115139886288,0), (1601078519,4711770674148038,0), (1607104919,9818353010128163,1)
]

set_option maxRecDepth 4096 in
private def checkedArc241_1 : {xs : List Point // Path 49308808782358125 (839885879,36040818149798963,0) xs} :=
  ⟨arc241_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc241_1_ok : Path 49308808782358125 (839885879,36040818149798963,0) arc241_1 := checkedArc241_1.property

private def arc241_2 : List Point := [
  (1738859519,23588886628094288,1), (1742941919,21861423247451288,0), (1765297919,24345874563673163,0), (1768434239,45233230076296763,0),
  (1771421519,36761708252556788,0), (1804177919,10956501297654413,1), (1826125679,11041065450252338,0), (1836739919,45567935436185663,0),
  (1857151919,11204283516088163,0), (1861331519,21073793991162413,1), (1863009839,37371580529170388,0), (1863275519,12900810947937413,0),
  (1887504239,5568187731243638,1), (1891949519,5973957384933038,1), (1893627839,43710356437009763,0), (1893893519,38534338118438663,1),
  (1918122239,29057853650338013,0), (1921524239,40481468341576763,0), (1922567519,12312733292772413,0), (1924245839,41473687339221638,1),
  (2086521239,47842161757903013,1), (2095223879,30091835196760838,1), (2116996679,3727807155409838,1), (2127610919,44686260895563788,1),
  (2148022919,12466470226873163,1), (2156459879,10611468241336463,1), (2178375239,34700570710318013,0), (2213438519,4999474997929913,0),
  (2219464919,5818334831096288,1), (2239876919,7900324184915663,0), (2244056519,30633002168431163,1), (2248313879,12476905953599588,1),
  (2250082919,5725526984715038,0), (2381837519,23783783105494913,1), (2383781519,9179216308049288,0), (2385919919,41351070987513788,0),
  (2407867679,7133855117601713,0), (2411412239,47571987805104263,0), (2416712879,31261214061164588,0), (2418481919,24509835092280038,1)
]

set_option maxRecDepth 4096 in
private def checkedArc241_2 : {xs : List Point // Path 49308808782358125 (1607104919,9818353010128163,1) xs} :=
  ⟨arc241_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc241_2_ok : Path 49308808782358125 (1607104919,9818353010128163,1) arc241_2 := checkedArc241_2.property

private def arc241_3 : List Point := [
  (2473691519,29936943320571788,1), (2477773919,36784924945556288,0), (2534927519,46902217639064288,1), (2561365919,17645148054946913,1),
  (2705004839,32675503502279138,1), (2705270519,8204733921046163,0), (2729499239,872110704352388,1), (2732901239,8008002892777388,1),
  (2763519239,35785391314685513,0), (2768644919,16608499142272538,1), (2768819879,6611450062304588,1), (2795180519,5379987168093038,0),
  (2796858839,28109357460321638,1), (2799262919,46529748815587538,0), (2799437879,6518642215923338,1), (2821353239,11312993422243013,0),
  (2821618919,38294893874775038,0), (2824755239,9873440605040513,1), (2851971239,11220185575861763,1), (2852236919,44633669782614413,0),
  (2855373239,16212216512879888,1), (2860673879,14908471528788338,0), (2885991239,13975547415091763,0), (2887034519,30827898645831788,0),
  (2888978519,16223331848386163,1), (2891116919,48395186527850663,0), (2893060919,31646758478998163,0), (3026493839,31701021115276013,1),
  (3050845679,5184890343595463,0), (3054390239,32759855522656763,0), (3057377519,35007639955951163,0), (3059515919,17870685853057538,0),
  (3061459919,1122257804205038,0), (3087729839,7932931657037888,1), (3116669519,25844117295158663,1), (3122695919,30950699631138788,0),
  (3143107919,37320411487771913,0), (3181987919,36794205730194413,1), (3182162879,3214682884750838,1), (3208523519,23421832504608038,0)
]

set_option maxRecDepth 4096 in
private def checkedArc241_3 : {xs : List Point // Path 49308808782358125 (2418481919,24509835092280038,1) xs} :=
  ⟨arc241_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc241_3_ok : Path 49308808782358125 (2418481919,24509835092280038,1) arc241_3 := checkedArc241_3.property

private def arc241_4 : List Point := [
  (3347982839,24294954974052263,0), (3350561879,21998990992315838,1), (3372334679,29936742973474838,0), (3372477239,35368787204263013,1),
  (3375879239,3915176867364263,0), (3376922519,42206140612173038,0), (3402952679,21268490121466088,0), (3407540519,27106304005943663,0),
  (3409218839,15533894275662263,0), (3409484519,10357875957091163,0), (3411797879,6806346539705213,1), (3413566919,8630412576448163,1),
  (3439836839,13297225177874138,1), (3444184919,6393743478660038,1), (3464331239,11507889899643638,0), (3473033879,32347065863825213,1),
  (3474802919,47034299409009413,0), (3494949239,37141417070144888,0), (3501338519,18654897423574913,1), (3531690839,38745136655612888,0),
  (3534269879,40736895176690213,0), (3536379000,1,0)
]

set_option maxRecDepth 4096 in
private def checkedArc241_4 : {xs : List Point // Path 49308808782358125 (3208523519,23421832504608038,0) xs} :=
  ⟨arc241_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc241_4_ok : Path 49308808782358125 (3208523519,23421832504608038,0) arc241_4 := checkedArc241_4.property

private def cycle241 : Orbit := (49308808782358125, 1, (arc241_0 ++ (arc241_1 ++ (arc241_2 ++ (arc241_3 ++ arc241_4)))))

set_option maxRecDepth 4096 in
private lemma cycle241_ok : OrbitValid cycle241 :=
  ⟨by decide, by decide, (joinPath arc241_0_ok (joinPath arc241_1_ok (joinPath arc241_2_ok (joinPath arc241_3_ok arc241_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

set_option maxRecDepth 4096 in
private def cycles : List Orbit :=
  [cycle0, cycle1, cycle2, cycle3, cycle4, cycle5, cycle6, cycle7, cycle8, cycle9, cycle10, cycle11, cycle12, cycle13, cycle14, cycle15, cycle16, cycle17, cycle18, cycle19, cycle20, cycle21, cycle22, cycle23, cycle24, cycle25, cycle26, cycle27, cycle28, cycle29, cycle30, cycle31, cycle32, cycle33, cycle34, cycle35, cycle36, cycle37, cycle38, cycle39, cycle40, cycle41, cycle42, cycle43, cycle44, cycle45, cycle46, cycle47, cycle48, cycle49, cycle50, cycle51, cycle52, cycle53, cycle54, cycle55, cycle56, cycle57, cycle58, cycle59, cycle60, cycle61, cycle62, cycle63, cycle64, cycle65, cycle66, cycle67, cycle68, cycle69, cycle70, cycle71, cycle72, cycle73, cycle74, cycle75, cycle76, cycle77, cycle78, cycle79, cycle80, cycle81, cycle82, cycle83, cycle84, cycle85, cycle86, cycle87, cycle88, cycle89, cycle90, cycle91, cycle92, cycle93, cycle94, cycle95, cycle96, cycle97, cycle98, cycle99, cycle100, cycle101, cycle102, cycle103, cycle104, cycle105, cycle106, cycle107, cycle108, cycle109, cycle110, cycle111, cycle112, cycle113, cycle114, cycle115, cycle116, cycle117, cycle118, cycle119, cycle120, cycle121, cycle122, cycle123, cycle124, cycle125, cycle126, cycle127, cycle128, cycle129, cycle130, cycle131, cycle132, cycle133, cycle134, cycle135, cycle136, cycle137, cycle138, cycle139, cycle140, cycle141, cycle142, cycle143, cycle144, cycle145, cycle146, cycle147, cycle148, cycle149, cycle150, cycle151, cycle152, cycle153, cycle154, cycle155, cycle156, cycle157, cycle158, cycle159, cycle160, cycle161, cycle162, cycle163, cycle164, cycle165, cycle166, cycle167, cycle168, cycle169, cycle170, cycle171, cycle172, cycle173, cycle174, cycle175, cycle176, cycle177, cycle178, cycle179, cycle180, cycle181, cycle182, cycle183, cycle184, cycle185, cycle186, cycle187, cycle188, cycle189, cycle190, cycle191, cycle192, cycle193, cycle194, cycle195, cycle196, cycle197, cycle198, cycle199, cycle200, cycle201, cycle202, cycle203, cycle204, cycle205, cycle206, cycle207, cycle208, cycle209, cycle210, cycle211, cycle212, cycle213, cycle214, cycle215, cycle216, cycle217, cycle218, cycle219, cycle220, cycle221, cycle222, cycle223, cycle224, cycle225, cycle226, cycle227, cycle228, cycle229, cycle230, cycle231, cycle232, cycle233, cycle234, cycle235, cycle236, cycle237, cycle238, cycle239, cycle240, cycle241]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem cycles_valid : ∀ o ∈ cycles, OrbitValid o :=
    (valid_append (valid_append (valid_append (valid_append (valid_cons cycle0_ok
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
    valid_empty))))))))))))))) (valid_cons cycle15_ok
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
    valid_empty)))))))))))))))) (valid_append (valid_cons cycle30_ok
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
    valid_empty))))))))))))))) (valid_cons cycle45_ok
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
    valid_empty))))))))))))))))) (valid_append (valid_append (valid_cons cycle60_ok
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
    valid_empty))))))))))))))) (valid_cons cycle75_ok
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
    valid_empty)))))))))))))))) (valid_append (valid_cons cycle90_ok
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
    valid_empty))))))))))))))) (valid_cons cycle105_ok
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
    valid_empty))))))))))))))))))) (valid_append (valid_append (valid_append (valid_cons cycle121_ok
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
    (valid_cons cycle132_ok
    (valid_cons cycle133_ok
    (valid_cons cycle134_ok
    (valid_cons cycle135_ok
    valid_empty))))))))))))))) (valid_cons cycle136_ok
    (valid_cons cycle137_ok
    (valid_cons cycle138_ok
    (valid_cons cycle139_ok
    (valid_cons cycle140_ok
    (valid_cons cycle141_ok
    (valid_cons cycle142_ok
    (valid_cons cycle143_ok
    (valid_cons cycle144_ok
    (valid_cons cycle145_ok
    (valid_cons cycle146_ok
    (valid_cons cycle147_ok
    (valid_cons cycle148_ok
    (valid_cons cycle149_ok
    (valid_cons cycle150_ok
    valid_empty)))))))))))))))) (valid_append (valid_cons cycle151_ok
    (valid_cons cycle152_ok
    (valid_cons cycle153_ok
    (valid_cons cycle154_ok
    (valid_cons cycle155_ok
    (valid_cons cycle156_ok
    (valid_cons cycle157_ok
    (valid_cons cycle158_ok
    (valid_cons cycle159_ok
    (valid_cons cycle160_ok
    (valid_cons cycle161_ok
    (valid_cons cycle162_ok
    (valid_cons cycle163_ok
    (valid_cons cycle164_ok
    (valid_cons cycle165_ok
    valid_empty))))))))))))))) (valid_cons cycle166_ok
    (valid_cons cycle167_ok
    (valid_cons cycle168_ok
    (valid_cons cycle169_ok
    (valid_cons cycle170_ok
    (valid_cons cycle171_ok
    (valid_cons cycle172_ok
    (valid_cons cycle173_ok
    (valid_cons cycle174_ok
    (valid_cons cycle175_ok
    (valid_cons cycle176_ok
    (valid_cons cycle177_ok
    (valid_cons cycle178_ok
    (valid_cons cycle179_ok
    (valid_cons cycle180_ok
    valid_empty))))))))))))))))) (valid_append (valid_append (valid_cons cycle181_ok
    (valid_cons cycle182_ok
    (valid_cons cycle183_ok
    (valid_cons cycle184_ok
    (valid_cons cycle185_ok
    (valid_cons cycle186_ok
    (valid_cons cycle187_ok
    (valid_cons cycle188_ok
    (valid_cons cycle189_ok
    (valid_cons cycle190_ok
    (valid_cons cycle191_ok
    (valid_cons cycle192_ok
    (valid_cons cycle193_ok
    (valid_cons cycle194_ok
    (valid_cons cycle195_ok
    valid_empty))))))))))))))) (valid_cons cycle196_ok
    (valid_cons cycle197_ok
    (valid_cons cycle198_ok
    (valid_cons cycle199_ok
    (valid_cons cycle200_ok
    (valid_cons cycle201_ok
    (valid_cons cycle202_ok
    (valid_cons cycle203_ok
    (valid_cons cycle204_ok
    (valid_cons cycle205_ok
    (valid_cons cycle206_ok
    (valid_cons cycle207_ok
    (valid_cons cycle208_ok
    (valid_cons cycle209_ok
    (valid_cons cycle210_ok
    valid_empty)))))))))))))))) (valid_append (valid_cons cycle211_ok
    (valid_cons cycle212_ok
    (valid_cons cycle213_ok
    (valid_cons cycle214_ok
    (valid_cons cycle215_ok
    (valid_cons cycle216_ok
    (valid_cons cycle217_ok
    (valid_cons cycle218_ok
    (valid_cons cycle219_ok
    (valid_cons cycle220_ok
    (valid_cons cycle221_ok
    (valid_cons cycle222_ok
    (valid_cons cycle223_ok
    (valid_cons cycle224_ok
    (valid_cons cycle225_ok
    valid_empty))))))))))))))) (valid_cons cycle226_ok
    (valid_cons cycle227_ok
    (valid_cons cycle228_ok
    (valid_cons cycle229_ok
    (valid_cons cycle230_ok
    (valid_cons cycle231_ok
    (valid_cons cycle232_ok
    (valid_cons cycle233_ok
    (valid_cons cycle234_ok
    (valid_cons cycle235_ok
    (valid_cons cycle236_ok
    (valid_cons cycle237_ok
    (valid_cons cycle238_ok
    (valid_cons cycle239_ok
    (valid_cons cycle240_ok
    (valid_cons cycle241_ok
    valid_empty))))))))))))))))))))

private def lifts : List ℕ := [141645, 157269, 158363, 159945, 160545, 166719, 166763, 169395, 185619, 185745, 187635, 188349, 195113, 195195, 338753, 340095, 348285, 355845, 357653, 365295, 366585, 367103, 374663, 376553, 377895, 384195, 386085, 393645, 394613, 395453, 536685, 537945, 544845, 545813, 546735, 556845, 563619, 566895, 573195, 574485, 575003, 575085, 582563, 583935, 584453, 584535, 592013, 593063, 593385, 593903, 735135, 735735, 736395, 743169, 744263, 745899, 746445, 763485, 764745, 782385, 790545, 934103, 941619, 942713, 943635, 944295, 944895, 953003, 961935, 963795, 970095, 982095, 982149, 990285, 1140195, 1141485, 1142085, 1142745, 1143345, 1158969, 1160063, 1168545, 1169835, 1177913, 1177995, 1178963, 1180545, 1188413, 1330485, 1331003, 1338519, 1340535, 1341795, 1349063, 1349385, 1350645, 1350699, 1357419, 1357463, 1357545, 1360149, 1369545, 1385769, 1385895, 1387185, 1387703, 1388445, 1529453, 1530795, 1537013, 1537095, 1538385, 1538903, 1538985, 1539645, 1546545, 1547835, 1549149, 1555995, 1556963, 1559145, 1566735, 1567335, 1567995, 1568595, 1574813, 1577445, 1585635, 1587495, 1735463, 1738149, 1744869, 1748145, 1754445, 1757049, 1763813, 1774635, 1776495, 1782795, 1784085, 1785399, 1785945, 1926353, 1926435, 1933913, 1934963, 1944413, 1945995, 1946049, 1954185, 1954703, 1955445, 1955499, 1962263, 1962345, 1963313, 1971713, 1971795, 1972763, 1974399, 1982213, 1982535, 1983135, 1983795, 1984395, 2124803, 2125599, 2132319, 2132363, 2133413, 2133735, 2141769, 2143185, 2143703, 2143785, 2144499, 2145045, 2153153, 2154495, 2160713, 2163399, 2163945, 2170163, 2172135, 2181503, 2182299]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [141645, 157269, 158363, 159945, 160545, 166719, 166763, 169395, 185619, 185745, 187635, 188349, 195113, 195195, 338753, 340095]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows23 cycles batch0 [
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,0,7), (199,0,10), (226,0,5), (117,0,5), (167,0,3), (149,0,3), (211,0,5), (13,0,3), (74,0,7), (72,0,3), (210,0,90), (164,0,53), (161,0,59), (160,0,133), (240,0,143), (222,0,195), (237,0,100), (225,0,30), (241,0,15), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,0,11), (200,0,21), (227,0,8), (118,0,2), (168,0,2), (150,0,6), (212,0,2), (14,0,2), (75,0,2), (72,139,75), (210,106,224), (165,0,18), (162,0,23), (160,344,202), (240,297,79), (223,0,10), (238,0,32), (225,244,7), (241,0,16), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,0,8), (201,0,21), (228,0,11), (119,0,3), (169,0,4), (151,0,9), (213,0,6), (15,0,2), (76,0,3), (73,0,91), (210,114,240), (166,0,48), (163,0,45), (160,112,341), (240,219,370), (224,0,21), (239,0,60), (225,24,63), (241,0,17), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,0,11), (202,0,32), (229,0,13), (120,0,9), (170,0,8), (152,0,6), (214,0,6), (16,0,6), (77,0,6), (72,190,166), (210,286,19), (164,13,105), (161,23,121), (160,111,349), (240,38,220), (222,92,131), (237,13,124), (225,139,186), (241,0,18), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,0,12), (203,0,34), (230,0,13), (121,0,12), (171,0,14), (153,0,9), (215,0,12), (17,0,3), (78,0,10), (72,216,198), (210,72,191), (164,128,23), (161,203,93), (160,205,57), (240,93,260), (222,3,41), (237,58,18), (225,65,103), (241,0,19), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,0,5), (204,0,5), (231,0,21), (122,0,4), (172,0,3), (154,0,13), (216,0,9), (18,0,2), (79,0,5), (72,243,43), (210,348,79), (165,13,44), (162,57,31), (160,61,347), (240,162,327), (223,1,17), (238,7,41), (225,135,183), (241,0,20), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,11,3), (204,8,12), (231,44,18), (123,0,9), (173,0,9), (154,19,24), (216,11,19), (19,0,11), (80,0,8), (73,97,16), (210,247,359), (166,7,65), (163,44,104), (160,155,56), (240,173,334), (224,54,88), (239,77,58), (225,54,99), (241,0,21), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,0,3), (205,0,6), (232,0,14), (124,0,11), (174,0,12), (155,0,9), (217,0,6), (20,0,3), (81,0,8), (72,25,133), (210,145,257), (164,75,190), (161,21,140), (160,213,134), (240,280,68), (222,94,164), (237,41,5), (225,40,81), (241,0,22), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,7,14), (202,28,14), (229,21,1), (125,0,1), (175,0,4), (152,1,13), (214,20,26), (21,0,1), (82,0,1), (72,189,236), (210,51,182), (165,55,31), (162,56,38), (160,267,292), (240,253,60), (223,2,33), (238,21,14), (225,214,256), (241,0,23), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,0,6), (206,0,11), (233,0,20), (126,0,1), (176,0,14), (156,0,8), (218,0,8), (22,0,8), (83,0,4), (72,144,192), (210,65,202), (164,165,104), (161,64,4), (160,322,348), (240,349,168), (222,137,48), (237,27,3), (225,158,212), (241,0,24), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,0,2), (207,0,16), (234,0,20), (127,0,1), (177,0,15), (157,0,5), (219,0,6), (23,0,2), (84,0,2), (72,218,19), (210,273,15), (164,98,37), (161,151,80), (160,203,241), (240,248,56), (222,188,95), (237,67,46), (225,253,17), (241,0,25), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,5,10), (201,17,7), (228,7,24), (128,0,3), (178,0,4), (151,13,19), (213,17,1), (24,0,3), (85,0,3), (72,27,111), (210,342,94), (165,1,37), (162,8,52), (160,316,358), (240,146,340), (223,57,32), (238,36,28), (225,248,16), (241,0,26), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,4,3), (205,2,24), (232,16,4), (129,0,4), (179,0,6), (155,17,24), (217,21,5), (25,0,3), (86,0,5), (73,11,85), (210,183,318), (166,2,85), (163,43,20), (160,63,151), (240,125,320), (224,59,31), (239,39,31), (225,21,69), (241,0,27), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,8,12), (203,16,8), (230,40,20), (121,27,7), (171,25,21), (153,10,18), (215,20,30), (17,8,6), (78,16,6), (72,248,158), (210,312,57), (164,32,189), (161,63,20), (160,38,131), (240,218,28), (222,140,75), (237,58,38), (225,57,103), (241,0,28), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,7,10), (207,20,3), (234,29,21), (130,0,3), (180,0,2), (157,8,1), (219,23,11), (26,0,2), (87,0,2), (73,44,13), (210,86,320), (166,52,67), (163,82,91), (160,256,96), (240,186,152), (224,95,56), (239,35,1), (225,232,37), (241,0,48), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,3,2), (207,2,12), (234,12,5), (127,3,10), (177,12,16), (157,19,4), (219,2,13), (23,1,7), (84,10,14), (72,91,50), (210,338,200), (164,148,167), (161,190,7), (160,143,364), (240,58,36), (222,35,175), (237,126,61), (225,46,128), (241,0,49), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows23_sound cycles_valid certificate0

private def batch1 : List ℕ := [348285, 355845, 357653, 365295, 366585, 367103, 374663, 376553, 377895, 384195, 386085, 393645, 394613, 395453, 536685, 537945]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows23 cycles batch1 [
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,2,5), (204,13,31), (231,38,33), (131,0,7), (181,0,6), (154,5,22), (216,23,13), (27,0,3), (88,0,11), (72,155,219), (210,58,306), (164,191,29), (161,137,174), (160,319,237), (240,119,110), (222,7,170), (237,79,19), (225,156,249), (241,0,50), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,2,6), (205,5,26), (232,15,12), (124,1,14), (174,19,6), (155,7,22), (217,10,2), (28,0,1), (81,13,5), (72,186,79), (210,93,340), (164,117,172), (161,44,101), (160,175,126), (240,77,64), (222,177,153), (237,74,14), (225,245,55), (241,0,51), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,11,5), (206,20,13), (233,23,21), (132,0,5), (182,0,1), (156,10,2), (218,21,12), (29,0,1), (89,0,5), (73,15,93), (210,176,39), (166,11,44), (163,81,3), (160,59,23), (240,272,265), (224,97,87), (239,67,36), (225,19,111), (241,0,52), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,3,10), (201,13,14), (228,14,15), (133,0,1), (183,0,6), (151,3,17), (213,22,15), (30,0,3), (90,0,2), (72,21,45), (210,325,209), (164,185,48), (161,43,125), (160,277,286), (240,317,319), (222,180,183), (237,98,49), (225,136,238), (241,0,53), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,4,5), (206,2,3), (233,3,4), (126,9,12), (176,11,19), (156,4,17), (218,13,3), (31,0,2), (83,5,7), (72,70,105), (210,352,233), (164,2,69), (161,159,22), (160,47,66), (240,171,175), (222,104,111), (237,91,43), (225,29,118), (241,0,54), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,7,9), (203,9,12), (230,24,26), (134,0,1), (184,0,7), (153,20,12), (215,18,8), (32,0,2), (91,0,1), (73,62,81), (210,29,282), (166,50,86), (163,80,9), (160,160,188), (240,134,137), (224,101,107), (239,81,55), (225,200,12), (241,0,55), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,1,3), (204,25,3), (231,6,10), (123,6,12), (173,3,14), (154,19,7), (216,29,19), (19,8,9), (80,16,4), (73,75,23), (210,63,321), (166,8,59), (163,36,84), (160,9,79), (240,96,111), (224,76,92), (239,77,53), (225,6,99), (241,0,56), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,0,7), (208,0,9), (235,0,4), (135,0,5), (185,0,6), (158,0,16), (220,0,15), (33,0,2), (92,0,3), (73,104,66), (210,268,147), (166,82,25), (163,79,17), (160,265,333), (240,365,8), (224,105,13), (239,14,74), (225,90,192), (241,0,57), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,8,10), (208,8,14), (235,22,25), (136,0,7), (186,0,8), (158,6,22), (220,1,20), (34,0,2), (93,0,10), (72,256,176), (210,137,13), (164,4,94), (161,187,70), (160,149,244), (240,257,274), (222,40,77), (237,82,45), (225,190,8), (241,0,58), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,0,7), (199,0,10), (226,0,5), (117,2,5), (167,1,6), (149,9,1), (211,3,17), (13,2,5), (74,6,2), (72,234,237), (210,33,308), (164,109,17), (161,42,160), (160,85,220), (240,35,55), (222,182,30), (237,0,116), (225,216,30), (241,0,59), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,6,10), (201,16,4), (228,12,17), (133,7,16), (183,13,5), (151,3,18), (213,21,15), (30,2,5), (90,9,6), (72,46,67), (210,242,115), (164,40,153), (161,131,30), (160,328,94), (240,309,332), (222,13,74), (237,36,1), (225,23,117), (241,0,60), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,3,6), (206,10,4), (233,7,14), (126,11,5), (176,6,20), (156,0,15), (218,15,8), (22,6,7), (83,19,16), (72,72,209), (210,275,163), (164,178,97), (161,41,172), (160,189,362), (240,276,303), (222,186,60), (237,27,140), (225,105,212), (241,0,61), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,4,5), (206,8,3), (233,26,6), (132,3,1), (182,4,2), (156,22,12), (218,6,22), (35,0,1), (89,3,2), (73,105,54), (210,265,154), (166,1,69), (163,93,50), (160,263,65), (240,91,127), (224,25,66), (239,43,27), (225,224,39), (241,0,62), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,7,3), (204,27,22), (231,2,16), (123,13,11), (173,19,12), (154,19,8), (216,27,19), (19,10,1), (80,9,7), (73,82,36), (210,350,248), (166,46,3), (163,78,38), (160,68,275), (240,85,120), (224,106,46), (239,42,26), (225,163,261), (241,0,63), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,9,3), (205,9,17), (232,18,28), (124,6,4), (174,9,8), (155,11,10), (217,24,23), (20,2,4), (81,16,11), (72,121,2), (210,5,2), (164,156,138), (161,144,126), (160,289,234), (240,277,71), (222,134,9), (237,131,51), (225,110,250), (241,0,86), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,6,7), (208,11,17), (235,28,6), (136,1,16), (186,14,11), (158,9,8), (220,17,16), (36,0,2), (93,11,7), (72,172,64), (210,136,125), (164,179,161), (161,197,179), (160,199,145), (240,78,263), (222,166,39), (237,55,127), (225,173,31), (241,0,87), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows23_sound cycles_valid certificate1

private def batch2 : List ℕ := [544845, 545813, 546735, 556845, 563619, 566895, 573195, 574485, 575003, 575085, 582563, 583935, 584453, 584535, 592013, 593063]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows23 cycles batch2 [
  [(0,0,0), (0,8,8), (1,4,11), (12,0,2), (116,0,7), (209,0,6), (236,0,11), (137,0,11), (187,0,11), (159,0,14), (221,0,14), (37,0,3), (94,0,8), (72,178,165), (210,215,214), (164,1,203), (161,28,27), (160,223,215), (240,290,107), (222,5,102), (237,17,89), (225,116,258), (241,0,88), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,1,6), (209,16,5), (236,14,6), (138,0,1), (188,0,1), (159,12,13), (221,8,9), (38,0,1), (95,0,1), (73,39,40), (210,204,205), (166,12,13), (163,89,90), (160,297,298), (240,112,296), (224,38,89), (239,37,79), (225,231,88), (241,0,89), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,4,11), (200,22,12), (227,29,14), (139,0,1), (189,0,1), (150,2,3), (212,6,7), (39,0,4), (96,0,1), (72,251,263), (210,22,24), (164,132,134), (161,110,114), (160,81,89), (240,203,1), (222,43,151), (237,52,129), (225,215,67), (241,0,90), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,1,3), (204,9,3), (231,36,22), (131,6,15), (181,14,15), (154,25,26), (216,18,20), (40,0,5), (88,9,12), (72,114,262), (210,219,229), (164,102,123), (161,195,6), (160,6,74), (240,194,4), (222,169,96), (237,109,42), (225,246,106), (241,0,91), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,1,10), (208,6,5), (235,7,30), (140,0,1), (190,0,1), (158,12,14), (220,6,7), (41,0,1), (97,0,1), (72,170,142), (210,281,289), (165,39,50), (162,46,54), (160,337,72), (240,294,128), (223,19,8), (238,38,15), (225,242,102), (241,0,92), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,10,6), (206,15,16), (233,16,5), (126,22,14), (176,13,17), (156,13,14), (218,16,18), (22,9,4), (83,3,15), (72,246,259), (210,245,255), (164,78,120), (161,168,205), (160,194,315), (240,88,299), (222,73,34), (237,27,120), (225,62,212), (241,0,93), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,5,10), (201,3,7), (228,19,10), (133,8,5), (183,4,9), (151,3,6), (213,11,15), (30,7,1), (90,15,10), (72,228,57), (210,148,168), (164,198,38), (161,26,77), (160,129,301), (240,250,86), (222,8,193), (237,98,40), (225,86,238), (241,0,94), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,7,5), (206,17,23), (233,9,29), (126,19,15), (176,15,22), (156,4,5), (218,2,3), (31,8,1), (83,2,18), (72,12,124), (210,174,198), (164,9,61), (161,139,191), (160,296,90), (240,94,308), (222,142,123), (237,91,30), (225,255,118), (241,0,95), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,13,9), (203,30,1), (230,33,17), (134,4,2), (184,5,8), (153,20,22), (215,6,8), (32,5,1), (91,8,7), (73,37,86), (210,232,249), (166,55,81), (163,70,99), (160,14,208), (240,54,278), (224,14,7), (239,81,48), (225,140,12), (241,0,96), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,15,14), (202,25,1), (229,20,9), (120,17,12), (170,21,5), (152,4,5), (214,1,2), (42,0,8), (77,8,4), (72,34,160), (210,345,365), (164,125,182), (161,106,167), (160,369,183), (240,144,361), (222,50,29), (237,132,78), (225,179,47), (241,0,97), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,6,3), (204,14,24), (231,14,3), (123,16,17), (173,7,17), (154,19,20), (216,17,19), (19,2,7), (80,13,14), (73,49,33), (210,269,287), (166,16,53), (163,27,59), (160,251,100), (240,22,251), (224,100,102), (239,77,47), (225,230,99), (241,0,98), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,3,9), (203,4,25), (230,3,41), (121,21,22), (171,18,28), (153,13,15), (215,25,28), (43,0,2), (78,20,22), (72,117,84), (210,27,49), (164,70,145), (161,138,204), (160,5,250), (240,326,197), (222,146,154), (237,119,71), (225,148,18), (241,0,99), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,2,7), (208,12,2), (235,5,31), (135,6,7), (185,4,9), (158,0,2), (220,12,15), (33,4,1), (92,9,1), (73,80,69), (210,75,102), (166,87,19), (163,69,1), (160,116,354), (240,295,148), (224,16,22), (239,14,72), (225,41,192), (241,0,100), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,13,6), (205,22,7), (232,17,9), (124,13,15), (174,18,7), (155,7,8), (217,1,2), (28,9,3), (81,2,4), (72,145,120), (210,203,226), (164,194,56), (161,105,185), (160,91,332), (240,7,241), (222,52,58), (237,9,113), (225,71,228), (241,0,101), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,3,6), (209,7,2), (236,5,3), (138,3,4), (188,2,3), (159,5,6), (221,2,3), (44,0,1), (95,3,5), (73,90,14), (210,107,149), (166,51,94), (163,26,72), (160,338,260), (240,259,118), (224,103,9), (239,12,70), (225,121,4), (241,0,102), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,1,2), (106,3,5), (199,9,3), (226,22,19), (141,0,2), (191,0,4), (149,6,10), (211,10,11), (45,0,1), (98,0,3), (73,38,72), (210,231,258), (166,79,17), (163,86,24), (160,13,311), (240,165,20), (224,43,52), (239,29,9), (225,263,137), (241,0,103), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows23_sound cycles_valid certificate2

private def batch3 : List ℕ := [593385, 593903, 735135, 735735, 736395, 743169, 744263, 745899, 746445, 763485, 764745, 782385, 790545, 934103, 941619, 942713]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows23 cycles batch3 [
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,9,7), (208,23,13), (235,20,14), (136,6,11), (186,6,15), (158,18,19), (220,4,8), (36,4,6), (93,16,9), (72,225,55), (210,260,292), (164,140,28), (161,136,11), (160,106,16), (240,205,43), (222,148,184), (237,138,102), (225,51,202), (241,0,104), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,10,8), (200,10,2), (227,7,3), (142,0,3), (192,0,5), (150,9,11), (212,10,11), (46,0,3), (99,0,5), (73,12,57), (210,317,347), (166,15,62), (163,68,7), (160,216,139), (240,158,17), (224,17,37), (239,28,8), (225,220,87), (241,0,105), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,13,11), (202,31,3), (229,25,26), (120,18,2), (170,14,7), (152,9,20), (214,21,27), (16,1,7), (77,22,2), (72,221,48), (210,344,96), (164,99,44), (161,123,62), (160,35,86), (240,347,353), (222,179,200), (237,106,8), (225,162,68), (241,0,119), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,11,12), (203,33,2), (230,29,34), (121,23,1), (171,22,12), (153,10,17), (215,21,30), (17,4,5), (78,19,4), (72,240,80), (210,142,276), (164,16,162), (161,92,38), (160,125,176), (240,19,27), (222,78,101), (237,139,53), (225,84,1), (241,0,120), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,5,9), (203,10,18), (230,19,23), (121,25,3), (171,7,29), (153,3,14), (215,27,9), (43,1,7), (78,9,12), (72,1,113), (210,98,234), (164,119,67), (161,176,128), (160,325,4), (240,154,166), (222,1,18), (237,24,83), (225,229,129), (241,0,121), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,0,7), (199,2,10), (226,23,1), (143,0,4), (193,0,9), (149,5,13), (211,8,15), (47,0,3), (100,0,5), (72,56,260), (210,158,295), (165,46,33), (162,43,32), (160,295,2), (240,267,282), (223,30,43), (238,10,29), (225,225,126), (241,0,122), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,6,3), (204,14,24), (231,41,3), (123,1,8), (173,11,6), (154,1,16), (216,21,3), (48,0,2), (80,6,11), (73,76,58), (210,166,311), (166,91,74), (163,77,57), (160,43,153), (240,188,209), (224,51,79), (239,23,56), (225,5,194), (241,0,123), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,0,12), (203,21,34), (230,32,38), (144,0,5), (194,0,5), (153,19,2), (215,1,16), (49,0,3), (101,0,1), (72,164,138), (210,64,212), (165,48,38), (162,53,45), (160,343,80), (240,164,192), (223,27,41), (238,18,40), (225,257,170), (241,0,124), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,1,10), (201,6,19), (228,26,1), (133,15,9), (183,11,8), (151,16,5), (213,12,23), (30,9,8), (90,3,8), (72,134,104), (210,116,267), (164,100,66), (161,154,118), (160,140,257), (240,57,75), (222,108,163), (237,98,10), (225,43,238), (241,0,125), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,7,10), (207,7,3), (234,14,26), (127,16,15), (177,7,6), (157,2,13), (219,19,5), (50,0,4), (84,9,8), (72,4,213), (210,284,55), (164,90,88), (161,116,113), (160,324,177), (240,300,335), (222,185,72), (237,33,110), (225,125,49), (241,0,126), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,6,3), (204,28,24), (231,42,13), (131,16,17), (181,1,2), (154,25,11), (216,8,20), (40,7,4), (88,7,8), (72,54,10), (210,36,187), (164,112,115), (161,173,175), (160,247,98), (240,113,145), (222,4,106), (237,109,29), (225,195,106), (241,0,127), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,11,5), (206,5,13), (233,12,25), (126,4,17), (176,21,3), (156,4,11), (218,20,3), (31,7,11), (83,1,14), (72,220,140), (210,1,157), (164,21,50), (161,112,153), (160,146,110), (240,21,69), (222,190,128), (237,91,25), (225,207,118), (241,0,128), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,6,2), (207,17,6), (234,17,1), (127,17,12), (177,19,8), (157,0,11), (219,20,6), (23,9,8), (84,3,15), (72,6,31), (210,206,369), (164,64,114), (161,8,52), (160,78,95), (240,31,104), (222,49,19), (237,126,68), (225,213,128), (241,0,129), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,10,11), (202,4,9), (229,16,4), (145,0,7), (195,0,5), (152,19,7), (214,19,4), (51,0,1), (102,0,5), (73,50,74), (210,362,252), (166,71,29), (163,48,5), (160,294,54), (240,6,225), (224,47,34), (239,75,16), (225,101,60), (241,0,153), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,3,2), (207,4,12), (234,9,2), (146,0,6), (196,0,3), (157,23,18), (219,8,4), (52,0,3), (103,0,6), (72,152,40), (210,119,18), (165,26,8), (162,37,11), (160,39,249), (240,331,195), (223,40,38), (238,4,16), (225,265,235), (241,0,154), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,7,8), (200,23,5), (227,2,25), (142,2,1), (192,9,3), (150,1,17), (212,4,1), (53,0,3), (99,9,8), (73,5,77), (210,130,25), (166,64,27), (163,66,28), (160,192,11), (240,249,90), (224,75,72), (239,11,33), (225,53,13), (241,0,155), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows23_sound cycles_valid certificate3

private def batch4 : List ℕ := [943635, 944295, 944895, 953003, 961935, 963795, 970095, 982095, 982149, 990285, 1140195, 1141485, 1142085, 1142745, 1143345, 1158969]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows23 cycles batch4 [
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,1,12), (203,19,29), (230,36,25), (121,6,4), (171,27,17), (153,10,1), (215,10,30), (17,12,2), (78,17,15), (72,182,89), (210,333,241), (164,26,155), (161,73,2), (160,356,198), (240,321,181), (222,116,110), (237,139,47), (225,34,1), (241,0,156), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,10,9), (203,32,5), (230,28,15), (121,9,8), (171,13,3), (153,3,24), (215,17,9), (43,8,6), (78,8,7), (72,210,130), (210,300,199), (164,130,58), (161,161,79), (160,191,19), (240,70,302), (222,36,33), (237,24,76), (225,171,129), (241,0,157), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,5,6), (205,12,23), (232,31,25), (124,7,5), (174,14,10), (155,23,19), (217,15,9), (28,5,10), (81,15,14), (72,227,163), (210,84,366), (164,43,180), (161,133,57), (160,276,113), (240,133,356), (222,147,141), (237,74,122), (225,92,55), (241,0,158), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,7,8), (201,12,2), (228,13,8), (119,6,8), (169,1,9), (151,14,8), (213,3,19), (54,0,1), (76,4,7), (73,29,46), (210,68,353), (166,36,5), (163,47,18), (160,102,366), (240,103,329), (224,48,57), (239,21,50), (225,176,133), (241,0,159), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,2,8), (201,23,18), (228,25,21), (133,6,13), (183,17,14), (151,7,22), (213,18,10), (55,0,5), (90,1,7), (72,92,258), (210,250,161), (164,35,205), (161,95,55), (160,88,34), (240,368,242), (222,11,55), (237,6,73), (225,182,144), (241,0,160), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,0,2), (207,22,16), (234,31,27), (127,9,18), (177,9,5), (157,19,10), (219,21,13), (23,1,5), (84,7,14), (72,174,83), (210,175,82), (164,177,142), (161,132,87), (160,84,40), (240,235,97), (222,152,205), (237,126,35), (225,165,128), (241,0,161), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,1,14), (202,30,29), (229,33,32), (120,7,21), (170,15,11), (152,4,27), (214,7,2), (42,4,3), (77,17,5), (72,159,156), (210,70,3), (164,79,57), (161,201,177), (160,18,17), (240,9,258), (222,82,155), (237,44,108), (225,191,152), (241,0,162), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,5,6), (209,8,13), (236,1,4), (137,3,2), (187,9,8), (159,11,8), (221,7,4), (56,0,2), (94,3,1), (72,90,254), (210,89,12), (164,188,187), (161,156,155), (160,201,273), (240,273,163), (222,42,145), (237,134,62), (225,35,10), (241,0,163), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,2,5), (204,23,31), (231,15,23), (122,7,6), (172,7,6), (154,18,10), (216,1,26), (57,0,3), (79,3,2), (72,151,41), (210,213,128), (165,52,51), (162,50,49), (160,119,195), (240,39,304), (223,39,12), (238,2,22), (225,172,142), (241,0,164), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,2,5), (206,22,6), (233,19,22), (126,16,21), (176,5,7), (156,4,21), (218,9,3), (31,0,10), (83,21,7), (72,153,150), (210,192,113), (164,31,39), (161,88,104), (160,371,127), (240,324,231), (222,15,139), (237,91,21), (225,146,118), (241,0,165), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,3,10), (208,16,25), (235,16,29), (136,17,5), (186,3,10), (158,15,17), (220,9,10), (34,7,9), (93,4,12), (72,204,44), (210,101,141), (164,34,126), (161,183,65), (160,255,178), (240,121,180), (222,113,45), (237,82,118), (225,268,8), (241,0,1), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,9,6), (209,4,9), (236,7,15), (137,1,6), (187,10,4), (159,1,4), (221,10,13), (56,3,5), (94,2,5), (72,252,102), (210,129,165), (164,51,149), (161,76,178), (160,29,342), (240,343,18), (222,44,192), (237,77,112), (225,159,175), (241,0,2), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,8,6), (206,12,21), (233,2,18), (126,18,2), (176,8,16), (156,0,3), (218,4,8), (22,2,5), (83,20,10), (72,9,146), (210,305,334), (164,169,60), (161,51,158), (160,121,48), (240,16,62), (222,159,93), (237,121,2), (225,82,97), (241,0,3), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,4,5), (206,24,3), (233,27,11), (126,20,6), (176,18,9), (156,16,20), (218,10,14), (31,4,6), (83,11,17), (72,33,181), (210,266,301), (164,74,171), (161,142,25), (160,318,270), (240,149,217), (222,70,12), (237,141,32), (225,227,239), (241,0,4), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,9,14), (202,2,10), (229,6,23), (120,19,6), (170,1,9), (152,24,26), (214,8,11), (42,6,13), (77,21,3), (72,58,212), (210,46,87), (164,196,83), (161,108,5), (160,25,351), (240,213,252), (222,191,124), (237,44,80), (225,141,152), (241,0,5), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,4,7), (199,6,18), (226,6,20), (143,9,7), (193,4,2), (149,5,11), (211,13,15), (47,1,2), (100,7,6), (72,196,16), (210,177,223), (165,54,24), (162,33,7), (160,370,36), (240,126,208), (223,54,53), (238,10,25), (225,112,126), (241,0,6), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows23_sound cycles_valid certificate4

private def batch5 : List ℕ := [1160063, 1168545, 1169835, 1177913, 1177995, 1178963, 1180545, 1188413, 1330485, 1331003, 1338519, 1340535, 1341795, 1349063, 1349385, 1350645]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows23 cycles batch5 [
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,12,3), (204,19,7), (231,11,35), (123,19,15), (173,1,13), (154,1,6), (216,30,3), (48,3,1), (80,5,3), (73,25,68), (210,179,235), (166,101,63), (163,56,13), (160,144,196), (240,29,109), (224,94,90), (239,23,45), (225,174,194), (241,0,7), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,0,2), (116,8,7), (209,12,10), (236,8,2), (137,4,5), (187,7,5), (159,0,3), (221,11,14), (37,0,1), (94,6,8), (72,253,207), (210,38,97), (164,30,170), (161,182,122), (160,159,268), (240,66,160), (222,119,129), (237,17,69), (225,240,258), (241,0,8), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,4,8), (201,10,9), (228,29,18), (133,12,14), (183,2,16), (151,7,10), (213,7,10), (55,1,3), (90,16,4), (72,35,5), (210,66,122), (164,45,195), (161,74,15), (160,317,49), (240,298,5), (222,51,67), (237,6,64), (225,123,144), (241,0,9), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,3,9), (203,20,25), (230,7,43), (134,3,7), (184,4,3), (153,20,26), (215,2,8), (32,4,6), (91,2,6), (73,59,88), (210,159,220), (166,39,10), (163,105,83), (160,288,58), (240,238,315), (224,49,73), (239,32,65), (225,100,119), (241,0,10), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,5,14), (202,15,20), (229,37,27), (120,15,4), (170,20,16), (152,4,11), (214,25,2), (42,11,2), (77,13,1), (72,86,167), (210,279,336), (164,92,47), (161,180,141), (160,264,37), (240,310,25), (222,122,160), (237,44,101), (225,131,152), (241,0,11), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,6,11), (202,12,18), (229,28,18), (145,5,9), (195,8,7), (152,2,8), (214,18,23), (58,0,1), (102,3,6), (73,1,41), (210,277,330), (166,68,43), (163,54,35), (160,330,124), (240,132,228), (224,96,15), (239,51,3), (225,247,262), (241,0,12), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,12,3), (204,1,7), (231,12,43), (131,13,4), (181,11,8), (154,25,2), (216,15,20), (40,0,2), (88,6,12), (72,195,32), (210,52,110), (164,131,96), (161,134,85), (160,326,135), (240,339,51), (222,80,126), (237,109,20), (225,83,106), (241,0,13), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,7,3), (205,10,20), (232,22,19), (129,7,6), (179,1,7), (155,4,12), (217,14,18), (59,0,1), (86,4,7), (73,47,22), (210,118,190), (166,96,84), (163,53,42), (160,44,282), (240,364,87), (224,99,32), (239,68,20), (225,138,167), (241,0,14), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,3,8), (200,18,15), (227,18,16), (139,5,11), (189,7,10), (150,4,13), (212,18,3), (60,0,3), (96,7,11), (72,242,197), (210,244,28), (164,135,176), (161,61,99), (160,71,46), (240,185,41), (222,81,135), (237,22,34), (225,36,98), (241,0,29), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,11,3), (204,16,12), (231,8,7), (123,3,14), (173,10,15), (154,19,27), (216,7,19), (19,10,6), (80,15,7), (73,19,4), (210,296,77), (166,9,38), (163,30,49), (160,187,162), (240,140,12), (224,83,11), (239,42,52), (225,210,261), (241,0,30), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,1,6), (205,27,3), (232,24,27), (147,0,3), (197,0,1), (155,3,18), (217,11,22), (61,0,1), (104,0,5), (72,76,141), (210,50,228), (165,2,11), (162,26,42), (160,314,345), (240,98,351), (223,5,26), (238,33,39), (225,91,151), (241,0,31), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,6,7), (199,13,16), (226,2,4), (117,1,6), (167,5,7), (149,9,17), (211,9,17), (13,4,1), (74,5,4), (72,99,193), (210,270,59), (164,116,174), (161,33,94), (160,261,300), (240,83,345), (222,199,71), (237,94,115), (225,130,201), (241,0,32), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,0,2), (116,4,7), (209,14,1), (236,13,16), (137,10,8), (187,1,3), (159,10,2), (221,12,5), (37,2,4), (94,10,7), (72,157,257), (210,16,197), (164,137,201), (161,84,162), (160,167,225), (240,268,153), (222,14,105), (237,17,37), (225,198,258), (241,0,33), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,9,7), (208,4,13), (235,11,15), (135,8,9), (185,5,10), (158,13,1), (220,14,2), (62,0,3), (92,7,8), (73,20,98), (210,293,92), (166,42,77), (163,46,88), (160,186,279), (240,246,135), (224,10,63), (239,76,10), (225,52,114), (241,0,34), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,2,6), (209,15,3), (236,10,12), (137,7,9), (187,2,6), (159,1,9), (221,6,13), (56,1,4), (94,9,4), (72,187,123), (210,327,126), (164,62,136), (161,58,143), (160,272,359), (240,271,167), (222,83,202), (237,77,105), (225,107,175), (241,0,35), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,7,5), (206,9,23), (233,1,8), (126,7,10), (176,2,10), (156,16,6), (218,1,14), (31,9,5), (83,9,13), (72,235,191), (210,73,263), (164,81,159), (161,115,198), (160,184,293), (240,67,346), (222,109,20), (237,141,26), (225,168,239), (241,0,36), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows23_sound cycles_valid certificate5

private def batch6 : List ℕ := [1350699, 1357419, 1357463, 1357545, 1360149, 1369545, 1385769, 1385895, 1387185, 1387703, 1388445, 1529453, 1530795, 1537013, 1537095, 1538385]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows23 cycles batch6 [
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,8,7), (199,5,15), (226,3,7), (143,5,6), (193,8,1), (149,15,2), (211,16,6), (63,0,3), (100,3,4), (72,22,247), (210,201,4), (165,17,42), (162,40,1), (160,105,212), (240,233,116), (223,3,36), (238,6,13), (225,28,93), (241,0,37), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,8,2), (207,10,24), (234,23,30), (146,5,2), (196,2,6), (157,23,9), (219,15,4), (52,1,2), (103,7,3), (72,20,63), (210,144,324), (165,34,3), (162,25,51), (160,142,290), (240,207,89), (223,6,45), (238,4,11), (225,164,235), (241,0,38), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,7,10), (207,14,3), (234,22,28), (130,4,2), (180,3,5), (157,8,22), (219,3,11), (26,1,3), (87,1,3), (73,10,31), (210,34,222), (166,47,92), (163,95,34), (160,235,367), (240,216,100), (224,68,35), (239,71,6), (225,78,145), (241,0,39), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,2,11), (200,3,17), (227,19,24), (139,6,9), (189,5,11), (150,2,12), (212,19,7), (39,2,1), (96,3,9), (72,244,17), (210,152,339), (164,107,202), (161,164,40), (160,209,346), (240,285,198), (222,158,84), (237,111,137), (225,113,184), (241,0,40), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,1,6), (206,18,7), (233,10,17), (148,0,1), (198,0,1), (156,9,19), (218,5,19), (64,0,1), (105,0,1), (72,137,214), (210,42,243), (165,36,9), (162,39,6), (160,206,357), (240,81,360), (223,4,42), (238,12,23), (225,209,266), (241,0,41), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,9,7), (208,15,13), (235,12,23), (136,13,8), (186,13,5), (158,9,20), (220,3,16), (36,5,1), (93,8,15), (72,185,118), (210,172,360), (164,15,122), (161,111,18), (160,368,226), (240,183,80), (222,114,76), (237,55,97), (225,241,31), (241,0,42), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,11,12), (203,31,2), (230,14,37), (144,1,3), (194,4,2), (153,7,23), (215,11,26), (65,0,1), (101,2,3), (72,71,226), (210,78,285), (165,30,14), (162,22,4), (160,42,365), (240,147,65), (223,9,11), (238,27,43), (225,127,211), (241,0,43), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,9,14), (202,2,10), (229,6,23), (120,5,6), (170,4,18), (152,4,23), (214,14,2), (42,7,1), (77,10,16), (72,24,184), (210,95,304), (164,101,36), (161,163,91), (160,114,53), (240,245,177), (222,161,174), (237,44,95), (225,80,152), (241,0,44), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,5,10), (207,25,8), (234,32,10), (127,2,6), (177,17,13), (157,2,17), (219,14,5), (50,0,2), (84,5,8), (72,77,249), (210,117,328), (164,118,59), (161,50,202), (160,280,240), (240,84,15), (222,89,103), (237,33,87), (225,252,49), (241,0,45), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,1,2), (106,1,5), (199,1,8), (226,8,18), (141,3,5), (191,3,7), (149,16,4), (211,12,2), (66,0,3), (98,4,5), (73,63,27), (210,178,7), (166,6,80), (163,29,106), (160,1,334), (240,45,358), (224,91,104), (239,49,80), (225,134,219), (241,0,46), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,4,3), (204,21,30), (231,20,37), (131,3,5), (181,13,10), (154,25,17), (216,5,20), (40,7,1), (88,5,8), (72,131,47), (210,253,76), (164,143,82), (161,107,47), (160,193,150), (240,270,215), (222,117,132), (237,109,12), (225,33,106), (241,0,47), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,1,8), (200,25,20), (227,9,28), (142,5,7), (192,7,8), (150,9,5), (212,17,11), (46,0,1), (99,4,5), (73,61,24), (210,262,184), (166,89,93), (163,21,23), (160,313,20), (240,221,287), (224,2,5), (239,28,30), (225,254,87), (241,0,64), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,9,11), (200,6,4), (227,27,17), (139,12,13), (189,8,9), (150,16,10), (212,20,15), (39,5,6), (96,6,8), (72,147,69), (210,133,53), (164,20,24), (161,72,78), (160,214,303), (240,102,191), (222,53,61), (237,111,114), (225,66,184), (241,0,65), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,2,11), (202,26,27), (229,34,24), (145,8,1), (195,9,1), (152,19,12), (214,12,4), (51,5,3), (102,2,4), (73,71,78), (210,298,227), (166,58,66), (163,87,94), (160,170,302), (240,182,254), (224,82,98), (239,24,25), (225,59,177), (241,0,66), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,0,2), (113,10,6), (206,15,16), (233,16,5), (126,8,14), (176,1,4), (156,0,18), (218,11,8), (22,3,1), (83,6,12), (72,129,143), (210,32,343), (164,127,144), (161,148,165), (160,148,283), (240,255,341), (222,194,10), (237,27,31), (225,95,212), (241,0,67), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,5,8), (200,8,9), (227,20,11), (139,10,2), (189,12,13), (150,4,20), (212,9,3), (60,4,2), (96,5,10), (72,183,211), (210,60,370), (164,147,163), (161,39,60), (160,308,64), (240,108,204), (222,118,150), (237,22,28), (225,260,98), (241,0,68), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows23_sound cycles_valid certificate6

private def batch7 : List ℕ := [1538903, 1538985, 1539645, 1546545, 1547835, 1549149, 1555995, 1556963, 1559145, 1566735, 1567335, 1567995, 1568595, 1574813, 1577445, 1585635]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate7 : checkRows23 cycles batch7 [
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,1,3), (204,32,3), (231,17,1), (123,10,18), (173,16,18), (154,19,12), (216,25,19), (19,4,5), (80,12,2), (73,100,9), (210,105,40), (166,20,33), (163,19,31), (160,33,185), (240,61,159), (224,3,18), (239,42,46), (225,147,261), (241,0,69), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,9,2), (207,18,21), (234,13,4), (127,5,11), (177,1,4), (157,0,21), (219,9,6), (23,4,6), (84,4,11), (72,206,238), (210,239,164), (164,55,77), (161,17,35), (160,10,156), (240,155,243), (222,23,54), (237,67,75), (225,188,17), (241,0,70), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,7,10), (207,1,3), (234,8,33), (127,7,13), (177,10,14), (157,20,16), (219,16,12), (50,1,6), (84,13,16), (72,229,8), (210,196,123), (164,166,192), (161,96,124), (160,231,361), (240,286,371), (222,149,187), (237,96,104), (225,44,153), (241,0,71), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,6,12), (203,3,15), (230,9,2), (121,5,19), (171,26,2), (153,10,4), (215,7,30), (17,11,10), (78,1,11), (72,232,98), (210,271,211), (164,197,27), (161,147,181), (160,248,50), (240,117,224), (222,196,37), (237,58,72), (225,264,103), (241,0,72), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,7,3), (204,11,22), (231,32,24), (131,2,11), (181,16,5), (154,9,3), (216,14,10), (40,6,3), (88,3,13), (72,15,173), (210,290,238), (164,8,41), (161,37,75), (160,24,236), (240,336,52), (222,121,181), (237,50,65), (225,154,3), (241,0,73), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,0,2), (207,9,16), (234,15,6), (146,4,1), (196,4,5), (157,7,3), (219,22,17), (67,0,2), (103,2,5), (72,122,23), (210,160,100), (165,4,16), (162,34,44), (160,245,62), (240,293,13), (223,13,28), (238,42,3), (225,77,199), (241,0,74), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,11,10), (208,21,10), (235,26,21), (136,14,9), (186,12,17), (158,15,11), (220,13,10), (34,1,8), (93,2,14), (72,68,65), (210,111,62), (164,52,106), (161,146,200), (160,335,218), (240,352,74), (222,198,68), (237,82,103), (225,166,8), (241,0,75), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,0,7), (208,18,9), (235,17,9), (135,1,10), (185,8,11), (158,13,10), (220,5,2), (62,4,2), (92,6,4), (73,101,106), (210,103,56), (166,45,72), (163,39,64), (160,32,299), (240,178,275), (224,33,74), (239,76,4), (225,2,114), (241,0,76), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,3,14), (202,7,23), (229,17,12), (120,14,10), (170,10,17), (152,24,21), (214,16,11), (42,9,10), (77,19,9), (72,199,233), (210,67,14), (164,10,65), (161,69,135), (160,123,8), (240,50,169), (222,56,143), (237,44,66), (225,38,152), (241,0,77), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,0,11), (202,8,32), (229,8,5), (120,11,13), (170,13,23), (152,9,3), (214,3,27), (16,8,5), (77,18,20), (72,230,93), (210,6,331), (164,139,7), (161,34,109), (160,230,157), (240,53,184), (222,125,28), (237,106,130), (225,233,68), (241,0,78), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,0,12), (203,6,34), (230,8,6), (121,15,17), (171,19,1), (153,10,5), (215,4,30), (17,12,14), (78,14,15), (72,255,136), (210,173,120), (164,49,124), (161,13,82), (160,305,252), (240,114,234), (222,32,138), (237,139,23), (225,149,1), (241,0,79), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,7,9), (203,24,12), (230,1,44), (121,16,20), (171,6,16), (153,3,30), (215,13,9), (43,8,4), (78,5,7), (72,13,169), (210,140,80), (164,158,33), (161,90,171), (160,137,75), (240,247,357), (222,156,63), (237,24,56), (225,11,129), (241,0,80), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,2,6), (205,5,26), (232,15,12), (124,12,14), (174,11,17), (155,23,20), (217,13,9), (28,5,7), (81,12,14), (72,36,200), (210,313,254), (164,71,152), (161,68,152), (160,228,165), (240,291,30), (222,59,178), (237,74,99), (225,218,55), (241,0,81), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,1,2), (106,9,5), (199,14,12), (226,12,11), (141,4,7), (191,5,2), (149,16,12), (211,4,2), (66,2,1), (98,7,1), (73,32,17), (210,88,41), (166,83,24), (163,85,22), (160,182,164), (240,363,115), (224,86,50), (239,2,19), (225,208,50), (241,0,82), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,0,7), (208,7,9), (235,18,19), (136,4,10), (186,16,7), (158,9,7), (220,19,16), (36,3,7), (93,6,13), (72,119,135), (210,368,323), (164,25,113), (161,86,189), (160,238,243), (240,105,237), (222,157,88), (237,55,86), (225,189,31), (241,0,83), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,0,8), (201,15,21), (228,6,9), (133,10,3), (183,12,3), (151,7,4), (213,14,10), (55,0,2), (90,13,7), (72,179,26), (210,85,44), (164,63,173), (161,32,150), (160,30,92), (240,157,289), (222,127,85), (237,6,48), (225,20,144), (241,0,84), (0,0,0)]
] = true := by decide +kernel

private theorem rows7 : EvenRows batch7 :=
  checkRows23_sound cycles_valid certificate7

private def batch8 : List ℕ := [1587495, 1735463, 1738149, 1744869, 1748145, 1754445, 1757049, 1763813, 1774635, 1776495, 1782795, 1784085, 1785399, 1785945, 1926353, 1926435]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate8 : checkRows23 cycles batch8 [
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,9,2), (207,13,21), (234,7,11), (127,14,8), (177,3,11), (157,19,14), (219,18,13), (23,1,3), (84,1,14), (72,250,127), (210,8,355), (164,5,110), (161,67,184), (160,27,103), (240,11,150), (222,64,21), (237,126,16), (225,9,128), (241,0,85), (0,0,0)],
  [(0,0,0), (0,8,8), (1,4,11), (12,1,2), (116,9,6), (209,11,9), (236,9,17), (138,2,5), (188,5,4), (159,5,7), (221,1,3), (44,3,2), (95,4,2), (73,3,96), (210,264,329), (166,30,14), (163,76,63), (160,307,163), (240,244,156), (224,1,85), (239,12,7), (225,108,4), (241,0,106), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,10,6), (205,16,15), (232,26,5), (147,1,4), (197,3,2), (155,15,21), (217,7,12), (68,0,3), (104,3,1), (72,110,106), (210,278,341), (165,23,21), (162,30,24), (160,284,152), (240,129,37), (223,20,16), (238,26,24), (225,236,115), (241,0,107), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,9,14), (202,5,10), (229,2,19), (125,4,2), (175,2,1), (152,1,10), (214,24,26), (21,0,2), (82,2,1), (72,107,201), (210,218,291), (165,43,40), (162,12,10), (160,312,239), (240,92,14), (223,24,22), (238,21,20), (225,89,256), (241,0,108), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,0,5), (204,29,5), (231,4,25), (131,12,14), (181,3,4), (154,23,29), (216,16,22), (27,1,4), (88,2,4), (72,188,53), (210,180,259), (164,91,95), (161,48,54), (160,158,99), (240,264,206), (222,90,97), (237,135,136), (225,197,79), (241,0,109), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,11,12), (203,27,2), (230,18,42), (121,18,24), (171,5,8), (153,10,16), (215,24,30), (17,8,9), (78,23,6), (72,171,115), (210,81,170), (164,3,18), (161,129,145), (160,101,69), (240,40,355), (222,22,46), (237,58,63), (225,221,103), (241,0,110), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,0,2), (114,4,2), (207,23,11), (234,24,3), (146,7,3), (196,7,1), (157,7,15), (219,10,17), (67,3,1), (103,1,4), (72,59,39), (210,358,61), (165,7,12), (162,29,35), (160,97,82), (240,230,161), (223,21,31), (238,42,1), (225,26,199), (241,0,111), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,4,8), (201,20,9), (228,2,20), (119,9,4), (169,3,5), (151,14,15), (213,13,19), (54,5,4), (76,6,2), (73,26,55), (210,210,288), (166,23,41), (163,75,92), (160,229,259), (240,211,139), (224,4,30), (239,54,62), (225,76,251), (241,0,112), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,4,11), (202,24,21), (229,15,36), (120,22,16), (170,19,3), (152,9,16), (214,22,27), (16,4,3), (77,15,7), (72,168,109), (210,207,297), (164,150,204), (161,19,71), (160,73,181), (240,362,316), (222,165,38), (237,106,123), (225,178,68), (241,0,113), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,8,6), (205,19,18), (232,20,7), (124,3,16), (174,13,2), (155,23,1), (217,4,9), (28,2,6), (81,10,3), (72,239,215), (210,121,221), (164,80,141), (161,46,103), (160,67,190), (240,229,189), (222,98,189), (237,74,92), (225,157,55), (241,0,114), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,10,5), (204,10,15), (231,40,29), (131,9,10), (181,17,7), (154,5,14), (216,6,13), (27,6,7), (88,14,15), (72,223,11), (210,26,127), (164,199,54), (161,127,192), (160,7,161), (240,3,338), (222,31,130), (237,135,11), (225,185,79), (241,0,115), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,4,3), (205,21,24), (232,11,2), (124,17,18), (174,16,4), (155,11,16), (217,17,23), (20,2,1), (81,9,11), (72,7,74), (210,48,153), (164,12,76), (161,16,81), (160,172,329), (240,232,202), (222,167,69), (237,131,4), (225,70,250), (241,0,116), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,4,12), (203,14,22), (230,16,4), (144,2,4), (194,1,3), (153,19,29), (215,5,16), (49,2,1), (101,4,5), (72,103,202), (210,303,21), (165,5,22), (162,27,48), (160,3,173), (240,190,142), (223,23,56), (238,18,30), (225,267,170), (241,0,117), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,5,10), (201,3,7), (228,19,10), (133,2,5), (183,15,1), (151,16,23), (213,16,23), (30,4,6), (90,12,14), (72,78,177), (210,356,74), (164,151,22), (161,45,130), (160,169,336), (240,72,42), (222,100,6), (237,98,125), (225,56,238), (241,0,118), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,10,9), (203,23,5), (230,5,45), (134,6,5), (184,6,9), (153,20,6), (215,23,8), (32,0,3), (91,3,1), (73,34,64), (210,193,10), (166,34,102), (163,4,74), (160,224,132), (240,348,73), (224,41,84), (239,81,69), (225,75,12), (241,0,130), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,12,14), (202,16,6), (229,35,30), (120,3,1), (170,22,12), (152,4,22), (214,15,2), (42,5,12), (77,14,11), (72,18,100), (210,315,132), (164,84,19), (161,193,120), (160,200,107), (240,48,172), (222,99,201), (237,132,107), (225,109,47), (241,0,131), (0,0,0)]
] = true := by decide +kernel

private theorem rows8 : EvenRows batch8 :=
  checkRows23_sound cycles_valid certificate8

private def batch9 : List ℕ := [1933913, 1934963, 1944413, 1945995, 1946049, 1954185, 1954703, 1955445, 1955499, 1962263, 1962345, 1963313, 1971713, 1971795, 1972763, 1974399]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate9 : checkRows23 cycles batch9 [
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,4,3), (204,4,30), (231,31,30), (123,2,5), (173,8,4), (154,19,30), (216,4,19), (19,8,12), (80,1,4), (73,45,6), (210,230,47), (166,104,75), (163,65,37), (160,60,21), (240,306,44), (224,23,78), (239,77,66), (225,160,99), (241,0,132), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,1,10), (207,19,15), (234,18,16), (130,5,1), (180,1,4), (157,24,12), (219,7,1), (69,0,1), (87,4,5), (73,95,67), (210,337,167), (166,26,100), (163,16,97), (160,122,83), (240,223,328), (224,62,27), (239,15,5), (225,27,243), (241,0,133), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,1,2), (106,2,5), (199,4,7), (226,9,10), (141,1,6), (191,1,6), (149,6,18), (211,1,11), (45,3,2), (98,2,6), (73,35,53), (210,189,23), (166,60,40), (163,15,107), (160,222,246), (240,63,214), (224,65,39), (239,29,22), (225,206,137), (241,0,134), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,4,8), (201,5,9), (228,22,23), (133,4,11), (183,10,7), (151,20,12), (213,5,20), (55,4,6), (90,5,11), (72,261,66), (210,354,194), (164,121,86), (161,56,24), (160,221,254), (240,281,32), (222,16,176), (237,70,57), (225,42,259), (241,0,135), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,13,6), (205,4,7), (232,29,30), (147,2,5), (197,5,4), (155,15,5), (217,20,12), (68,1,2), (104,2,4), (72,49,125), (210,91,314), (165,27,19), (162,21,9), (160,141,171), (240,46,199), (223,34,18), (238,26,19), (225,181,115), (241,0,136), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,1,8), (200,13,20), (227,1,4), (139,8,4), (189,4,3), (150,4,18), (212,14,3), (60,0,1), (96,4,11), (72,52,231), (210,71,302), (164,164,146), (161,3,194), (160,15,109), (240,333,101), (222,203,171), (237,22,15), (225,150,98), (241,0,137), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,1,2), (111,9,3), (204,6,18), (231,28,34), (123,7,4), (173,5,2), (154,19,4), (216,2,19), (19,10,3), (80,10,7), (73,51,18), (210,138,351), (166,32,21), (163,2,100), (160,130,227), (240,301,59), (224,45,29), (239,42,40), (225,45,261), (241,0,138), (0,0,0)],
  [(0,0,0), (0,6,8), (1,14,5), (10,1,2), (114,1,10), (207,5,15), (234,19,25), (127,4,19), (177,2,18), (157,20,6), (219,24,12), (50,3,5), (84,12,6), (72,94,30), (210,216,45), (164,186,168), (161,53,36), (160,310,22), (240,141,283), (222,17,204), (237,96,88), (225,223,153), (241,0,139), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,9,10), (201,11,22), (228,30,3), (128,2,5), (178,2,1), (151,13,1), (213,9,1), (24,2,5), (85,2,5), (72,161,85), (210,322,169), (165,49,45), (162,20,17), (160,242,320), (240,288,47), (223,35,25), (238,36,34), (225,73,16), (241,0,140), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,11,3), (205,25,13), (232,6,13), (129,2,1), (179,3,2), (155,17,6), (217,16,5), (25,2,5), (86,3,1), (73,65,73), (210,171,11), (166,97,95), (163,62,60), (160,355,115), (240,266,33), (224,24,20), (239,39,38), (225,124,69), (241,0,141), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,1,12), (203,11,29), (230,27,35), (121,2,28), (171,11,10), (153,10,27), (215,15,30), (17,1,7), (78,21,18), (72,101,132), (210,283,134), (164,11,6), (161,102,97), (160,331,93), (240,350,124), (222,65,57), (237,58,54), (225,161,103), (241,0,142), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,2,9), (203,7,28), (230,10,21), (134,9,8), (184,2,1), (153,8,25), (215,3,22), (70,0,1), (91,5,4), (73,8,21), (210,280,124), (166,22,18), (163,14,10), (160,26,174), (240,174,313), (224,67,64), (239,61,59), (225,269,222), (241,0,143), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,7,8), (201,8,2), (228,5,16), (119,2,5), (169,6,7), (151,14,2), (213,4,19), (54,2,3), (76,5,9), (73,107,60), (210,20,251), (166,31,35), (163,61,73), (160,70,274), (240,130,284), (224,26,36), (239,54,57), (225,25,251), (241,0,144), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,5,10), (208,1,19), (235,3,8), (136,12,15), (186,1,4), (158,15,5), (220,21,10), (34,3,6), (93,17,5), (72,217,88), (210,143,371), (164,72,85), (161,100,117), (160,45,253), (240,222,366), (222,66,86), (237,82,85), (225,58,8), (241,0,145), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,6,7), (208,24,17), (235,27,2), (135,11,3), (185,1,2), (158,13,3), (220,11,2), (62,0,1), (92,5,8), (73,52,7), (210,135,364), (166,57,61), (163,12,25), (160,128,323), (240,26,200), (224,69,80), (239,76,78), (225,169,114), (241,0,146), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,6,7), (199,19,16), (226,13,21), (143,8,1), (193,3,5), (149,15,8), (211,14,6), (63,0,2), (100,2,4), (72,96,14), (210,31,272), (165,25,32), (162,19,28), (160,41,266), (240,10,179), (223,37,44), (238,6,8), (225,143,93), (241,0,147), (0,0,0)]
] = true := by decide +kernel

private theorem rows9 : EvenRows batch9 :=
  checkRows23_sound cycles_valid certificate9

private def batch10 : List ℕ := [1982213, 1982535, 1983135, 1983795, 1984395, 2124803, 2125599, 2132319, 2132363, 2133413, 2133735, 2141769, 2143185, 2143703, 2143785, 2144499]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate10 : checkRows23 cycles batch10 [
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,1,8), (200,19,20), (227,22,6), (142,6,10), (192,10,11), (150,1,14), (212,8,1), (53,1,2), (99,7,1), (73,94,99), (210,363,225), (166,88,106), (163,11,33), (160,233,108), (240,262,49), (224,71,93), (239,11,13), (225,64,13), (241,0,148), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,8,11), (202,11,13), (229,22,31), (120,8,20), (170,2,6), (152,9,25), (214,10,27), (16,1,2), (77,12,2), (72,97,126), (210,17,256), (164,157,193), (161,1,31), (160,309,204), (240,292,82), (222,2,47), (237,106,117), (225,120,68), (241,0,149), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,0,1), (110,6,12), (203,13,15), (230,22,39), (121,11,26), (171,4,9), (153,10,28), (215,14,30), (17,4,13), (78,13,4), (72,128,162), (210,188,43), (164,68,103), (161,186,9), (160,12,291), (240,344,138), (222,107,162), (237,139,7), (225,48,1), (241,0,150), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,2,9), (203,26,28), (230,11,31), (121,14,29), (171,20,23), (153,3,21), (215,19,9), (43,1,3), (78,3,12), (72,154,194), (210,151,9), (164,181,14), (161,49,83), (160,232,118), (240,99,269), (222,24,79), (237,24,39), (225,187,129), (241,0,151), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,12,6), (205,8,11), (232,21,3), (124,10,2), (174,1,3), (155,23,13), (217,19,9), (28,11,4), (81,7,1), (72,180,224), (210,319,181), (164,93,129), (161,29,66), (160,306,210), (240,151,318), (222,133,197), (237,74,81), (225,104,55), (241,0,152), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,4,5), (206,14,3), (233,15,28), (132,2,4), (182,3,5), (156,10,7), (218,17,12), (29,3,2), (89,1,4), (73,70,84), (210,156,108), (166,4,56), (163,103,41), (160,350,363), (240,34,354), (224,53,77), (239,67,44), (225,122,111), (241,0,166), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,10,5), (204,26,15), (231,27,5), (122,5,1), (172,4,1), (154,18,15), (216,28,26), (57,2,1), (79,4,6), (72,205,245), (210,349,316), (165,35,6), (162,18,47), (160,77,104), (240,24,342), (223,46,55), (238,2,37), (225,155,142), (241,0,167), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,9,11), (200,11,4), (227,26,13), (118,3,1), (168,3,1), (150,0,19), (212,5,2), (14,1,3), (75,1,3), (72,203,61), (210,299,261), (165,53,20), (162,3,36), (160,117,180), (240,367,314), (223,50,7), (238,0,35), (225,15,7), (241,0,168), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,5,8), (200,14,9), (227,23,12), (142,4,11), (192,6,2), (150,9,7), (212,13,11), (46,5,2), (99,6,2), (73,83,30), (210,195,155), (166,76,28), (163,55,6), (160,211,271), (240,2,323), (224,40,70), (239,63,41), (225,217,204), (241,0,169), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,0,2), (108,7,8), (201,8,2), (228,27,16), (119,7,1), (169,8,2), (151,0,21), (213,8,6), (15,1,3), (76,1,8), (73,28,87), (210,310,274), (166,99,54), (163,8,67), (160,262,321), (240,279,236), (224,81,12), (239,0,64), (225,74,63), (241,0,170), (0,0,0)],
  [(0,0,0), (0,5,8), (1,8,13), (9,1,2), (113,9,5), (206,1,19), (233,24,13), (126,13,3), (176,23,12), (156,4,1), (218,7,3), (31,8,3), (83,8,18), (72,208,82), (210,335,307), (164,183,89), (161,199,98), (160,339,31), (240,305,256), (222,25,91), (237,91,59), (225,132,118), (241,0,171), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,10,5), (204,17,15), (231,39,26), (122,3,2), (172,5,2), (154,0,28), (216,12,9), (18,1,3), (79,1,7), (72,38,28), (210,150,112), (165,10,47), (162,2,41), (160,217,327), (240,239,201), (223,52,15), (238,7,44), (225,196,183), (241,0,172), (0,0,0)],
  [(0,0,0), (0,10,8), (1,16,17), (6,2,1), (110,5,9), (203,17,18), (230,30,12), (121,13,10), (171,24,15), (153,13,11), (215,29,28), (43,0,5), (78,2,22), (72,42,51), (210,186,162), (164,42,175), (161,196,119), (160,55,197), (240,176,131), (222,26,120), (237,119,90), (225,32,18), (241,0,173), (0,0,0)],
  [(0,0,0), (0,4,8), (1,2,21), (11,0,2), (115,4,7), (208,20,22), (235,24,13), (135,4,2), (185,7,3), (158,0,21), (220,18,15), (33,4,3), (92,2,1), (73,48,56), (210,246,217), (166,73,37), (163,102,58), (160,168,304), (240,136,95), (224,55,6), (239,14,82), (225,203,192), (241,0,174), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,1,2), (112,1,6), (205,1,3), (232,1,23), (124,9,8), (174,5,15), (155,7,2), (217,3,2), (28,9,8), (81,6,4), (72,62,81), (210,361,332), (164,160,87), (161,169,89), (160,147,285), (240,227,193), (222,136,27), (237,9,133), (225,237,228), (241,0,175), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,2,1), (109,3,14), (202,22,23), (229,3,29), (125,5,3), (175,5,3), (152,17,14), (214,17,13), (71,0,1), (82,4,3), (72,148,175), (210,54,30), (165,15,57), (162,16,55), (160,278,28), (240,123,76), (223,47,14), (238,17,9), (225,234,226), (241,0,176), (0,0,0)]
] = true := by decide +kernel

private theorem rows10 : EvenRows batch10 :=
  checkRows23_sound cycles_valid certificate10

private def batch11 : List ℕ := [2145045, 2153153, 2154495, 2160713, 2163399, 2163945, 2170163, 2172135, 2181503, 2182299]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate11 : checkRows23 cycles batch11 [
  [(0,0,0), (0,4,8), (1,2,21), (11,1,2), (115,1,10), (208,3,5), (235,10,1), (136,3,2), (186,9,2), (158,6,4), (220,22,20), (34,5,4), (93,3,1), (72,112,149), (210,104,83), (164,184,111), (161,14,157), (160,52,207), (240,23,359), (222,168,62), (237,82,60), (225,14,8), (241,0,177), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,1,2), (107,12,8), (200,16,24), (227,21,15), (142,8,9), (192,4,1), (150,9,8), (212,12,11), (46,0,4), (99,3,5), (73,89,43), (210,99,69), (166,107,78), (163,101,71), (160,269,76), (240,369,337), (224,58,19), (239,28,18), (225,96,87), (241,0,178), (0,0,0)],
  [(0,0,0), (0,9,8), (1,10,3), (3,0,2), (107,6,11), (200,1,7), (227,10,5), (139,3,7), (189,6,2), (150,16,15), (212,16,15), (39,5,3), (96,2,8), (72,222,108), (210,346,326), (164,46,200), (161,12,170), (160,154,353), (240,261,240), (222,172,87), (237,111,93), (225,193,184), (241,0,179), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,0,11), (202,17,32), (229,14,7), (145,2,6), (195,6,4), (152,19,15), (214,9,4), (51,5,2), (102,1,4), (73,102,92), (210,139,109), (166,70,49), (163,52,32), (160,120,352), (240,330,307), (224,42,8), (239,24,17), (225,180,177), (241,0,180), (0,0,0)],
  [(0,0,0), (0,1,8), (1,6,1), (4,1,2), (108,3,10), (201,1,14), (228,4,28), (128,4,1), (178,5,3), (151,13,11), (213,2,1), (24,1,4), (85,1,4), (72,87,95), (210,146,131), (165,56,41), (162,15,5), (160,87,340), (240,226,212), (223,48,29), (238,36,31), (225,22,16), (241,0,181), (0,0,0)],
  [(0,0,0), (0,3,8), (1,18,7), (7,0,2), (111,8,5), (204,2,20), (231,19,9), (131,8,1), (181,12,9), (154,23,21), (216,24,22), (27,5,2), (88,1,10), (72,60,73), (210,208,185), (164,108,73), (161,10,188), (160,258,138), (240,122,106), (222,173,115), (237,135,128), (225,85,79), (241,0,182), (0,0,0)],
  [(0,0,0), (0,7,8), (1,20,19), (8,0,2), (112,0,3), (205,14,6), (232,10,8), (129,5,3), (179,5,4), (155,17,14), (217,8,5), (25,1,4), (86,2,6), (73,42,79), (210,367,357), (166,105,90), (163,51,40), (160,219,136), (240,210,196), (224,44,28), (239,39,34), (225,72,69), (241,0,183), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,8,7), (199,17,15), (226,15,14), (117,4,3), (167,4,2), (149,9,7), (211,18,17), (13,7,6), (74,3,1), (72,116,241), (210,309,294), (164,154,133), (161,166,149), (160,51,360), (240,187,170), (222,144,112), (237,94,84), (225,205,201), (241,0,184), (0,0,0)],
  [(0,0,0), (0,2,8), (1,12,15), (5,0,1), (109,6,11), (202,19,18), (229,11,10), (145,4,3), (195,3,2), (152,19,18), (214,5,4), (51,0,4), (102,7,5), (73,2,103), (210,37,35), (166,103,98), (163,98,96), (160,179,166), (240,325,322), (224,61,60), (239,75,73), (225,61,60), (241,0,185), (0,0,0)],
  [(0,0,0), (0,0,8), (1,0,9), (2,0,2), (106,0,7), (199,11,10), (226,17,16), (143,3,2), (193,7,6), (149,15,14), (211,7,6), (63,4,1), (100,1,8), (72,37,29), (210,237,236), (165,29,28), (162,14,13), (160,287,281), (240,312,311), (223,51,49), (238,6,5), (225,94,93), (241,0,186), (0,0,0)]
] = true := by decide +kernel

private theorem rows11 : EvenRows batch11 :=
  checkRows23_sound cycles_valid certificate11

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows (append_rows rows0 (append_rows rows1 rows2)) (append_rows rows3 (append_rows rows4 rows5))) (append_rows (append_rows rows6 (append_rows rows7 rows8)) (append_rows rows9 (append_rows rows10 rows11))))

end PascalColumnTwentyThree

open PascalColumnTwentyThree

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := allRows
