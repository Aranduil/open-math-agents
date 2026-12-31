import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier and polynomial expansion
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389527
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/79ad248e7941b6ad094ceb7bb68f2d4cf91bded9/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.lean

/-!
# Even digit weight in column 22 for 113 residues of 3240 r + 209

The absolute coefficients of the falling factorial sum to 22!, below
2^90. Write its value in blocks of 90 bits separated by constant
runs. For a zero run, division by the odd part of 22! evolves by doubling
the incoming remainder. A one run uses the same operation after shifting
the incoming remainder by one. A cycle stores cumulative digit parity at
each boundary used by a run. Two boundary values and the number of full
turns determine the parity on the entire run.

After cancelling common factors, the 2373 nonzero starting fractions
lie on 25 cycles. The kernel checks all 3842 segments in blocks of at
most 2^22 bits, including each return to the start. It also checks every
row against the given expansion. To bound peak memory, large cycles
are checked in pieces. Each piece carries its validity proof. I adapted
the division verifier from PR 386609. The cycle tables and references
below are specific to these 113 residues.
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

private def cycle1 : Orbit := (3556553, 1483751, [
  (360,837105,1), (720,190459,0), (1080,3100366,0), (1440,2453720,1),
  (1800,1807074,0), (2160,1160428,1), (2520,513782,1), (2880,3423689,0),
  (2999,2945577,0), (3240,2777043,0), (3600,2130397,0), (3960,1483751,0)
])

set_option maxRecDepth 4096 in
private def checkedCycle1 : {o : Orbit // OrbitValid o} :=
  ⟨cycle1, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle1_ok : OrbitValid cycle1 := checkedCycle1.property

private def cycle2 : Orbit := (10082827755, 5998351241, [
  (119,193795543,0), (1080,2200922606,1), (7560,9664834061,0), (7679,2027036953,1),
  (8640,5867405426,1), (15120,3248489126,1), (15239,3860278363,1), (16200,9533888246,1),
  (22680,6914971946,0), (22799,5693519773,0), (23760,3117543311,0), (30240,498627011,1),
  (30359,7526761183,1), (31320,6784026131,0), (37800,4165109831,1), (37919,9360002593,1),
  (38880,367681196,0), (45360,7831592651,1), (45479,1110416248,0), (46440,4034164016,1),
  (52920,1415247716,0), (53039,2943657658,1), (54000,7700646836,0), (60480,5081730536,0),
  (60599,4776899068,1), (61560,1284301901,0), (68040,8748213356,0), (68159,6610140478,0),
  (69120,4950784721,1), (75600,2331868421,1), (75719,8443381888,1), (76680,8617267541,1),
  (83160,5998351241,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle2 : {o : Orbit // OrbitValid o} :=
  ⟨cycle2, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle2_ok : OrbitValid cycle2 := checkedCycle2.property


private def arc3_0 : List Point := [
  (47880,185652648568,1), (283500,312790567168,0), (728399,199782800834,0), (1011899,38026205834,0),
  (1083600,62448042043,1), (1134000,60823563418,1), (1181880,328745021068,0), (1218899,45383267084,0),
  (1417500,96596656543,1), (1748099,126676325084,1), (2217600,205540414543,1), (2448180,153197639443,0),
  (3242099,226638543209,0), (3351600,348632787043,1), (3449099,233995604459,0), (3582180,296290011943,1),
  (3616380,231029422318,0), (3676680,68690187568,1), (3685500,23495118418,1), (4750380,14835511693,0),
  (4810680,211782560068,1), (4999680,115869194443,0), (5094180,247555653193,1), (6038399,169811417084,1),
  (6167880,193700977318,1), (6300180,234347506318,0), (6455099,309590643209,0), (6855779,258222555284,0),
  (7248899,72243947084,0), (7455899,79601008334,1), (7872599,219380234459,0), (8273279,168012146534,0),
  (11498879,235790924909,1), (12275399,204029158334,1), (12351899,34915502084,1), (12558899,42272563334,0),
  (12809279,94910608409,0), (13092779,292440296534,1), (13324500,161921435293,1), (13485899,106461688334,1),
  (13769399,303991376459,0), (14222880,177875889193,1), (14458500,305013807793,0), (14505599,33355212584,1),
  (14582099,223527839459,1), (15356880,320968261693,0), (15716099,295074025709,1), (15999599,133317430709,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_0 : {xs : List Point // Path 359286283125 (0,277017474043,0) xs} :=
  ⟨arc3_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_0_ok : Path 359286283125 (0,277017474043,0) arc3_0 := checkedArc3_0.property

private def arc3_1 : List Point := [
  (16318379,932791784,0), (16490880,104774351068,1), (16717680,277107338818,0), (16774380,140547444193,1),
  (16906680,181193973193,0), (17791380,223252662943,0), (17810100,17342837668,0), (18040680,324286345693,0),
  (18305399,230889838334,0), (18588899,69133243334,0), (18795899,76490304584,0), (18925380,7058752318,0),
  (19208880,42831845443,0), (19212599,216269530709,0), (19329779,326658037784,0), (19341180,83478374443,1),
  (19608599,355313050709,0), (20006399,338209117709,1), (20742599,67572953834,1), (20819099,257745580709,1),
  (21892680,46149929443,1), (24825899,103350984584,1), (25109399,300880672709,1), (25316399,308237733959,1),
  (25449599,250487271959,0), (26129880,243200667943,0), (26365500,11052303418,1), (27056099,291963321959,0),
  (27263099,299320383209,1), (27263880,27006757318,1), (28397880,170099129818,1), (28908180,18918927568,0),
  (29359379,105141367409,1), (29433600,46894523293,0), (29947680,30324841318,1), (30135899,73379600834,1),
  (30832380,72383531068,0), (30851100,225759988918,0), (31062899,137568725834,0), (31081680,173417213818,0),
  (31115880,108156624193,0), (31346399,335098413959,0), (32082599,64462250084,0), (32087279,233336925284,1),
  (32159099,254634876959,0), (32249880,251248996693,1), (32310180,88909761943,1), (32366099,261991938209,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_1 : {xs : List Point // Path 359286283125 (15999599,133317430709,1) xs} :=
  ⟨arc3_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_1_ok : Path 359286283125 (15999599,133317430709,1) arc3_1 := checkedArc3_1.property

private def arc3_2 : List Point := [
  (32499180,352282679443,1), (33293099,326181063209,0), (33895379,32039829284,1), (34650180,218793987568,1),
  (35596379,139359108659,0), (37190279,196008480284,1), (39170880,92331536068,1), (39813599,198642209459,1),
  (40415879,263787258659,0), (40699379,102030663659,0), (41340600,112219302043,0), (41674500,146367916543,0),
  (41722380,55003091068,1), (42402899,134458022084,0), (42686399,331987710209,1), (42739380,137708309818,1),
  (42758100,291084767668,1), (42856380,198095463568,1), (43083180,11142168193,1), (43427279,230226221534,1),
  (43892100,74890857043,0), (44156880,316573775443,1), (44217180,154234540693,0), (44289180,357220304443,0),
  (44633099,323070359459,0), (44840099,330427420709,0), (45123599,168670825709,0), (45256680,165640454443,0),
  (45290880,100379864818,1), (45423180,141026393818,0), (45540180,201413547568,1), (45706680,176799486943,0),
  (46557180,284118766318,0), (47712899,104486638334,0), (47974680,103697948818,1), (49130399,14276229584,0),
  (49547099,154055455709,0), (49659599,95569287584,1), (49943099,293098975709,1), (51153599,195531505709,1),
  (52495380,336521780443,1), (53345880,84554776693,1), (53531100,213317173918,1), (53629380,120327869818,0),
  (53949899,138704379584,1), (54083099,80953917584,0), (54763380,263420242318,0), (54767279,227115517784,1)
]

set_option maxRecDepth 4096 in
private def checkedArc3_2 : {xs : List Point // Path 359286283125 (32366099,261991938209,1) xs} :=
  ⟨arc3_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_2_ok : Path 359286283125 (32366099,261991938209,1) arc3_2 := checkedArc3_2.property

private def arc3_3 : List Point := [
  (54895680,304066771318,1), (55160399,41136909584,0), (55443899,238666597709,1), (55897380,47226331693,1),
  (56063880,22612271068,0), (57163680,230965233193,0), (57674099,67992651959,1), (57992879,294894296159,0),
  (58464180,349443545068,0), (58747680,25930355068,0), (60186899,172922120834,1), (60603599,312701346959,1),
  (60720779,63803570909,1), (60887099,150944751959,1), (61015680,312115100068,1), (64229879,329112037409,0),
  (65289899,135593675834,0), (65488500,277017474043,0)
]

set_option maxRecDepth 4096 in
private def checkedArc3_3 : {xs : List Point // Path 359286283125 (54767279,227115517784,1) xs} :=
  ⟨arc3_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc3_3_ok : Path 359286283125 (54767279,227115517784,1) arc3_3 := checkedArc3_3.property

private def cycle3 : Orbit := (359286283125, 277017474043, (arc3_0 ++ (arc3_1 ++ (arc3_2 ++ arc3_3))))

set_option maxRecDepth 4096 in
private lemma cycle3_ok : OrbitValid cycle3 :=
  ⟨by decide, by decide, (joinPath arc3_0_ok (joinPath arc3_1_ok (joinPath arc3_2_ok arc3_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc4_0 : List Point := [
  (907200,316831848643,0), (1417500,165651646393,0), (4157039,181906294109,1), (4599000,48136171393,1),
  (8001000,118127005768,1), (9096239,222068935859,0), (9379739,60312340859,0), (9600239,94184448359,0),
  (12814200,22870344268,0), (14231700,201735809893,0), (14419739,218612598359,0), (14458500,14782514518,1),
  (15333239,256286677109,0), (15497039,178795590359,0), (17640000,256553322643,1), (19908000,183451784518,1),
  (21042000,326544157018,1), (21734039,213013331609,1), (21853739,128747823359,1), (22137239,326277511484,1),
  (23587200,304389033643,0), (24721200,88195123018,0), (25004700,123968216143,1), (26837039,175684886609,1),
  (27272700,50866678018,1), (27460739,322821173984,0), (28090739,162965564609,1), (29767500,150098127643,0),
  (30681000,105684190768,1), (31815000,248776563268,0), (32280239,87963040859,1), (32790539,12372939734,0),
  (32910239,287393714609,1), (33414239,159509227109,0), (37762200,296612274268,1), (39179700,116191456768,1),
  (39594539,82363774109,1), (39714239,357384548984,0), (41674500,215422906393,0), (43092000,35002088893,1),
  (44130539,9262235984,0), (44414039,206791924109,1), (47407500,60578986393,1), (49952700,38423863018,1),
  (50367539,43479977234,0), (50651039,241009665359,0), (51274739,28859669609,1), (53581500,280747685143,0)
]

set_option maxRecDepth 4096 in
private def checkedArc4_0 : {xs : List Point // Path 359286283125 (0,346072463893,0) xs} :=
  ⟨arc4_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_0_ok : Path 359286283125 (0,346072463893,0) arc4_0 := checkedArc4_0.property

private def arc4_1 : List Point := [
  (54999000,100326867643,1), (56094239,153287819609,0), (56763000,163232210143,1), (56888039,275227406609,1),
  (57291239,29205303359,0), (58180500,342097675768,0), (60448500,268996137643,1), (62331239,187505560859,0),
  (62993700,246841014268,1), (63125039,309445147859,1), (63244739,225179639609,1), (63408539,147688552859,0),
  (63528239,63423044609,1), (64127700,30647103643,1), (65261700,173739476143,1), (65488500,346072463893,1)
]

set_option maxRecDepth 4096 in
private def checkedArc4_1 : {xs : List Point // Path 359286283125 (53581500,280747685143,0) xs} :=
  ⟨arc4_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc4_1_ok : Path 359286283125 (53581500,280747685143,0) arc4_1 := checkedArc4_1.property

private def cycle4 : Orbit := (359286283125, 346072463893, (arc4_0 ++ arc4_1))

set_option maxRecDepth 4096 in
private lemma cycle4_ok : OrbitValid cycle4 :=
  ⟨by decide, by decide, (joinPath arc4_0_ok arc4_1_ok rfl), by decide +kernel⟩


private def arc5_0 : List Point := [
  (311339,155428437203,0), (567000,336396488506,1), (2268000,84429484756,0), (2692739,266480561078,0),
  (2835000,239964672256,1), (3063420,183545393956,0), (3460079,98668462778,1), (3826739,62729465453,1),
  (4200239,79739583578,1), (4620420,336908026456,1), (4998420,81311868331,1), (5244239,257148449828,0),
  (5545379,73298945528,1), (6476400,328654292506,0), (6597720,290760983206,0), (7266420,344166335206,1),
  (7371000,47101039756,1), (8627339,218160962828,1), (9311400,28471380631,1), (9383339,321851087828,0),
  (9413579,196655630903,1), (10153739,177726751703,1), (10233720,295846736956,0), (11498879,171286113653,1),
  (11851920,79336818331,0), (12898739,229152116078,0), (13536839,138739264703,0), (13949579,100223814653,1),
  (14316239,64284817328,0), (14580839,316148130953,1), (15264900,224445716881,1), (15336720,258518291956,1),
  (15487920,84422572081,0), (17434739,132720299828,1), (17532900,128013900631,0), (17604720,162086475706,0),
  (17808239,149730417953,1), (17860500,50211743506,0), (18852239,327139284203,0), (19490339,236726432828,0),
  (19800900,31582084381,1), (20023920,250845222706,1), (21037079,353746170278,0), (21623220,101008054456,1),
  (22190220,256543241956,1), (22341420,82447522081,0), (22344239,53298601703,1), (23388239,230707467953,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_0 : {xs : List Point // Path 359286283125 (0,180861301006,0) xs} :=
  ⟨arc5_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_0_ok : Path 359286283125 (0,180861301006,0) arc5_0 := checkedArc5_0.property

private def arc5_1 : List Point := [
  (23761739,247717586078,1), (24026339,140294616578,1), (24458220,160111425706,1), (24609420,345301988956,1),
  (25106879,241276948028,0), (25176420,141550893331,1), (25542839,23223527828,1), (25826220,261628995706,1),
  (26506739,299142950453,0), (26649000,305289451006,1), (26877420,248870172706,1), (26880239,316153068578,1),
  (27144839,208730099078,0), (27924239,134275651703,1), (28094220,165197179456,1), (28188839,26852682203,1),
  (28297739,151285769828,0), (28691579,325749836528,0), (28917000,208857634756,1), (29001420,198481709581,0),
  (29642879,144845131778,0), (29712420,307973543956,0), (30290400,34692788131,0), (30362220,68765363206,1),
  (30929220,224300550706,1), (31080420,50204830831,0), (31307339,95288164703,0), (31416239,219721252328,1),
  (31680839,112298282828,0), (32679720,259653945706,0), (32724839,289707149078,1), (33098339,306717267203,1),
  (33125400,93796159381,0), (33227579,229318020278,0), (33348420,313059297706,0), (34178879,48413315528,0),
  (34614839,189646178453,1), (34645079,64450721528,0), (34947720,163222129456,1), (35393400,356650626256,1),
  (35805420,268472543956,1), (35843339,358142631578,0), (36183420,12876385831,0), (36730379,39081204278,1),
  (36882720,60988603831,1), (37634339,210285450953,0), (37763579,132886204028,1), (37782720,222325500706,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_1 : {xs : List Point // Path 359286283125 (23388239,230707467953,1) xs} :=
  ⟨arc5_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_1_ok : Path 359286283125 (23388239,230707467953,1) arc5_1 := checkedArc5_1.property

private def arc5_2 : List Point := [
  (37933920,48229780831,0), (38583720,168307883206,1), (39150720,323843070706,1), (39547739,291366191078,1),
  (39921239,308376309203,0), (40752839,278720933453,0), (41418720,227411254456,0), (41569920,53315534581,1),
  (42170339,113853634703,1), (43036920,10901335831,0), (43686720,130979438206,1), (43837920,316170001456,1),
  (44026920,8728780831,0), (44083739,194934374828,1), (44348339,87511405328,1), (44384879,11084870528,0),
  (44457239,211944492953,1), (45437220,166332833206,0), (46294920,271583247706,0), (46672920,15987089581,1),
  (46706339,17421818453,1), (46861920,67832152081,1), (48222839,259637012828,1), (48272220,225436204456,1),
  (48717900,59578418131,0), (48993239,115512676703,1), (49257839,8089707203,1), (49640220,326953774456,0),
  (50037239,292921542953,1), (50540220,129004388206,0), (50691420,314194951456,1), (50804579,125109444653,0),
  (51258420,110443855831,0), (51908220,230521958206,1), (52731000,274182413506,0), (53155739,2070742328,0),
  (53420339,253934055953,0), (54176220,134090141956,1), (54176339,357624180953,0), (54573239,196489726703,0),
  (54671400,255552754381,1), (54837839,89066757203,1), (54874379,12640222403,1), (55794420,276866506456,1),
  (57351420,70942855831,0), (57691739,264925209203,0), (57956339,157502239703,1), (58065239,281935327328,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_2 : {xs : List Point // Path 359286283125 (37782720,222325500706,1) xs} :=
  ⟨arc5_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_2_ok : Path 359286283125 (37782720,222325500706,1) arc5_2 := checkedArc5_2.property

private def arc5_3 : List Point := [
  (59373839,351921224078,1), (59410379,275494689278,0), (59619420,333797322706,0), (59876579,291532095278,1),
  (61029720,132115091956,1), (61263839,251860253453,0), (61698420,185520443956,1), (62265420,341055631456,1),
  (62492339,61070423453,0), (62601239,185503511078,1), (62964720,29881566331,0), (63297720,35683275706,1),
  (63645239,3626094203,1), (63864720,191218463206,1), (64283339,272499525953,0), (64382339,320295735953,1),
  (65232720,292736033206,0), (65488500,180861301006,1)
]

set_option maxRecDepth 4096 in
private def checkedArc5_3 : {xs : List Point // Path 359286283125 (58065239,281935327328,1) xs} :=
  ⟨arc5_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc5_3_ok : Path 359286283125 (58065239,281935327328,1) arc5_3 := checkedArc5_3.property

private def cycle5 : Orbit := (359286283125, 180861301006, (arc5_0 ++ (arc5_1 ++ (arc5_2 ++ arc5_3))))

set_option maxRecDepth 4096 in
private lemma cycle5_ok : OrbitValid cycle5 :=
  ⟨by decide, by decide, (joinPath arc5_0_ok (joinPath arc5_1_ok (joinPath arc5_2_ok arc5_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc6_0 : List Point := [
  (1208639,163253914478,0), (2626139,357672898853,1), (2835000,56239266931,1), (6607739,161249238728,1),
  (7162139,261241082603,1), (7497000,257225292556,1), (7881300,218929073056,0), (9883739,131524736228,1),
  (10149300,122497256806,0), (10716300,278032444306,0), (11143739,64817422478,0), (11301239,325943720603,0),
  (13450500,93913345681,1), (14816639,233244748853,1), (15252300,85168811806,0), (15679739,327671889353,0),
  (15837239,229511904353,0), (16234139,68377450103,1), (17860500,225772621306,1), (17986500,260335996306,0),
  (19352639,136812932603,1), (20254500,163904180056,1), (20695500,284875992556,0), (21205800,281143148056,0),
  (21349739,27488977478,0), (23473800,184711331806,1), (25741800,88279515556,1), (25885739,290343444353,1),
  (26208000,592233181,0), (27460739,27316160603,1), (28009800,351133982431,1), (28917000,25132229431,1),
  (29043000,59695604431,1), (29842139,138368284478,0), (30421739,193911628103,1), (31839239,29044329353,0),
  (33414239,125303328728,1), (33579000,226118255056,1), (34957739,97479811853,0), (36231300,91390219306,1),
  (36929639,32604356978,0), (39066300,150493590556,0), (39532500,62806308181,1), (41465639,295458823853,0),
  (41674500,291097400056,0), (41800500,325660775056,0), (44509500,350200771306,0), (45447239,99035163728,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_0 : {xs : List Point // Path 359286283125 (0,356422178806,0) xs} :=
  ⟨arc6_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_0_ok : Path 359286283125 (0,356422178806,0) arc6_0 := checkedArc6_0.property

private def arc6_1 : List Point := [
  (45604739,875178728,0), (47419139,34159708853,0), (50537639,102595191353,0), (51823800,57172478056,1),
  (52857000,125020383181,0), (54658800,116275849306,1), (56491139,200582359478,0), (57228239,157965718103,0),
  (59535000,160447842556,1), (59661000,195011217556,0), (60612300,312250185556,1), (61027139,104150543228,0),
  (61606739,159693886853,0), (63024239,354112871228,0), (63181739,255952886228,0), (65488500,356422178806,0)
]

set_option maxRecDepth 4096 in
private def checkedArc6_1 : {xs : List Point // Path 359286283125 (45447239,99035163728,0) xs} :=
  ⟨arc6_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc6_1_ok : Path 359286283125 (45447239,99035163728,0) arc6_1 := checkedArc6_1.property

private def cycle6 : Orbit := (359286283125, 356422178806, (arc6_0 ++ arc6_1))

set_option maxRecDepth 4096 in
private lemma cycle6_ok : OrbitValid cycle6 :=
  ⟨by decide, by decide, (joinPath arc6_0_ok arc6_1_ok rfl), by decide +kernel⟩


private def arc7_0 : List Point := [
  (16200,327104432999,1), (22680,576556210574,1), (45360,920288974949,0), (68159,1022524217887,1),
  (90720,549057589424,1), (113400,892790353799,1), (136080,177826203899,0), (136199,1008774907312,1),
  (158760,521558968274,1), (174960,615839955074,0), (181440,865291732649,0), (226919,637543521787,0),
  (243000,588341333924,0), (265680,932074098299,0), (272160,122828961599,0), (288360,217109948399,0),
  (294959,623794211212,0), (311040,560842712774,1), (340200,95330340449,0), (356400,189611327249,1),
  (362880,439063104824,1), (379080,533344091624,1), (385560,782795869199,0), (385679,252562825687,0),
  (424440,162112706099,0), (430920,411564483674,0), (453719,238813515112,1), (469800,849578234849,0),
  (476280,40333098149,0), (492480,134614084949,0), (498960,384065862524,0), (537840,822079613699,0),
  (544320,12834476999,1), (544439,926279043862,0), (567000,356567241374,1), (583200,450848228174,0),
  (605880,794580992549,0), (612360,1044032770124,0), (612479,912529733287,1), (635040,329068620224,0),
  (651240,423349607024,0), (657720,672801384599,0), (673920,767082371399,0), (696600,52118221499,1),
  (703199,541298347762,0), (741960,739583750249,1), (748440,989035527824,0), (764640,24619600349,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_0 : {xs : List Point // Path 1058696914275 (0,232823446199,0) xs} :=
  ⟨arc7_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_0_ok : Path 1058696914275 (0,232823446199,0) arc7_0 := checkedArc7_0.property

private def arc7_1 : List Point := [
  (771239,527549037187,0), (816480,961536906674,0), (832680,1055817893474,0), (839160,246572756774,0),
  (855360,340853743574,0), (861840,590305521149,1), (861959,156317651662,1), (878040,684586507949,0),
  (907200,219074135624,1), (929880,562806899999,1), (929999,142568341087,1), (952560,906539664374,1),
  (968760,1000820651174,1), (991440,285856501274,1), (997920,535308278849,0), (1020719,830033869837,0),
  (1036800,973322030024,1), (1043280,164076893324,0), (1065960,507809657699,1), (1082160,602090644499,0),
  (1088640,851542422074,1), (1088759,816284559262,0), (1104840,945823408874,1), (1111320,136578272174,0),
  (1134000,480311036549,0), (1156680,824043800924,1), (1172880,918324787724,0), (1179479,445053173737,0),
  (1240920,890826166574,1), (1247400,81581029874,1), (1247519,431303863162,0), (1263600,175862016674,0),
  (1286280,519594781049,0), (1338239,60072477637,0), (1354320,492096159899,0), (1360800,741547937474,0),
  (1377000,835828924274,0), (1383480,26583787574,0), (1406160,370316551949,1), (1406279,46323167062,0),
  (1422360,464597538749,1), (1451520,1057782080699,1), (1467720,93366153224,0), (1474200,342817930799,0),
  (1490400,437098917599,1), (1496880,686550695174,1), (1496999,733788695812,1), (1519560,1030283459549,0)
]

set_option maxRecDepth 4096 in
private def checkedArc7_1 : {xs : List Point // Path 1058696914275 (764640,24619600349,0) xs} :=
  ⟨arc7_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_1_ok : Path 1058696914275 (764640,24619600349,0) arc7_1 := checkedArc7_1.property

private def arc7_2 : List Point := [
  (1535760,65867532074,1), (1558440,409600296449,0), (1565039,720039385237,0), (1587600,1002784838399,1),
  (1610280,287820688499,1), (1626480,382101675299,0), (1632960,631553452874,0), (1649160,725834439674,1),
  (1655640,975286217249,1), (1655759,348807999712,1), (1701000,604054831724,0), (1723680,947787596099,1),
  (1723799,335058689137,1), (1739880,1042068582899,1), (1746360,232823446199,1)
]

set_option maxRecDepth 4096 in
private def checkedArc7_2 : {xs : List Point // Path 1058696914275 (1519560,1030283459549,0) xs} :=
  ⟨arc7_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc7_2_ok : Path 1058696914275 (1519560,1030283459549,0) arc7_2 := checkedArc7_2.property

private def cycle7 : Orbit := (1058696914275, 232823446199, (arc7_0 ++ (arc7_1 ++ arc7_2)))

set_option maxRecDepth 4096 in
private lemma cycle7_ok : OrbitValid cycle7 :=
  ⟨by decide, by decide, (joinPath arc7_0_ok (joinPath arc7_1_ok arc7_2_ok rfl) rfl), by decide +kernel⟩


private def arc8_0 : List Point := [
  (442379,428005519862,0), (955800,906119340274,1), (1871219,674933183537,0), (2770200,626467073149,0),
  (2901539,728339523062,1), (3402119,708528784037,0), (3742200,361168481899,0), (5453039,784332190562,1),
  (5953619,764521451537,1), (6293700,473153816899,0), (9355500,607536218899,0), (10424700,962423078149,1),
  (10556039,896317525562,0), (10692119,252588491537,1), (11056619,876506786537,1), (11576639,918714592562,0),
  (12077219,898903853537,1), (12757500,756849998899,0), (12976200,1074408413149,1), (13199879,707968857362,1),
  (13948200,809109821899,0), (16159619,988492121537,0), (16264800,500172500899,0), (17180219,1010889188537,1),
  (18302879,819954192362,0), (18816300,612157835899,1), (19051200,1033080491899,0), (20762039,42429346187,1),
  (21367800,724143170899,1), (21602700,67206977524,1), (24154200,179192312524,0), (24470219,554948896037,0),
  (25733700,556476238774,0), (26467679,999130728362,0), (26470800,948113840899,0), (29437139,232804415687,0),
  (29937719,212993676662,1), (31573800,94225661524,0), (33388200,892432243774,1), (34020119,302581944662,1),
  (34125300,206210996524,1), (34360200,627133652524,0), (34540139,344789750687,0), (34676219,778919566037,1),
  (35040719,324979011662,0), (35939700,1004417578774,1), (36673679,145242548987,1), (38622539,434378018687,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_0 : {xs : List Point // Path 1077858849375 (0,196923323899,0) xs} :=
  ⟨arc8_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_0_ok : Path 1077858849375 (0,196923323899,0) arc8_0 := checkedArc8_0.property

private def arc8_1 : List Point := [
  (39123119,414567279662,0), (39463200,851104322524,0), (41042700,150529399399,0), (41266379,246029350487,0),
  (41779800,542167001524,1), (43861619,980493169037,0), (44566200,1075074992524,1), (45246719,548949681662,0),
  (45927000,56941655149,0), (46369379,358014685487,1), (47433719,1058882903537,0), (48583800,840794561524,1),
  (48697200,486485404399,0), (48828539,658348688687,1), (49329119,638537949662,1), (49669200,221186813149,0),
  (52220700,333172148149,0), (52536719,93009389162,0), (52901219,716927684162,0), (53581500,392897660149,1),
  (54067619,126604989662,1), (54534179,537191221487,1), (56351700,822441409399,1), (56619119,182597657162,0),
  (57503639,848723758187,1), (59875200,669128153149,0), (61236000,728853665149,1), (62606639,960709093187,1),
  (62937000,803510555149,0), (64229879,749963357987,0), (65294219,372972726662,1), (67189619,1030486622162,1),
  (67291679,817154558987,1), (67529700,1005084158149,1), (70081200,39210643774,1), (70397219,484958061662,1),
  (72397800,808132172149,0), (75864719,143002842287,1), (76545000,322906825774,0), (76987379,1029926695487,1),
  (77500800,1032102842149,1), (77735700,375166648774,0), (78246000,397563715774,1), (80287200,487151983774,0),
  (80603219,708928731662,1), (82600679,75251714612,1), (82603800,178214662774,0), (83154719,764921399162,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_1 : {xs : List Point // Path 1077858849375 (38622539,434378018687,1) xs} :=
  ⟨arc8_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_1_ok : Path 1077858849375 (38622539,434378018687,1) arc8_1 := checkedArc8_1.property

private def arc8_2 : List Point := [
  (85152179,131244382112,0), (85155300,290199997774,1), (85390200,711122653774,1), (86856300,364856887774,0),
  (86969700,10547730649,1), (88452000,845505055774,0), (89788619,910502334662,0), (90153119,456561780287,0),
  (90255179,243229717112,1), (90493200,935093323774,0), (92809800,626156002774,0), (93224639,554762253812,1),
  (93555000,1069475725774,1), (93725219,534951514787,0), (94510800,700812892774,0), (94755539,588357854312,0),
  (95256119,568547115287,0), (96106500,103602211399,0), (97807619,624539782787,0), (97912800,850126672774,0),
  (98463719,23018554787,0), (98828219,646936849787,0), (100699200,305175814399,0), (102165300,1036768897774,1),
  (102278700,682459740649,0), (102410039,756335856812,1), (103015800,1074097342774,1), (103931219,758922184787,1),
  (104716800,70895383399,1), (105802200,529146484399,0), (107381700,906430410649,0), (108013619,848510452787,0),
  (109714500,700857331399,1), (110156879,679972523612,1), (110905200,753117154399,1), (111221219,302981892287,1),
  (111415500,775514221399,1), (111585719,926900187287,0), (112484700,52542231274,1), (112752119,336577492787,1),
  (113116619,960495787787,0), (115259879,791957858612,0), (117474300,630822058399,1), (117587700,276512901274,0),
  (118559700,11214310024,0), (119070000,33611377024,1), (120406619,504555495287,1), (121291139,92822746937,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_2 : {xs : List Point // Path 1077858849375 (83154719,764921399162,0) xs} :=
  ⟨arc8_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_2_ok : Path 1077858849375 (83154719,764921399162,0) arc8_2 := checkedArc8_2.property

private def arc8_3 : List Point := [
  (122690700,500483571274,0), (123322619,106607608412,1), (125373539,182411014937,1), (125874119,162600275912,1),
  (126214200,347170315024,1), (126530219,638937897287,0), (127793700,724454241274,1), (128530800,38232994024,1),
  (131317200,571140985024,0), (131497139,316793416937,0), (132783300,224875219024,1), (132896700,948424911274,1),
  (135334800,336860554024,0), (135579539,406381684937,1), (136182179,173238882737,1), (138631619,442563613412,1),
  (139652219,464960680412,1), (143102700,318507401899,0), (146391300,822130339024,0), (146626200,165194145649,0),
  (148337039,686345022437,1), (148473119,42615988412,0), (149177700,277179480649,1), (149357639,708742089437,1),
  (149688000,299576547649,1), (149858219,688931350412,1), (150643800,1008772564024,1), (151494300,1046101009024,0),
  (153308700,766448741899,0), (153440039,798330357437,0), (154280700,501150150649,1), (156492119,834512285912,1),
  (156597300,192212829649,0), (157148219,232991057912,0), (157512719,856909352912,0), (158679119,266586658412,0),
  (159145679,677172890237,1), (159383700,725120820649,1), (159894000,747517887649,1), (160963200,24545897524,0),
  (161935200,837106155649,0), (165952800,602825724649,1), (166197539,434845562,1), (167718719,3021173537,1),
  (168617700,360501902524,0), (169249619,36616774037,1), (169589700,95203311274,1), (170950500,154928823274,1)
]

set_option maxRecDepth 4096 in
private def checkedArc8_3 : {xs : List Point // Path 1077858849375 (121291139,92822746937,1) xs} :=
  ⟨arc8_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_3_ok : Path 1077858849375 (121291139,92822746937,1) arc8_3 := checkedArc8_3.property

private def arc8_4 : List Point := [
  (171300539,112420180562,0), (171436619,546549995912,1), (171801119,92609441537,0), (173607300,938781729649,1),
  (173720700,584472572524,0), (174457800,976110174649,0), (176403539,224405515562,0), (177244200,431159316274,1),
  (177424139,246802582562,0), (179795700,543144651274,0), (179975639,302795250062,0), (182347200,655129986274,0),
  (183926700,1032413912524,1), (184058039,392383518062,0), (184663800,346192665274,0), (185078639,414780585062,0),
  (185214719,848910400412,1), (185579219,394969846037,1), (186259500,826840833274,0), (187212179,215233383362,0),
  (189029700,178525733149,1), (189297119,938498668412,0), (189661619,484558114037,0), (190001700,991085991274,0),
  (190181639,526765920062,1), (194264039,616354188062,1), (194400119,1050484003412,0), (195104700,137197811899,1),
  (196465500,196923323899,0)
]

set_option maxRecDepth 4096 in
private def checkedArc8_4 : {xs : List Point // Path 1077858849375 (170950500,154928823274,1) xs} :=
  ⟨arc8_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc8_4_ok : Path 1077858849375 (170950500,154928823274,1) arc8_4 := checkedArc8_4.property

private def cycle8 : Orbit := (1077858849375, 196923323899, (arc8_0 ++ (arc8_1 ++ (arc8_2 ++ (arc8_3 ++ arc8_4)))))

set_option maxRecDepth 4096 in
private lemma cycle8_ok : OrbitValid cycle8 :=
  ⟨by decide, by decide, (joinPath arc8_0_ok (joinPath arc8_1_ok (joinPath arc8_2_ok (joinPath arc8_3_ok arc8_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc9_0 : List Point := [
  (874260,2831500083274,1), (5545379,1046564634662,1), (6618899,1682620599437,0), (14556899,419674876937,1),
  (14685300,1803525071749,1), (21701099,576454345937,1), (22521359,618407370512,0), (23088359,66257454887,1),
  (23405879,1438513307162,0), (24479399,2074569271937,1), (26786160,2377648406149,0), (30742740,2477490146224,0),
  (31439340,2383413577099,0), (31889160,2139679569274,0), (34671240,1909342325599,1), (36542340,2145444740224,1),
  (39774240,1671373488724,0), (40948859,458206127387,1), (45711659,1640584622762,0), (54760979,330169561037,1),
  (58060800,1397578232374,1), (58242359,1402304715512,0), (58538160,3052671119899,1), (58809359,850154799887,1),
  (59126879,2222410652162,0), (63005159,2584683210887,0), (63787500,2316169049749,0), (68890500,2078200212874,0),
  (69525659,1085324003387,0), (69764760,1235709059524,0), (70161660,1971701566774,0), (70886340,2545614558349,1),
  (72621479,722118233537,1), (74867760,997740222649,0), (75282599,1752300363437,1), (75989340,2307645721474,1),
  (78060899,16838741312,1), (79221240,1833574469974,1), (81432659,2424481967762,0), (83575800,207734047999,1),
  (85998899,1987469566937,0), (90481979,1114066906037,1), (98726159,135004007762,1), (99293159,2816430640262,1),
  (99633240,881699122474,1), (111003599,2536197708437,1), (112390859,2026000817387,0), (113140260,829762220149,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_0 : {xs : List Point // Path 3233576548125 (0,440414688499,0) xs} :=
  ⟨arc9_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_0_ok : Path 3233576548125 (0,440414688499,0) arc9_0 := checkedArc9_0.property

private def arc9_1 : List Point := [
  (114261840,2139667718974,0), (116586659,526952680262,1), (119364840,1901698882099,0), (123107159,2261170020887,1),
  (123293340,1333551061474,1), (126951300,3035363756749,1), (130251359,2417949489887,0), (132531660,1218911259274,0),
  (146724599,86518505312,0), (147544859,128471529887,0), (148111859,2809898162387,0), (148808340,143706877099,1),
  (152874659,758700109637,0), (155641500,1266306534124,0), (158828159,3045067365887,1), (164585099,478467177812,1),
  (170168159,1702798697762,0), (170735159,1150648782137,1), (171925740,2360838755599,0), (176688659,203439490262,1),
  (177028740,2122869918724,0), (182030760,2467547744524,1), (183832859,360218959262,1), (185223899,2368530776312,0),
  (186259500,3072070060999,0), (187133760,2229578907649,0), (188028659,2094747370262,0), (188595659,1542597454637,0),
  (191487240,3065413154974,1), (192633660,2727602578024,1), (195415740,2497265334349,1), (201126359,1304317547387,1),
  (202010879,2124423484037,1), (218166599,1654313195312,0), (218805300,1985501241124,1), (219282660,407017580524,0),
  (219553859,1144116304262,1), (220404240,1716923079349,1), (226033740,1069452313099,1), (226527840,137929855849,0),
  (229635000,2666123221624,0), (229759740,2897435152474,1), (230906160,2559624575524,1), (231630840,3133537567099,1),
  (235559340,2565389746474,0), (236009160,2321655738649,1), (236847359,2088214892387,1), (254707859,2480163564887,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_1 : {xs : List Point // Path 3233576548125 (113140260,829762220149,0) xs} :=
  ⟨arc9_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_1_ok : Path 3233576548125 (113140260,829762220149,0) arc9_1 := checkedArc9_1.property

private def arc9_2 : List Point := [
  (255274859,1928013649262,0), (256665899,702748918187,1), (260037659,3110392144637,0), (261074340,1375545562099,1),
  (264306240,901474310599,1), (265991159,2163182852762,0), (267907500,2498145219124,0), (268781760,1655654065774,1),
  (269086979,1799977082912,1), (269409240,663505473724,1), (269903340,2965559564599,0), (273452879,458641625912,0),
  (274526399,1094697590687,1), (275006340,2727590727724,1), (279384660,1915708899274,1), (292798800,151741380499,0),
  (294397740,3116739766849,0), (295758659,660712941512,1), (300324899,223700540687,1), (303753240,1063675291849,1),
  (304449840,969598722724,0), (308289359,422433034262,1), (309173879,1242538970912,1), (310247399,1878594935687,0),
  (317260260,1011738389524,0), (318381840,2321643888349,0), (325329599,772428682187,0), (326149859,814381706762,1),
  (332670240,2948761764349,0), (341901000,664385358499,1), (343172160,557886712399,1), (343190099,1164377354687,1),
  (343896840,1131799703974,0), (344010359,1206330379262,0), (344577359,654180463637,1), (347128740,657728452474,0),
  (348999840,893830867099,0), (352928340,325683046474,1), (353906399,1399546558187,0), (356160240,3085188343099,0),
  (358389479,526143897287,0), (362437859,1046129136137,0), (366633659,2780657547137,1), (376045740,2542814924974,0),
  (380027160,994940589274,0), (384494159,3172606219637,1), (385061159,2620456304012,0), (386547660,151939873024,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_2 : {xs : List Point // Path 3233576548125 (254707859,2480163564887,0) xs} :=
  ⟨arc9_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_2_ok : Path 3233576548125 (254707859,2480163564887,0) arc9_2 := checkedArc9_2.property

private def arc9_3 : List Point := [
  (389627399,2183443903187,0), (390504240,251781613099,1), (391200840,157705043974,0), (391253760,2411555077024,1),
  (391650660,3147547584274,1), (394110479,1310041242287,0), (395607240,13812776224,0), (399961800,1621548902374,1),
  (400439160,43065241774,0), (402354659,330978344012,1), (415452359,2774125069262,1), (416019240,2295513976849,1),
  (429526260,2243577074524,0), (429831479,2093938587287,0), (430647840,319906025224,1), (432492599,3124120717187,1),
  (433879859,2613923826137,1), (434629260,2005608237649,0), (435750840,81937188349,0), (438075659,1114875689012,0),
  (447691979,2485887259787,1), (448440300,977633226124,1), (448917660,2632726113649,1), (451173359,324445866137,1),
  (451740359,3005872498637,0), (452057879,1144551802787,0), (456162840,2363638388974,0), (461069399,517662045062,0),
  (464497740,1651598300599,0), (465194340,1557521731474,0), (465552479,2877835932287,0), (468213599,674441514062,0),
  (469600859,164244623012,1), (473529240,845481643099,0), (473796659,1898773034012,1), (474363659,1346623118387,0),
  (487190160,2464748111149,1), (487778879,1928449147787,1), (491657159,2290721706512,1), (493941240,3127182843724,1),
  (496790399,1301559390062,1), (498177659,791362499012,0), (498416760,647786050774,0), (499538340,1957691549599,1),
  (502645500,1252308367249,0), (504641340,1719722712724,1), (506712899,2956453785062,0), (508569840,1151574892099,0)
]

set_option maxRecDepth 4096 in
private def checkedArc9_3 : {xs : List Point // Path 3233576548125 (386547660,151939873024,0) xs} :=
  ⟨arc9_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_3_ok : Path 3233576548125 (386547660,151939873024,0) arc9_3 := checkedArc9_3.property

private def arc9_4 : List Point := [
  (509019660,907840884274,1), (521795099,1850287531562,0), (522615359,1892240556137,1), (523182359,1340090640512,0),
  (536790240,3130737933724,1), (536994479,1212054074162,0), (537316740,2721236004349,0), (539655599,2242236204062,1),
  (540475859,2284189228637,0), (541042859,1732039313012,1), (542419740,2483267167474,0), (545238659,232991175887,1),
  (546895260,3870374524,1), (548016840,1313775873349,0), (551248740,839704621849,1), (551945340,745628052724,1),
  (559220879,262667289662,1), (560294399,898723254437,0), (560706300,2209471911124,0), (561183660,630988250524,1),
  (562305240,1940893749349,1), (565809300,1971503074249,1), (568232399,2869354080062,1), (569619659,2359157189012,0),
  (577460340,2789360416474,0), (578154899,1290671926937,1), (581526659,464738605262,1), (585795240,2077320328099,0),
  (587480159,2751105861512,1), (589396500,440414688499,1)
]

set_option maxRecDepth 4096 in
private def checkedArc9_4 : {xs : List Point // Path 3233576548125 (508569840,1151574892099,0) xs} :=
  ⟨arc9_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc9_4_ok : Path 3233576548125 (508569840,1151574892099,0) arc9_4 := checkedArc9_4.property

private def cycle9 : Orbit := (3233576548125, 440414688499, (arc9_0 ++ (arc9_1 ++ (arc9_2 ++ (arc9_3 ++ arc9_4)))))

set_option maxRecDepth 4096 in
private lemma cycle9_ok : OrbitValid cycle9 :=
  ⟨by decide, by decide, (joinPath arc9_0_ok (joinPath arc9_1_ok (joinPath arc9_2_ok (joinPath arc9_3_ok arc9_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc10_0 : List Point := [
  (1915499,506554905938,1), (9593640,3007340440651,0), (11748240,1939124772901,0), (12412559,137666917238,0),
  (12802979,2823057475088,1), (13747860,3092117486851,1), (22618559,2713329622238,1), (26036640,2683827250651,1),
  (26547059,471178797863,0), (27454140,2321430263776,1), (28036260,603243416476,0), (30289259,1415588456363,0),
  (31608360,2406207309976,0), (35392259,2703419808863,1), (35902559,2832202944113,1), (35974260,2454112147726,1),
  (36514800,858652932376,1), (38714879,2895225802088,0), (41005559,886457748488,1), (42933240,433544157901,0),
  (43817879,949480606463,0), (44780699,1623608622563,1), (49850640,1769280348151,1), (54375300,172742755501,0),
  (54986699,965694779438,1), (55496999,1094477914688,0), (60793740,2981210529151,1), (63175140,949609910026,0),
  (66384479,177403935713,1), (67711140,1083370171276,1), (69922559,1717015649738,0), (71097059,2013421278488,0),
  (71487479,1465235288213,0), (71695260,1082291793976,0), (78767759,715680112613,0), (79618140,626096720026,1),
  (80128559,1059101806613,0), (81617760,1779089433976,1), (83190240,2429060613526,0), (83870759,2003511465113,0),
  (88973759,57766269488,0), (89302500,555981457501,0), (89555760,396381617101,1), (90148259,354171898238,1),
  (94076759,1345597621988,1), (94587059,1474380757238,0), (96514740,1609390175401,0), (97399379,1537403615213,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_0 : {xs : List Point // Path 3233576548125 (0,751955793751,0) xs} :=
  ⟨arc10_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_0_ok : Path 3233576548125 (0,751955793751,0) arc10_0 := checkedArc10_0.property

private def arc10_1 : List Point := [
  (97478640,3173763091276,0), (101050740,1743150436651,0), (102557999,36838639688,0), (103050360,2896143150601,1),
  (108568199,1553617788188,0), (109078499,1682400923438,1), (114862979,2711072140088,1), (116756640,2125455927526,0),
  (118911240,1057240259776,0), (120910860,2210232973726,1), (125023500,2417737651876,0), (125276760,2258137811476,0),
  (128607059,359193462863,1), (129781559,655599091613,1), (133710059,1647024815363,1), (137452259,2591434473863,1),
  (139153140,1573306011901,1), (142555259,645689278238,0), (142884000,1731827475001,1), (143677800,3210344967376,0),
  (148832759,2229926259488,0), (150096240,2785236192901,1), (152477640,753635573776,1), (156631860,838412619976,0),
  (157013640,887395835026,1), (157046699,853709444438,0), (161538300,2524434790501,1), (166289879,2755244133338,0),
  (173547479,1353249953213,1), (178650479,2641081305713,0), (183753479,695336110088,0), (185817240,1413415839151,1),
  (188780760,897204920851,0), (190353240,1547176100401,1), (196718760,2748073652101,1), (198672059,1873439609738,1),
  (201239759,2521443639488,1), (202414259,2817849268238,0), (206342759,575698443863,1), (207517259,872104072613,0),
  (208213740,861265923526,0), (210595140,2063241852526,0), (211445759,1863529796363,1), (214326000,2221763315626,1),
  (214579260,2062163475226,0), (215731199,2729463805688,1), (220834199,783718610063,1), (225937199,2071549962563,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_1 : {xs : List Point // Path 3233576548125 (97399379,1537403615213,0) xs} :=
  ⟨arc10_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_1_ok : Path 3233576548125 (97399379,1537403615213,0) arc10_1 := checkedArc10_1.property

private def arc10_2 : List Point := [
  (226074240,175355746651,1), (228073860,1328348460601,1), (231040199,125804766938,0), (232186500,1535853138751,0),
  (241780140,557661237526,0), (242047559,3119276461613,0), (243934740,2723022117901,1), (247150559,1173531265988,0),
  (252253559,2461362618488,1), (254821259,3109366648238,0), (257259240,1903351679776,1), (258223140,234148047526,1),
  (259924259,1163621452613,0), (261098759,1460027081363,1), (263836559,2150958822863,0), (264176640,5511321901,1),
  (265027259,2451452805113,0), (266201759,2747858433863,1), (273452879,697513602713,0), (275119740,1217441502901,1),
  (276083640,2781814418776,1), (278555879,1985344955213,1), (284621699,713727775688,0), (286561800,956640100501,0),
  (292980240,531531326026,1), (295943760,15320407726,0), (301122479,1213268284463,1), (302992499,2116344096563,0),
  (305835059,3049285627238,1), (313505759,1751544461363,0), (313804260,2562986778976,0), (314680259,2047950090113,1),
  (315376740,3212957958526,0), (317758140,1181357339401,0), (321489000,1339878802501,1), (322521059,793136635988,0),
  (331082640,361686901276,1), (333100199,13819431938,1), (333237240,2527047781651,0), (336979559,1208415586613,1),
  (338203199,1301650784438,0), (340143300,2132486118001,1), (353097360,2994130318726,1), (353479140,3043113533776,1),
  (354703979,1801191293213,1), (355156499,2346536174063,1), (356573999,2704267105313,0), (358003800,1446575941126,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_2 : {xs : List Point // Path 3233576548125 (225937199,2071549962563,1) xs} :=
  ⟨arc10_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_2_ok : Path 3233576548125 (225937199,2071549962563,1) arc10_2 := checkedArc10_2.property

private def arc10_3 : List Point := [
  (364422240,1021467166651,0), (365386140,2585840082526,1), (368958240,1155227427901,0), (373364759,690127903238,0),
  (375070500,2515724820001,1), (375864300,760665764251,0), (377293259,1681553626988,1), (378467759,1977959255738,1),
  (382282740,335556989776,0), (384664140,1537532918776,0), (386818740,469317251026,0), (388818360,1622309964976,1),
  (393184260,1670214802726,1), (396887699,3177405145688,1), (401107140,1214019728776,0), (403106760,2367012442726,1),
  (403634999,1646627830313,1), (404679240,3016983622276,1), (406678860,936399788101,1), (410155499,58613565938,0),
  (413840999,988713987188,1), (420967260,1681102265851,0), (424539360,250489611226,0), (424921140,299472826276,1),
  (434787059,23237457863,0), (435961559,319643086613,0), (437152259,620137068863,1), (438245640,2713378936276,0),
  (442255259,1907968421363,0), (442399860,2798155982476,1), (442781640,2847139197526,0), (444142559,2384261604113,1),
  (457216499,2234550839063,1), (459451559,3014179113488,1), (468839999,1934367927188,1), (472525499,2864468348438,0),
  (476121240,273342914776,0), (482486760,1474240466476,0), (488368559,611160466613,1), (489445740,2687249024776,0),
  (491827140,655648405651,1), (493471559,1898991819113,0), (493981740,2821009286026,1), (495836759,2495891430113,1),
  (495981360,740425451851,1), (507419759,2185487634488,0), (507930059,2314270769738,1), (509687640,3203314776901,1)
]

set_option maxRecDepth 4096 in
private def checkedArc10_3 : {xs : List Point // Path 3233576548125 (358003800,1446575941126,1) xs} :=
  ⟨arc10_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_3_ok : Path 3233576548125 (358003800,1446575941126,1) arc10_3 := checkedArc10_3.property

private def arc10_4 : List Point := [
  (511842240,2135099109151,0), (513033059,368525574113,1), (515900999,876728652188,0), (518207760,102420112726,0),
  (518748300,1740537445501,1), (526106999,218814809063,1), (527548140,2517404600026,1), (528130260,799217752726,1),
  (531209999,1506646161563,1), (537730499,3152208445313,1), (543124559,1495489104113,1), (543514979,947303113838,0),
  (547053059,2486914827863,0), (549418259,3083814438863,0), (549944640,1965254684401,0), (552156059,541169632238,0),
  (553330559,837575260988,1), (554469300,368717091751,1), (560887740,3177184865401,0), (561851640,1507981233151,0),
  (569426879,1019471440838,0), (571536000,1437865970626,0), (571789260,1278266130226,0), (574529879,2307302793338,0),
  (574585499,2752483013438,1), (578748240,2491274688526,1), (579688499,806737817813,0), (584735879,1649388950213,1),
  (585698699,2323516966313,0), (589396500,751955793751,0)
]

set_option maxRecDepth 4096 in
private def checkedArc10_4 : {xs : List Point // Path 3233576548125 (509687640,3203314776901,1) xs} :=
  ⟨arc10_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc10_4_ok : Path 3233576548125 (509687640,3203314776901,1) arc10_4 := checkedArc10_4.property

private def cycle10 : Orbit := (3233576548125, 751955793751, (arc10_0 ++ (arc10_1 ++ (arc10_2 ++ (arc10_3 ++ arc10_4)))))

set_option maxRecDepth 4096 in
private lemma cycle10_ok : OrbitValid cycle10 :=
  ⟨by decide, by decide, (joinPath arc10_0_ok (joinPath arc10_1_ok (joinPath arc10_2_ok (joinPath arc10_3_ok arc10_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc11_0 : List Point := [
  (189000,1735611920528,0), (527400,10159921063778,0), (756119,11138903346814,1), (1377900,7854889585028,1),
  (3078900,3244826627528,1), (5819400,9829668015653,0), (5859119,4223808910564,1), (8181900,3426802796903,0),
  (8694000,6709627216778,1), (9882900,12828904881278,0), (10111619,12473395255564,0), (11148239,1415842799614,1),
  (13924019,2636476038439,0), (14324400,791518270028,0), (16348500,13988673991778,0), (16491600,13600843298528,0),
  (16686900,8400818093153,1), (17537400,6095786614403,1), (18302879,5109965456839,1), (18387900,3790755135653,0),
  (19238400,1485723656903,0), (22869119,9197824206814,0), (22882619,4508808625564,0), (23405879,12207036062464,0),
  (23735639,12382939940614,0), (26042400,11069801910653,1), (26365500,852690506153,1), (26476139,13339999794364,0),
  (26681519,13373070031564,1), (28838639,5467845504364,1), (31579139,6424905358114,1), (31771019,11146991176564,0),
  (32224619,10532316115564,1), (33261239,13486928701489,0), (34662600,6390157941653,0), (35513100,4085126462903,1),
  (35721000,3521674323653,1), (36037019,695396898439,1), (36571500,1216642844903,1), (37098900,9128722770653,1),
  (37327619,3617221679314,0), (39414179,9197015423839,0), (39892619,9482823921814,1), (40415879,3168886316839,1),
  (40559519,13249826911564,0), (41126519,12481483085314,1), (43167600,11364173237903,1), (43902900,4700635982528,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_0 : {xs : List Point // Path 14012165041875 (0,2247841138028,0) xs} :=
  ⟨arc11_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_0_ok : Path 14012165041875 (0,2247841138028,0) arc11_0 := checkedArc11_0.property

private def arc11_1 : List Point := [
  (44018100,9059141759153,0), (45662519,6334732475314,0), (45848639,10441860800614,0), (46229519,5566388649064,0),
  (48794519,11431990891564,1), (50085119,341650630564,0), (50271239,4448778955864,0), (53373600,11728125576653,1),
  (53884019,9205912036564,1), (54224100,9423094097903,1), (55018019,7669224384064,1), (59583600,8909902043528,1),
  (61878600,2689975831028,1), (62005619,7541744781814,0), (62729100,384944352278,1), (63047639,5818318126864,0),
  (63239519,10540403945314,1), (67265100,2103608174153,1), (68088600,13883917339778,0), (68966100,11505710258528,1),
  (69533100,9969022606028,0), (70383600,7663991127278,1), (72198119,12412736532439,0), (75743100,7150799072903,0),
  (75770100,7077623470403,1), (76450619,6650157835564,1), (76464119,1961142254314,0), (76593600,4845767594153,1),
  (76987379,9659369691214,0), (77131019,5728145244064,1), (77487239,9604770421489,0), (80263019,10825403660314,0),
  (80908139,9639817683739,0), (81553619,13747228441189,0), (82420139,2920179133114,1), (82590239,2689675985239,0),
  (83640179,5314857143839,0), (85098600,9819782890403,1), (85366019,3910309224064,1), (86842739,10939262330239,1),
  (87393600,3599856677903,0), (89221619,12697736247439,0), (90455519,1684230369064,1), (92780100,3013489021028,0),
  (93020519,7549832611564,0), (93630600,708457542278,0), (94141019,10702160540314,0), (95304600,10183735229153,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_1 : {xs : List Point // Path 14012165041875 (43902900,4700635982528,1) xs} :=
  ⟨arc11_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_1_ok : Path 14012165041875 (43902900,4700635982528,1) arc11_1 := checkedArc11_1.property

private def arc11_2 : List Point := [
  (98563619,4709078695564,0), (100280639,6741678689989,1), (101285100,7987504317278,0), (102108600,5755648441028,1),
  (102135600,5682472838528,0), (102376019,8884324520314,0), (103021139,7698738543739,1), (103666619,11806149301189,0),
  (103836600,1072409881028,0), (104687100,12779543444153,0), (105254100,11242855791653,1), (107273639,1936159846864,0),
  (110613600,10729663737278,1), (110640600,10656488134778,0), (111334619,10756657107439,1), (111491100,8351456656028,1),
  (112314600,6119600779778,0), (112568519,13755316270939,1), (114058739,2083088753989,0), (116424119,8530578252439,1),
  (117290639,11715693986239,1), (117671519,6840221834689,0), (119145600,1618338389153,1), (119996100,13325471952278,0),
  (120211679,11805340518214,1), (120819600,11093616076028,1), (120846600,11020440473528,1), (121357019,1845986964064,0),
  (121924019,1077643137814,0), (123188400,2954869403,0), (124489019,6943245380314,0), (125134139,5757659403739,0),
  (125779619,9865070161189,1), (126316379,12874282016839,1), (126460019,8943057569689,1), (128474100,4360497809153,1),
  (129351600,1982290727903,0), (129386639,14007245748739,1), (130202100,13689424291028,1), (130882619,2949975724939,1),
  (131068739,7057104050239,1), (131693400,4976970165653,0), (132969179,8529769469464,1), (133447619,8815577967439,1),
  (134568000,1856929366778,1), (134681519,11814237130939,0), (136155600,11566368981653,1), (136171739,142009613989,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_2 : {xs : List Point // Path 14012165041875 (95304600,10183735229153,1) xs} :=
  ⟨arc11_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_2_ok : Path 14012165041875 (95304600,10183735229153,1) arc11_2 := checkedArc11_2.property

private def arc11_3 : List Point := [
  (137006100,9261337502903,0), (137221679,2767190772589,0), (137856600,6956306024153,0), (139073879,9598710968089,1),
  (140198400,9950985461903,1), (141048900,7645953983153,0), (142803119,10150069876189,1), (143073000,6830944663028,0),
  (143216100,6443113969778,1), (143326379,3836132271214,0), (144037019,13148729039689,0), (145511100,223187757278,0),
  (146334600,12003496922903,1), (146361600,11930321320403,1), (146602019,5002166240314,1), (147212100,9625289841653,0),
  (147247139,3816580263739,0), (147892619,7923991021189,0), (147906119,3234975439939,1), (148062600,7320258362903,1),
  (148929239,10878603607114,0), (151499639,12066166608739,0), (151721100,11417129266028,0), (152571600,9112097787278,1),
  (152766900,3912072581903,0), (152995619,1008896584939,1), (153181739,5116024910239,1), (153862139,4194012318739,0),
  (153940500,5402094740528,0), (155082179,6588690329464,0), (155560619,6874498827439,1), (156602639,5151072172489,1),
  (156808019,5184142409689,1), (157208400,5886851012528,0), (159334679,826111632589,0), (161076600,73948041653,1),
  (161271900,8886087878153,0), (161927100,11781081604778,0), (162122400,6581056399403,0), (162445500,10376110036778,0),
  (163371600,7866186871028,1), (163823400,1970993441903,0), (164916119,8208990736189,0), (165439379,1895053131214,0),
  (166563900,8555834830028,1), (169438500,5435794031153,0), (170019119,1293896299939,1), (170432100,2742931859153,0)
]

set_option maxRecDepth 4096 in
private def checkedArc11_3 : {xs : List Point // Path 14012165041875 (136171739,142009613989,1) xs} :=
  ⟨arc11_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_3_ok : Path 14012165041875 (136171739,142009613989,1) arc11_3 := checkedArc11_3.property

private def arc11_4 : List Point := [
  (170686019,5060899289689,0), (170950500,1337960291153,1), (171042239,8937524467114,1), (171253019,4292555463439,0),
  (172328400,6945008738153,1), (177195179,4647611189464,1), (177236100,12327010112903,0), (178086600,10021978634153,0),
  (178281900,4821953428778,1), (178794000,8104777848653,0), (178937100,7716947155403,0), (179982900,211890471278,1),
  (180306000,4006944108653,0), (180397739,10272016375864,1), (181683900,9613992555653,1), (183173519,11492649614689,1),
  (184424400,2186668901903,1), (185274900,13893802465028,1), (186550679,5982103098214,0), (186591600,983828888528,0),
  (187442100,12690962451653,1), (187552379,13966139033089,0), (187637400,7490937246278,0), (188149500,10773761666153,0),
  (188732639,12989527171864,1), (188811000,8980959404903,0), (191653679,13079173703839,0), (192132119,13364982201814,1),
  (193779900,4855652719403,1), (194953500,6345674878028,0), (195096600,5957844184778,0), (195804000,4040643399278,0),
  (196465500,2247841138028,1)
]

set_option maxRecDepth 4096 in
private def checkedArc11_4 : {xs : List Point // Path 14012165041875 (170432100,2742931859153,0) xs} :=
  ⟨arc11_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc11_4_ok : Path 14012165041875 (170432100,2742931859153,0) arc11_4 := checkedArc11_4.property

private def cycle11 : Orbit := (14012165041875, 2247841138028, (arc11_0 ++ (arc11_1 ++ (arc11_2 ++ (arc11_3 ++ arc11_4)))))

set_option maxRecDepth 4096 in
private lemma cycle11_ok : OrbitValid cycle11 :=
  ⟨by decide, by decide, (joinPath arc11_0_ok (joinPath arc11_1_ok (joinPath arc11_2_ok (joinPath arc11_3_ok arc11_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc12_0 : List Point := [
  (3069360,12559499930374,0), (3931200,5786751297724,1), (7321860,6796921233499,0), (7335360,106167789124,0),
  (7610040,13434731487574,1), (8002379,96309977462,0), (8852879,6526134628712,0), (9725879,3488063342462,0),
  (10270379,12571787366837,1), (12424860,13893991839124,0), (13672379,10266755888087,1), (14522879,2684415497462,0),
  (15089879,2300243584337,0), (15434640,2831586685324,1), (16688700,2511180248974,1), (16965540,757058354449,1),
  (18175140,3788646539074,0), (20003879,8312197031837,0), (20092860,10842761782249,0), (20941200,10760766593974,0),
  (22427640,12038232884074,0), (23381460,6386367589999,1), (23522879,12822766845587,1), (24161879,10165658016212,1),
  (24373379,5240426454962,1), (25034879,7127586729962,1), (27334379,6348009806837,0), (27563879,7860626537462,1),
  (28436879,4822555251212,1), (28981379,13906279275587,0), (29287379,11252379902462,1), (29434860,4855842093499,1),
  (31586879,10472802979337,0), (32444640,7805601981574,0), (34537860,11952912699124,1), (36138960,3110796541249,0),
  (38714879,9646688940587,0), (38801700,570101108974,1), (39493379,4337285466212,0), (40288140,1847567399074,0),
  (41228460,2886455549374,1), (42205860,8901682642249,0), (42233879,145093712462,1), (42872879,11500149924962,0),
  (43054200,8819687453974,0), (44181540,5913049820074,0), (44540640,10097153744074,1), (45494460,4445288449999,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_0 : {xs : List Point // Path 14012165041875 (0,6443213479099,0) xs} :=
  ⟨arc12_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_0_ok : Path 14012165041875 (0,6443213479099,0) arc12_0 := checkedArc12_0.property

private def arc12_1 : List Point := [
  (46045379,7682501715587,0), (46274879,9195118446212,0), (46612379,7298329802462,0), (47125379,1612778055587,0),
  (47295360,8677341650374,0), (47692379,1228606142462,0), (47998379,12586871811212,1), (49329000,9658125804724,0),
  (49960379,13704083531837,1), (50016960,4989291284374,1), (50583960,4220947458124,1), (51715379,3840782584337,1),
  (54212879,3816711662462,0), (55119960,12086361889999,1), (55686960,11318018063749,0), (56650860,10011833559124,0),
  (58251960,1169717401249,1), (60733379,6404817182462,1), (60914700,12641187010849,0), (61583879,12834641833712,0),
  (61753860,3096739122874,0), (61795379,7909410272462,0), (62086500,6382554755974,0), (62401140,13918653300949,1),
  (62645879,327069881837,0), (63001379,4868129529962,0), (63341460,945376409374,1), (64318860,6960603502249,1),
  (64475460,13420853798749,1), (64756379,9016993624337,1), (65836379,2947269964337,0), (66294540,3971970680074,0),
  (66339000,619976059099,0), (66403379,2563098051212,0), (66653640,8156074604074,1), (67820879,8608750789337,1),
  (68671379,1026410398712,0), (69016140,283920314074,0), (70270200,13975678919599,1), (71756640,1240980167824,1),
  (72696960,2279868318124,0), (73674360,8295095410999,1), (75373200,7060584483349,0), (76987379,4733332367462,0),
  (78616379,5853753544337,0), (78763860,8070754419124,0), (78777360,1380000974749,0), (80065379,12656517011837,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_1 : {xs : List Point // Path 14012165041875 (45494460,4445288449999,0) xs} :=
  ⟨arc12_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_1_ok : Path 14012165041875 (45494460,4445288449999,0) arc12_1 := checkedArc12_1.property

private def arc12_2 : List Point := [
  (80294879,156968700587,0), (80506379,9243902181212,1), (81145379,6586793351837,0), (82018379,3548722065587,0),
  (83304540,8945985976324,0), (83866860,1155659982874,1), (84317879,2769145142462,0), (84884879,2384973229337,0),
  (85964879,10327414611212,0), (86431860,5019524362249,1), (86588460,11479774658749,1), (87382379,2360902307462,0),
  (88452000,12691061960974,1), (89720460,563130169999,1), (91445879,1943031103712,1), (93074879,3063452280587,0),
  (94823460,7660200775624,0), (94964879,6453600917462,1), (95787360,6354016270999,0), (96476879,758420801837,1),
  (98776379,13991008920587,1), (99005879,1491460609337,1), (99856379,7921285260587,0), (99912960,7435859783749,0),
  (100193879,6024496616837,0), (100423379,7537113347462,0), (100729379,4883213974337,1), (100890360,13451086876624,0),
  (102477960,11299724163124,0), (103028879,4103637051212,0), (103595879,3719465138087,0), (103598460,2441624913124,0),
  (103886640,9079435167199,1), (110520540,89812400074,0), (110565000,10749982820974,1), (111833460,12634216071874,0),
  (115165379,11560808648087,1), (115376879,6635577086837,1), (115623540,7186883005699,1), (116038379,8522737361837,0),
  (117487379,1313335787462,0), (118337879,7743160438712,0), (119599200,3178426203349,0), (119876040,1424304308824,0),
  (119984879,1289264865587,0), (122025960,5494780643749,0), (123003360,11510007736624,1), (123157379,11483781698087,1)
]

set_option maxRecDepth 4096 in
private def checkedArc12_2 : {xs : List Point // Path 14012165041875 (80065379,12656517011837,0) xs} :=
  ⟨arc12_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_2_ok : Path 14012165041875 (80065379,12656517011837,0) arc12_2 := checkedArc12_2.property

private def arc12_3 : List Point := [
  (125654879,11459710776212,0), (127128960,12591851249374,1), (128092860,11285666744749,0), (128773379,2340682733087,0),
  (130568879,3459499181837,1), (130814460,7597616378749,0), (131381460,6829272552499,0), (133025879,6465475905587,1),
  (133195860,4370572308499,1), (133876379,12895300556837,1), (133898879,3427404619337,0), (133946460,10693136931874,1),
  (135355140,8472847935949,0), (135917460,682521942499,0), (137048879,9077652347462,0), (137448360,12620158653499,1),
  (137615879,8693480434337,0), (137781000,1893809244724,0), (138095640,9429907789699,1), (138466379,1111140043712,1),
  (139546379,9053581425587,1), (140458140,1557753499699,0), (140963879,1087069121837,0), (142884000,8990879850349,0),
  (143198640,2514813353449,1), (144138960,3553701503749,1), (144176879,8251538308712,1), (147092040,6580295774449,0),
  (148334879,10104999293087,1), (149185379,2522658902462,1), (149279879,4793991090587,0), (150058379,13496752658087,1),
  (150205860,9344587604749,1), (150219360,2653834160374,1), (153494460,4888193412499,0), (154310879,3609380788712,1),
  (156059460,8752057791874,1), (156610379,2829803865587,1), (157468140,6531768795949,1), (159561360,10679079513499,1),
  (159674879,2421561030587,0), (159894000,13964895146599,1), (163738379,2003689826837,1), (163825200,13308432965224,0),
  (164102040,11554311070699,1), (164516879,10706451394337,0), (164588879,8433514478087,1), (164664360,3763985077249,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_3 : {xs : List Point // Path 14012165041875 (123157379,11483781698087,1) xs} :=
  ⟨arc12_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_3_ok : Path 14012165041875 (123157379,11483781698087,1) arc12_3 := checkedArc12_3.property

private def arc12_4 : List Point := [
  (166265460,8934033961249,1), (167229360,7627849456624,0), (167918879,8401419915587,0), (168107879,12944084291837,1),
  (168769379,819079524962,0), (169205040,4639216634449,0), (171068879,39502601837,0), (171298379,1552119332462,0),
  (172148879,7981943983712,0), (172715879,7597772070587,1), (174667140,1908226122199,0), (175888379,3780123861212,0),
  (176738879,10209948512462,0), (177421860,488414028499,1), (180143460,10812528704374,1), (180710460,10044184878124,1),
  (181962540,1363645585699,0), (182354879,1066849547462,1), (183227879,12040943303087,0), (185968379,7848751549337,0),
  (186215040,9613231930699,1), (186607379,5191642719962,0), (186629879,9735911824337,0), (186818879,266411158712,0),
  (187480379,2153571433712,0), (189342360,5686770316624,1), (190346879,989822597462,1), (191197379,7419647248712,0),
  (192527640,5729725679074,1), (192630960,1230376124374,0), (193694879,7395576326837,0), (194039640,13022252170324,1),
  (196465500,6443213479099,0)
]

set_option maxRecDepth 4096 in
private def checkedArc12_4 : {xs : List Point // Path 14012165041875 (164664360,3763985077249,0) xs} :=
  ⟨arc12_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc12_4_ok : Path 14012165041875 (164664360,3763985077249,0) arc12_4 := checkedArc12_4.property

private def cycle12 : Orbit := (14012165041875, 6443213479099, (arc12_0 ++ (arc12_1 ++ (arc12_2 ++ (arc12_3 ++ arc12_4)))))

set_option maxRecDepth 4096 in
private lemma cycle12_ok : OrbitValid cycle12 :=
  ⟨by decide, by decide, (joinPath arc12_0_ok (joinPath arc12_1_ok (joinPath arc12_2_ok (joinPath arc12_3_ok arc12_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩

private def cycle13 : Orbit := (25221897075375, 8029463757547, [
  (1530900,23970576194797,0), (6361740,20466928347097,1), (10716419,17862267468161,1), (36741719,2030340732536,1),
  (37694279,17078556765386,1), (40041540,18064842911347,0), (41572440,8784058273222,1), (59705219,20701095710411,1),
  (62767019,11420311072286,0), (72190440,24943542113722,0), (73721340,15662757475597,1), (75252240,6381972837472,1),
  (88792200,24625690404547,0), (89744879,10636600369511,1), (90323100,15344905766422,1), (93384900,22005233565547,1),
  (110462940,19920999838972,1), (124002900,12942820330672,1), (130126619,9018225636536,1), (159213719,9127411338161,1),
  (186191579,8343700635386,1), (200786040,2014544772472,1), (223511519,16006110540536,1), (230587679,12492757297136,1),
  (231404040,18174028612972,1), (253551179,5941615199636,0), (267907619,20155167202286,1), (279576479,15331585539386,0),
  (283216500,6173306829922,0), (284747400,22114419267172,0), (297947279,10090671861386,1), (303356340,10749400902472,1),
  (321489000,1150764555172,0), (323020019,4432426168286,0), (349045319,13822396508036,1), (349997879,3648715465511,0),
  (353059679,19589827902761,0), (353637900,8029463757547,1)
])

set_option maxRecDepth 4096 in
private def checkedCycle13 : {o : Orbit // OrbitValid o} :=
  ⟨cycle13, checkOrbit_sound (by decide +kernel)⟩

private lemma cycle13_ok : OrbitValid cycle13 := checkedCycle13.property


private def arc14_0 : List Point := [
  (1530900,15172149722962,0), (2954880,1655306483062,1), (3572100,11205069230587,0), (5200200,14946845894212,1),
  (17656380,16620680031187,0), (18225119,9919718248556,0), (19187280,7339895393062,0), (25675499,3310343776856,0),
  (27216119,2683999132931,1), (35721000,18083768432962,0), (39463319,16004654731181,0), (40313700,15463311593962,1),
  (42525119,6723870093056,0), (43472700,9924303619462,1), (43851899,18676064897606,1), (46913699,9395280259481,0),
  (49805280,23499379233562,0), (51336180,14218594595437,1), (51700799,12700314116606,1), (57323819,8106888980306,1),
  (58067280,20653618565812,1), (58174200,24889677167587,1), (62222699,13435151219606,0), (67009799,16740185076731,1),
  (68550419,16113840432806,0), (70275719,3477761852681,1), (72632819,12146759940431,1), (73337519,19418874289931,1),
  (75621600,16803002821837,1), (85015980,11816509159687,1), (86546880,2535724521562,1), (88077780,18476836958812,0),
  (88247999,22825121559356,0), (91309799,13544336921231,0), (91747080,18251533130062,1), (91854000,22487591731837,1),
  (93277980,8970748491937,1), (94575719,281913697181,0), (96301019,12867732192431,1), (107673300,10659140722462,1),
  (114273299,6993194823731,0), (114671819,7626818514431,1), (117335099,22934307260981,0), (119060399,10298228680856,0),
  (121757580,16074751523062,0), (125426880,15849447694312,0), (125533800,20085506296087,0), (127064700,10804721657962,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_0 : {xs : List Point // Path 25221897075375 (0,24452934361087,0) xs} :=
  ⟨arc14_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_0_ok : Path 25221897075375 (0,24452934361087,0) arc14_0 := checkedArc14_0.property

private def arc14_1 : List Point := [
  (134369399,14338099640981,1), (138971819,4430970358931,0), (159213600,17683420860337,0), (161935319,23101725336806,0),
  (162168480,20107690057687,0), (162275400,24343748659462,0), (163699380,10826905419562,1), (164413800,8177332393462,1),
  (167475600,14837660192587,1), (169079519,9853860206306,0), (181632899,4591109387981,0), (184694699,20532221825231,0),
  (186419999,7896143245106,1), (189481799,23837255682356,0), (195104819,19243830546056,1), (195848280,17705604621937,0),
  (199624500,21716359394962,0), (207658199,13981079727731,0), (208056719,14614703418431,0), (209018880,16729865732812,1),
  (210549780,7449081094687,0), (210719999,4700295089606,1), (211118519,5333918780306,0), (212080680,23390193531937,0),
  (213611580,14109408893812,1), (215507099,8005328946731,1), (217047719,7378984302806,0), (217387800,18120163666837,0),
  (218068319,12692688448556,0), (229294919,20699639901056,0), (230816099,12045199906856,1), (231676200,15572497295587,0),
  (233207100,6291712657462,0), (233304300,19314273959212,0), (234082019,24004673758181,0), (234835200,10033489321087,1),
  (236366100,752704682962,1), (245760480,20988108096187,0), (247291380,11707323458062,1), (248822280,2426538819937,1),
  (252491580,2201234991187,1), (256841399,21435170246606,0), (258382019,20808825602681,0), (260107319,8172747022556,0),
  (262464419,16841745110306,0), (263169119,24113859459806,1), (266886900,3889627221712,0), (268417800,19830739658962,1)
]

set_option maxRecDepth 4096 in
private def checkedArc14_1 : {xs : List Point // Path 25221897075375 (127064700,10804721657962,1) xs} :=
  ⟨arc14_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_1_ok : Path 25221897075375 (127064700,10804721657962,1) arc14_1 := checkedArc14_1.property

private def arc14_2 : List Point := [
  (278079599,2298209653856,1), (279440280,18586022660437,1), (282866699,5603243510981,1), (284747400,13315992795337,1),
  (286171380,25021046630812,1), (286278300,4035208157212,1), (287702280,15740261992687,1), (288489719,1009818374681,1),
  (289194419,8281932724181,0), (291478500,19751016765712,0), (291551519,16950930811931,1), (299716319,9016769827181,0),
  (301441619,21602588322431,1), (304104899,11688179993606,1), (307166699,2407395355481,0), (319851180,22618961195062,1),
  (321382080,13338176556937,0), (323019900,8293450520587,1), (323627400,1407818892712,0), (326689200,8068146691837,0),
  (327262799,9752300172731,1), (333191999,11797365695231,0), (337614480,19022765466937,0), (345439199,25118021293481,0),
  (348500999,15837236655356,1), (350226299,3201158075231,1), (351766919,2574813431306,1), (353637900,24452934361087,0)
]

set_option maxRecDepth 4096 in
private def checkedArc14_2 : {xs : List Point // Path 25221897075375 (268417800,19830739658962,1) xs} :=
  ⟨arc14_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc14_2_ok : Path 25221897075375 (268417800,19830739658962,1) arc14_2 := checkedArc14_2.property

private def cycle14 : Orbit := (25221897075375, 24452934361087, (arc14_0 ++ (arc14_1 ++ arc14_2)))

set_option maxRecDepth 4096 in
private lemma cycle14_ok : OrbitValid cycle14 :=
  ⟨by decide, by decide, (joinPath arc14_0_ok (joinPath arc14_1_ok arc14_2_ok rfl) rfl), by decide +kernel⟩


private def arc15_0 : List Point := [
  (15615180,14532101984632,0), (18275339,18523228023416,1), (33890519,3979692566966,1), (34530300,16444064937532,1),
  (36952319,19920805004216,0), (47362439,18632413725041,0), (58174200,18834018628657,1), (59609639,6731172247916,1),
  (60800339,12930493751291,1), (65148300,7381651702657,1), (69741000,4761194863657,0), (72258480,24249629429257,1),
  (78286619,8128749228716,0), (90323100,490820755657,0), (100359000,20920678704157,0), (101250119,1577607131216,0),
  (101889900,11639894066032,0), (104311919,17518719568466,1), (105938280,21847543993507,0), (128595600,20690175556282,0),
  (131221739,1247623677416,0), (134283539,17188736114666,1), (135569700,9237808630282,1), (138087180,3504346120507,0),
  (139618080,19445458557757,0), (141148980,10164673919632,1), (142679880,883889281507,0), (145646219,5726663792966,1),
  (156056339,4438272513791,0), (160308839,1356809379041,0), (160744500,2346977683282,1), (171671519,15116634132716,0),
  (173297880,17043373122007,1), (174828780,7762588483882,0), (198581339,24067435317041,1), (200758619,15225819834341,1),
  (208106939,23218213193291,1), (224606639,8235508581416,1), (225892800,16553250639157,0), (227668439,24176621018666,0),
  (228954600,23213578438282,0), (239031119,12714548696966,1), (242092919,3433764058841,0), (250631939,17625478921166,1),
  (251067600,9662419692157,0), (252503039,2145372779666,1), (259572600,14151165203407,1), (262634400,20811493002532,1)
]

set_option maxRecDepth 4096 in
private def checkedArc15_0 : {xs : List Point // Path 25221897075375 (0,18397275822157,0) xs} :=
  ⟨arc15_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_0_ok : Path 25221897075375 (0,18397275822157,0) arc15_0 := checkedArc15_0.property

private def arc15_1 : List Point := [
  (263620980,24358815130882,0), (264165300,11530708364407,0), (265056419,22104519036716,0), (266682780,5797245854632,0),
  (284747400,7260334256407,0), (297300780,21956729695132,0), (304553639,20925313459166,1), (309452519,1031678623091,0),
  (321489000,11518576619782,0), (324115139,21883721284541,1), (335573280,16934187420382,0), (338539619,1140864324716,0),
  (347078639,15332579187041,1), (348949739,25074370120916,1), (350140439,6051794548916,0), (353637900,18397275822157,0)
]

set_option maxRecDepth 4096 in
private def checkedArc15_1 : {xs : List Point // Path 25221897075375 (262634400,20811493002532,1) xs} :=
  ⟨arc15_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc15_1_ok : Path 25221897075375 (262634400,20811493002532,1) arc15_1 := checkedArc15_1.property

private def cycle15 : Orbit := (25221897075375, 18397275822157, (arc15_0 ++ arc15_1))

set_option maxRecDepth 4096 in
private lemma cycle15_ok : OrbitValid cycle15 :=
  ⟨by decide, by decide, (joinPath arc15_0_ok arc15_1_ok rfl), by decide +kernel⟩


private def arc16_0 : List Point := [
  (272160,9173533048058,0), (3988440,3595587950333,0), (8048160,33125063150558,1), (8485679,3462777332704,1),
  (11642940,29800156340333,0), (13418579,24984492297454,1), (15241079,8086705141204,0), (16140179,16565061527704,1),
  (19297440,13968229604708,1), (19785060,34071339231308,1), (23357160,1461209679308,1), (23794679,29667345722704,1),
  (28897679,24390036810829,1), (30550079,34291273531204,1), (31011660,27665778069308,0), (31449179,733134792079,1),
  (35094060,2407485760058,1), (38666160,11833851333683,1), (45859079,18459346795579,1), (50403060,12780127414433,0),
  (51472379,16857956505079,0), (59515679,34762678465204,1), (59875200,1916323413383,0), (61168079,2627420059954,1),
  (62067179,11105776446454,0), (65224440,3049659442208,1), (65590560,25405807356308,1), (65712060,23152769068808,0),
  (66781379,1026029769454,0), (69162660,34832172929933,0), (69284160,32579134642433,0), (74824679,18930751729579,1),
  (76817160,19000246194308,0), (84471660,3168319458683,0), (84593160,915281171183,0), (89744879,40332882354454,1),
  (89963579,29897848870579,0), (90133679,3098824993954,0), (90493200,22661606722133,0), (91786079,13000061714329,0),
  (92685179,21478418100829,1), (96208560,4114595539433,1), (97788179,16201109188954,0), (98147700,6829679986508,0),
  (103984560,28066125641933,1), (111517560,14487237193808,0), (111639060,12234198906308,0), (112927079,27168206329954,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_0 : {xs : List Point // Path 42036495125625 (0,36079316277383,0) xs} :=
  ⟨arc16_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_0_ok : Path 42036495125625 (0,36079316277383,0) arc16_0 := checkedArc16_0.property

private def arc16_1 : List Point := [
  (113456700,17202321640883,1), (119293560,38438767296308,1), (121111200,1370394905258,1), (122404079,23372703368704,1),
  (130058579,36474987563704,1), (130398660,34286244421808,1), (134481060,9027952112558,1), (137713079,7540776633079,0),
  (142135560,35232520502558,1), (146266679,29121417214579,1), (149790060,19400593766933,1), (160676579,4811134092454,1),
  (165099060,29773235421308,1), (165220560,27520197133808,1), (171392879,39968930015704,1), (180408060,40145877075683,0),
  (181572840,39845240889833,1), (183708000,34441530753008,1), (189472079,32081562903079,0), (191294579,15183775746829,1),
  (204781079,16249636167454,0), (206603579,41388344136829,0), (206671500,28982245671758,0), (207502679,7830205397704,1),
  (211026060,18854665258808,1), (212190840,18554029072958,0), (214258079,12454133206204,0), (217319879,34509644934454,0),
  (219845340,2722102337333,0), (220090079,417709431829,0), (221912579,25556417401204,1), (221980500,39354887326133,0),
  (227499840,28926670727333,1), (229567079,38658701596204,1), (232458660,33376363574933,1), (235154340,13094743991708,1),
  (250633440,11905833018458,1), (250708079,10790351086204,0), (252530579,35929059055579,0), (258287940,38110401408458,1),
  (260185079,6994848124954,0), (265772340,33840027300458,0), (266017079,36994919476204,1), (267839579,20097132319954,1),
  (268738679,28575488706454,0), (270731160,38289720148058,1), (270901379,116148922579,0), (271895940,37989083962208,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_1 : {xs : List Point // Path 42036495125625 (112927079,27168206329954,1) xs} :=
  ⟨arc16_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_1_ok : Path 42036495125625 (112927079,27168206329954,1) arc16_1 := checkedArc16_1.property

private def arc16_2 : List Point := [
  (273452879,18495742029454,0), (273596940,6446547937208,1), (275494079,33199416514954,0), (283216500,38808958818008,1),
  (284047679,12743561970829,1), (286210379,26320717312579,1), (288905940,16819189591583,1), (298457579,30469773974329,0),
  (301349160,16998508331183,1), (301519379,10488790576954,1), (312473700,25937177770883,0), (313766579,14637847238704,1),
  (314665679,23116203625204,0), (316658160,27371149985558,1), (319379879,13036456948204,1), (319523940,37564472900333,0),
  (327034379,26138741143204,0), (327782700,36309819425258,0), (333131940,37443155454083,1), (334688879,39241025338204,0),
  (337070160,27189173816183,1), (337629179,20386561084579,0), (343091700,4645965954008,1), (349997879,23409098602579,1),
  (352379160,37561815470558,1), (352500660,35308777183058,0), (356583060,10050484873808,1), (360592679,17656918543954,0),
  (365695679,12379609632079,0), (367348079,22280846352454,1), (367688160,5897961999308,1), (371892060,20423126528183,0),
  (375464160,29849492101808,1), (380834579,23346706773079,0), (383556179,14927276003329,0), (386713440,10692658555958,0),
  (390311579,19551203811829,1), (396143579,7514780037454,1), (396673200,19931964181508,0), (397966079,32653488006829,1),
  (398306160,26643245308058,1), (398865179,41131844393329,0), (402388560,1384952998808,0), (402510060,41168409836933,1),
  (403968179,35854535481454,1), (411622679,6920324550829,0), (414174179,25299917657704,1), (417697560,11757594653183,1)
]

set_option maxRecDepth 4096 in
private def checkedArc16_2 : {xs : List Point // Path 42036495125625 (271895940,37989083962208,1) xs} :=
  ⟨arc16_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_2_ok : Path 42036495125625 (271895940,37989083962208,1) arc16_2 := checkedArc16_2.property

private def arc16_3 : List Point := [
  (417819060,9504556365683,1), (419277179,20022608745829,0), (421269660,21183960226808,0), (426761579,17887421691829,0),
  (428584079,989634535579,1), (433128060,19877198020058,1), (434171340,21829600121708,0), (434416079,30989705886829,1),
  (434586179,4190682010204,0), (436578660,31556601881183,0), (440661060,6298309571933,0), (442070579,2055494956204,0),
  (442600200,9013394019008,0), (443893079,27194202925579,1), (448315560,32502877961933,0), (449480340,32202241776083,0),
  (449895179,30395250400204,1), (455970060,16670951226308,0), (457379579,28260063346204,0), (460101179,19840632576454,0),
  (463624560,839024490683,1), (467755679,32942916771454,0), (472443840,26742956694833,1), (472688579,12428136610579,0),
  (474511079,37566844579954,0), (475410179,4008705840829,0), (480343079,25530420805579,1), (482165579,8632633649329,0),
  (486588060,37416234535058,0), (487922940,25554045721583,0), (489820079,21734917844329,0), (492881879,1753934446954,1),
  (495407340,21283671613583,0), (495652079,9698494069954,1), (500536379,14856218641954,0), (501897060,5752381063808,0),
  (503231940,35926687375958,1), (503306579,22800778264954,0), (505129079,5902991108704,0), (508020660,9901437725558,1),
  (510961079,35903062459954,0), (512851500,26252603131133,1), (515845379,41060787031954,0), (518370840,15824386532333,0),
  (518540940,4262833904708,0), (518615579,6968851529329,1), (523499879,12126576101329,1), (526195440,30467402294708,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_3 : {xs : List Point // Path 42036495125625 (417697560,11757594653183,1) xs} :=
  ⟨arc16_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_3_ok : Path 42036495125625 (417697560,11757594653183,1) arc16_3 := checkedArc16_3.property

private def arc16_4 : List Point := [
  (526270079,20071135724329,1), (528160500,36625244785508,0), (528554160,7466423268683,1), (528991679,11651704954579,1),
  (533849940,14635475559083,0), (535747079,16275632763079,0), (535815000,20793318049883,1), (539803440,30346084848458,1),
  (543469500,4961391314258,0), (548988840,36569669841083,0), (551056079,443706027454,0), (553947660,41019362688683,1),
  (554117879,22499217755704,1), (556888079,30443777378704,1), (558710579,13545990222454,1), (559172160,28211706577433,0),
  (561602160,25187435953058,1), (564297840,4905816369833,1), (566365079,26648274417454,1), (567264179,35126630803954,0),
  (572122440,19548832132208,0), (572197079,14611850643079,1), (574019579,39750558612454,1), (574359660,40837386519308,0),
  (574481160,38584348231808,1), (579632879,38149168321954,1), (581674079,10816347681829,0), (582135660,22752421496183,1),
  (584565660,19728150871808,0), (587506079,40816419033079,1), (589396500,36079316277383,0)
]

set_option maxRecDepth 4096 in
private def checkedArc16_4 : {xs : List Point // Path 42036495125625 (526195440,30467402294708,0) xs} :=
  ⟨arc16_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc16_4_ok : Path 42036495125625 (526195440,30467402294708,0) arc16_4 := checkedArc16_4.property

private def cycle16 : Orbit := (42036495125625, 36079316277383, (arc16_0 ++ (arc16_1 ++ (arc16_2 ++ (arc16_3 ++ arc16_4)))))

set_option maxRecDepth 4096 in
private lemma cycle16_ok : OrbitValid cycle16 :=
  ⟨by decide, by decide, (joinPath arc16_0_ok (joinPath arc16_1_ok (joinPath arc16_2_ok (joinPath arc16_3_ok arc16_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc17_0 : List Point := [
  (15694679,14122311792233,1), (20797679,51483419181608,0), (37402679,9887977409108,0), (39508679,41885342760983,1),
  (39595079,38969532007358,0), (45470160,40411775901016,1), (50406840,18556012829566,1), (54904079,41111251539233,1),
  (55676160,24943801504141,0), (66339000,37734739804666,1), (80510760,18455184552016,1), (82033679,5079495990983,1),
  (95236679,30194651489108,0), (97342679,7221215522858,1), (98638679,18454855536608,1), (100744679,50452220888483,1),
  (111809160,22326144298516,1), (117274079,45764864349233,1), (119050679,2986881139733,1), (120828240,27265672259191,0),
  (121243079,32068435737983,1), (146849760,369552949516,1), (147363840,9037259354566,0), (157898160,47146671712891,0),
  (161575679,21151835687858,0), (163681679,53149201039733,1), (167942160,19708487092891,0), (176884679,23293555219733,1),
  (178378200,15741131081041,0), (182732760,40658054760766,1), (184093679,37681226642858,0), (185389679,48914866656608,0),
  (191804879,11071022483858,1), (192776760,13219870140766,1), (203825160,5026187586016,0), (211434840,43251889900816,0),
  (217785240,17746918784191,1), (227991240,2278944387316,1), (230020679,44106385238483,0), (234511200,13123473875416,0),
  (238865760,38040397555141,1), (243223679,14250739418483,1), (244849079,45288926675483,1), (250432679,28638410841608,1),
  (253834679,16898614889108,0), (257361840,1131405773941,1), (259958160,2408530380391,0), (265356000,38448646315291,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_0 : {xs : List Point // Path 54970801318125 (0,849570089041,0) xs} :=
  ⟨arc17_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_0_ok : Path 54970801318125 (0,849570089041,0) arc17_0 := checkedArc17_0.property

private def arc17_1 : List Point := [
  (273452879,4169926214483,0), (273918240,15129261578566,1), (274333079,53485631056733,0), (275562000,22980671918416,0),
  (279689879,37617768286358,0), (284792760,50890714746391,1), (286493760,39150918793891,1), (289642079,656549270483,0),
  (290644200,10505816669791,0), (294998760,35422740349516,1), (296359679,35063569437233,1), (300101879,22149793889483,0),
  (309562679,5207923617233,1), (311668679,37205288969108,0), (313494840,53484549886441,1), (320173679,7855799087858,0),
  (321489000,35830989109666,1), (331695000,20363014712791,0), (335569079,7081707866108,0), (345866760,1083459460141,0),
  (351131760,32805083143891,1), (356072760,40586286381391,0), (367121160,32392603826641,1), (377165160,4954419206641,1),
  (383110679,10552779239108,1), (391210679,53277628665983,0), (392836079,29345014604858,1), (397807200,40489890116041,0),
  (398419679,12694498770983,1), (398759760,33915604382641,1), (420657840,28497822014566,0), (422925840,31168361183941,0),
  (423254160,29774946621016,0), (427676879,21673856215733,0), (437214240,42495677819191,0), (437629079,39683438517983,0),
  (443734200,53340207307291,0), (449449679,1509963437858,1), (464758679,3651682969733,1), (466054679,14885322983483,0),
  (468338760,35350971970141,0), (468852840,44018678375191,1), (469181160,42625263812266,0), (474122160,50406467049766,1),
  (479058840,28550703978316,1), (479387160,27157289415391,0), (479587079,4834224406733,0), (481363679,17027042515358,0)
]

set_option maxRecDepth 4096 in
private def checkedArc17_1 : {xs : List Point // Path 54970801318125 (265356000,38448646315291,0) xs} :=
  ⟨arc17_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_1_ok : Path 54970801318125 (265356000,38448646315291,0) arc17_1 := checkedArc17_1.property

private def arc17_2 : List Point := [
  (488572679,31414713938483,1), (492881879,16544305731983,0), (493347240,39878020613566,0), (499867200,50722550101666,0),
  (504221760,20668672463266,1), (522717840,38730482000191,0), (530255160,47788809844141,0), (531097679,49579668486608,0),
  (535520160,24539632209766,0), (544300679,19724022666608,0), (546406679,51721388018483,1), (549480240,37260363407941,0),
  (551509679,34111694089733,1), (554911679,22371898137233,0), (562055760,6311219305141,0), (570307079,21597806915483,1),
  (576015840,19031950503316,1), (590719079,6129832518608,1), (605536679,28290900794108,0), (605613240,34642706202316,1),
  (610639679,10681206865358,1), (612745679,42678572217233,1), (614041679,53912212230983,0), (629880840,13743754128316,0),
  (632477160,15020878734766,1), (632677079,26251419725483,1), (640868879,600393661358,0), (642683160,54523705656016,1),
  (651955079,14696710646108,1), (652957200,38586139421041,0), (657058079,52057818035483,1), (677561760,20596904083891,0),
  (679084679,33635756415983,1), (686013840,11126096922691,1), (693913079,34818297852983,1), (695689679,47011115961608,0),
  (699496679,18167782019108,0), (700792679,29401422032858,0), (702104879,9167271788858,0), (702570240,25123952727316,0),
  (712776240,9655978330441,0), (713444760,5914604577016,1), (723650760,45417431498266,0), (728753879,27147139463858,1),
  (738706079,45156721766108,0), (744743160,9785564323516,0), (749684160,17566767561016,1), (758703240,22506295521691,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_2 : {xs : List Point // Path 54970801318125 (481363679,17027042515358,0) xs} :=
  ⟨arc17_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_2_ok : Path 54970801318125 (481363679,17027042515358,0) arc17_2 := checkedArc17_2.property

private def arc17_3 : List Point := [
  (760252079,25775482051733,1), (760347000,30357705861541,0), (765835679,9124966217858,1), (768443879,124455987608,0),
  (768909240,7038321124816,1), (769237679,52355971583483,1), (771278760,46527952737016,1), (774518760,11078150608891,0),
  (780664079,10307507654858,1), (781484760,31059978340141,0), (789736079,33972186432983,1), (795611160,30417084752266,0),
  (798279840,5890782511441,0), (805817160,14949110355391,1), (810401879,20246043194483,1), (815504879,2636349265733,1),
  (824965679,40665280311608,0), (827411760,43910295531391,1), (835576679,43313155782233,1), (835916760,40182117087016,0),
  (840857760,47963320324516,1), (841700160,266810848516,1), (847003079,1264691853608,1), (848779679,13457509962233,0),
  (850885679,45454875314108,1), (855194879,30584467107608,1), (861950160,12331453149766,1), (862407000,40590365847166,0),
  (866281079,44680784092358,1), (871384079,27071090163608,0), (876740760,33281020817641,1), (876740879,11203227393233,1),
  (897504840,54013369523941,0), (897833160,52619954961016,1), (905442840,35874855957691,0), (906613679,33764184042233,1),
  (907710840,38545395127066,0), (908039160,37151980564141,1), (908239079,9831569981108,0), (910015679,22024388089733,1),
  (913822679,48151855465358,0), (917224679,36412059512858,0), (928651079,49334396902358,0), (943079879,2160411591983,1),
  (961575840,33257198752066,1), (972952679,24721368240983,1), (980161679,39109039664108,0), (984652200,3128782726666,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_3 : {xs : List Point // Path 54970801318125 (758703240,22506295521691,1) xs} :=
  ⟨arc17_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_3_ok : Path 54970801318125 (758703240,22506295521691,1) arc17_3 := checkedArc17_3.property

private def arc17_4 : List Point := [
  (989006760,28045706406391,1), (993947760,35826909643891,1), (996766679,52484399209733,1), (1004062079,8985458561108,1),
  (1007502840,46107515943316,0), (1015040160,195042469141,0), (1019371079,11127178092983,1), (1024059240,5134570429816,0),
  (1024727879,50230116640733,1), (1025703000,12985980769666,1), (1036634760,29156227645141,1), (1050080760,33209252438266,1),
  (1059703679,210578042858,1), (1061129160,25015569883516,1), (1065211679,20468147442233,0), (1066912679,14598249465983,0),
  (1071173160,52548186581641,0), (1081609200,48580830569791,1), (1085710079,2084362291733,1), (1091815200,33112856172916,0),
  (1096007760,46059569629516,0), (1101019079,4226081823608,0), (1102973760,11070596042641,1), (1106122079,41587189212983,0),
  (1117262160,22397912677891,0), (1142096760,15909295725766,0), (1151168879,53667444284483,1), (1151962679,50928158562233,0),
  (1156271879,36057750355733,1), (1167358079,50154067340483,1), (1173395160,19780255472266,0), (1177817879,16676510641358,0),
  (1178793000,849570089041,1)
]

set_option maxRecDepth 4096 in
private def checkedArc17_4 : {xs : List Point // Path 54970801318125 (984652200,3128782726666,1) xs} :=
  ⟨arc17_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc17_4_ok : Path 54970801318125 (984652200,3128782726666,1) arc17_4 := checkedArc17_4.property

private def cycle17 : Orbit := (54970801318125, 849570089041, (arc17_0 ++ (arc17_1 ++ (arc17_2 ++ (arc17_3 ++ arc17_4)))))

set_option maxRecDepth 4096 in
private lemma cycle17_ok : OrbitValid cycle17 :=
  ⟨by decide, by decide, (joinPath arc17_0_ok (joinPath arc17_1_ok (joinPath arc17_2_ok (joinPath arc17_3_ok arc17_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc18_0 : List Point := [
  (1098360,35122754395354,1), (1292879,47819191309202,1), (1701000,23997597952954,0), (2313360,40868002028479,1),
  (3236879,68295843129827,1), (3742200,27297432490954,1), (3819960,13055110922479,0), (4694879,24101630567327,1),
  (4937879,16735928473577,0), (5443200,3579871749079,1), (6395879,51943984481702,0), (6638879,44578282387952,0),
  (6804000,32247184297954,0), (7221960,45022258009354,0), (8096879,384069825452,0), (8436960,50767505642479,0),
  (9797879,28226423739827,0), (10040879,20860721646077,0), (11498879,56068777654202,1), (11741879,48703075560452,1),
  (13199879,4508862997952,1), (14900879,32351216912327,0), (16601879,60193570826702,0), (20003879,36476010084827,1),
  (20246879,29110307991077,1), (20852640,7015186804,0), (21533040,54041805746554,0), (21704879,64318363999202,1),
  (22553640,55691723015554,1), (24254640,31974162273679,1), (24426360,50148786666604,0), (25106879,40600803257327,1),
  (25349879,33235101163577,0), (25955640,8256601531804,0), (26636040,62291392091554,1), (28337040,38573831349679,0),
  (28751879,9517540421702,1), (28848960,4363582451854,0), (30038040,14856270607804,0), (30209879,44725596429827,0),
  (30452879,37359894336077,0), (30549960,60048290280604,0), (31058640,16506187876804,1), (31230360,34680812269729,1),
  (31716360,5218003894729,0), (31739040,70540978436554,1), (32931360,10963251527854,1), (33611879,21008035687952,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_0 : {xs : List Point // Path 79402268570625 (0,47715158694829,0) xs} :=
  ⟨arc18_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_0_ok : Path 79402268570625 (0,47715158694829,0) arc18_0 := checkedArc18_0.property

private def arc18_1 : List Point := [
  (34360200,76794950560954,1), (34437960,62552628992479,0), (34460640,48473334963679,1), (34632360,66647959356604,0),
  (35141040,23105856952804,1), (35312879,48850389602327,0), (35555879,41484687508577,0), (36138960,38835068250604,0),
  (36819360,13467590239729,0), (37013879,76692743516702,1), (37353960,44580315883729,1), (37839960,15117507508729,0),
  (38543040,55073004039679,0), (38957879,17767126766702,0), (39054960,20862755141854,0), (39463200,5642268335329,0),
  (39735360,74897545701604,0), (41164200,61326976164079,1), (41436360,51179984959729,1), (42116879,1415268118577,1),
  (42359879,73451834595452,1), (42865200,37609415422204,0), (42942960,23367093853729,1), (45518879,57099975947327,1),
  (45761879,49734273853577,0), (47025360,29966762929729,0), (47462879,77576627767952,1), (48920879,33382415205452,0),
  (49163879,26016713111702,0), (51370200,77826148854079,1), (52322879,9664854463577,1), (52731000,27091192832329,1),
  (54023879,37507208377952,0), (54266879,30141506284202,0), (54432000,3373632090454,0), (55724879,65349562292327,1),
  (56573640,57754119601804,1), (57668879,6423945542327,0), (59126879,41632001550452,0), (60827879,69474355464827,1),
  (61070879,62108653371077,0), (61167960,30143539779979,0), (61676640,66003705946804,0), (62528879,17914440808577,1),
  (64229879,45756794722952,0), (64472879,38391092629202,1), (65759040,72603375022804,0), (66173879,66233446543577,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_1 : {xs : List Point // Path 79402268570625 (33611879,21008035687952,1) xs} :=
  ⟨arc18_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_1_ok : Path 79402268570625 (33611879,21008035687952,1) arc18_1 := checkedArc18_1.property

private def arc18_2 : List Point := [
  (67460040,48885814280929,0), (67874879,14673531887327,0), (67971960,14675565383104,0), (68480640,50535731549929,1),
  (68652360,68710355942854,1), (69672960,70360273211854,0), (71033879,77723941809827,0), (71882640,3100610066179,1),
  (72563040,57135400625929,0), (72734879,26164027153577,1), (72977879,18798325059827,1), (73583640,58785317894929,0),
  (74678879,46640678974202,1), (74775960,78609859556854,1), (75456360,53242381545979,1), (76136879,2446466411702,0),
  (76379879,74483032888577,0), (76476960,54892298814979,1), (77157360,29524820804104,1), (77643360,62012429104,1),
  (77837879,30288820326077,1), (78177960,31174738073104,1), (79344360,55746720257854,1), (79781879,50765472146702,0),
  (80387640,43317343498054,1), (81239879,6571259584202,1), (81988200,47921398353454,1), (82940879,34413613498577,0),
  (83280960,39424324418104,0), (84447360,63996306602854,0), (84470040,49917012574054,0), (84981960,15706763676229,1),
  (85390200,486276869704,0), (85467960,65646223871854,0), (86148360,40278745860979,0), (86342879,10696052756702,1),
  (86585879,3330350662952,0), (88043879,38538406671077,0), (88869960,18211102388104,1), (89744879,66380760585452,1),
  (89987879,59015058491702,1), (91445879,14820845929202,1), (92271960,50178249474979,1), (92952360,24810771464104,1),
  (93389879,35297497749827,1), (93486960,55923497108104,0), (95256000,69370322850454,0), (96791879,11579937007952,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_2 : {xs : List Point // Path 79402268570625 (66173879,66233446543577,1) xs} :=
  ⟨arc18_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_2_ok : Path 79402268570625 (66173879,66233446543577,1) arc18_2 := checkedArc18_2.property

private def arc18_3 : List Point := [
  (97297200,72670157388454,1), (98492879,39422290922327,0), (98658000,21935201366704,1), (99075960,34710275078104,0),
  (99950879,74630346930452,0), (100193879,67264644836702,1), (100359000,77619909195454,0), (101651879,23070432274202,0),
  (103352879,50912786188577,0), (103595879,43547084094827,0), (103761000,30184787711704,0), (104201640,28880567394304,1),
  (105053879,78755140102952,1), (105296879,71389438009202,0), (106754879,27195225446702,1), (107094960,24987548314354,0),
  (108455879,55037579361077,1), (108795960,1269987572479,0), (110156879,3477664704827,1), (110399879,75514231181702,1),
  (111005640,13412592997429,0), (111857879,31320018619202,0), (112197960,33237134659354,1), (114407640,45379740084304,1),
  (114579360,63554364477229,0), (115065360,34091556102229,0), (115088040,20012262073429,0), (115502879,236755783577,0),
  (116280360,39836803735354,1), (117300960,41486721004354,0), (117981360,16119242993479,1), (118661879,63287165706077,0),
  (118904879,55921463612327,0), (119510640,53629326429304,0), (120605879,4361548956077,1), (121188960,43991059716229,1),
  (121211640,29911765687429,1), (121383360,48086390080354,0), (121869360,18623581705354,0), (121892040,4544287676554,0),
  (122063879,39569604964202,1), (123084360,24368829338479,1), (123570360,74308289534104,1), (123764879,67411958878577,1),
  (124007879,60046256784827,0), (124785360,651268596604,0), (125708879,8486342128577,1), (125805960,2301185865604,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_3 : {xs : List Point // Path 79402268570625 (96791879,11579937007952,1) xs} :=
  ⟨arc18_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_3_ok : Path 79402268570625 (96791879,11579937007952,1) arc18_3 := checkedArc18_3.property

private def arc18_4 : List Point := [
  (126486360,56335976425354,1), (127409879,36328696042952,0), (127992960,28523085319354,0), (128867879,71536752051077,1),
  (129110879,64171049957327,1), (130374360,58840315137229,1), (130908960,10550772210604,0), (130977000,47715158694829,1)
]

set_option maxRecDepth 4096 in
private def checkedArc18_4 : {xs : List Point // Path 79402268570625 (125805960,2301185865604,1) xs} :=
  ⟨arc18_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc18_4_ok : Path 79402268570625 (125805960,2301185865604,1) arc18_4 := checkedArc18_4.property

private def cycle18 : Orbit := (79402268570625, 47715158694829, (arc18_0 ++ (arc18_1 ++ (arc18_2 ++ (arc18_3 ++ arc18_4)))))

set_option maxRecDepth 4096 in
private lemma cycle18_ok : OrbitValid cycle18 :=
  ⟨by decide, by decide, (joinPath arc18_0_ok (joinPath arc18_1_ok (joinPath arc18_2_ok (joinPath arc18_3_ok arc18_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc19_0 : List Point := [
  (445500,42474224183192,0), (11566919,102607049190046,0), (16305419,87373044153796,1), (19221419,116801190401296,1),
  (32999519,66684953355421,0), (34530419,19079987446921,1), (41553000,31454556148817,0), (45927000,119738994891317,0),
  (61236000,50406074359442,1), (62232419,46428406044421,1), (67291679,34431497095396,0), (76545000,107182639204442,1),
  (78926519,25740315246046,0), (90255179,77013920729146,0), (134038919,77494337816296,0), (136182179,36069282619771,0),
  (139927500,83358203569442,1), (147817019,27378100770421,0), (154086419,90648615202546,1), (159145679,78651706253521,0),
  (170780519,69960524404171,0), (177049919,7121553459421,1), (193744019,112542948037921,1), (195615000,114401027256317,1),
  (200013419,49703977093171,0), (201408239,42762192818746,1), (216707519,29015886294796,0), (236439000,55622724548192,0),
  (241201919,23993344020046,1), (245389500,68132864065067,1), (245940419,8759338983796,1), (250999679,122871915411646,0),
  (260698500,124909428910067,1), (267373019,98946728526046,0), (272160000,19955395350692,1), (285598019,30653671819171,0),
  (287128919,109158191287546,0), (287469000,76731960195692,0), (291316500,112353073223192,1), (291867419,93924186251296,1),
  (292572000,53620986685067,0), (306180000,76064714241317,0), (307881000,110397551530067,0), (313300019,58002090416671,1),
  (314830919,10397124508171,0), (316225739,3455340233746,0), (320638500,115674860441942,1), (331525019,115818519086671,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_0 : {xs : List Point // Path 126109485376875 (0,75518785733192,0) xs} :=
  ⟨arc19_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_0_ok : Path 126109485376875 (0,75518785733192,0) arc19_0 := checkedArc19_0.property

private def arc19_1 : List Point := [
  (335947500,46341939910067,0), (337243500,30463797004442,1), (339189239,46037763867496,0), (359227019,17057452307296,0),
  (360757919,95561971775671,1), (362152739,88620187501246,1), (363042000,88777049501942,1), (364704239,51315072779371,1),
  (366565500,33785584223192,0), (367416000,50952002867567,1), (381874500,90562149068192,0), (382725000,107728567712567,1),
  (408079739,47675549391871,1), (408969000,6887773283192,1), (424278000,63664338128192,0), (446107500,83904132077567,0),
  (451081019,61277661465421,0), (452611919,13672695556921,1), (454006739,6730911282496,0), (454896000,51107982441317,1),
  (461416500,14571211545692,1), (476725500,71347776390692,1), (492034500,2014855858817,1), (497008019,20333023356046,1),
  (525448739,97173067461871,1), (539226839,47056830415996,0), (552825000,9946706035067,1), (582187500,56122436886317,0),
  (585153839,6112192306621,1), (597496500,112899001731317,0), (598752000,54166915193192,0), (602596379,77050315963021,0),
  (611509500,59444224105067,1), (628114500,100342646044442,0), (642127500,46887868418192,0), (642978000,64054287062567,1),
  (657436500,103664433263192,0), (658732500,87786290357567,1), (672745500,34331512731317,0), (677007839,50332401464746,0),
  (688054500,91108077576317,1), (700471919,118984904433796,0), (709156739,59504000401246,0), (745898339,51970186989121,1),
  (746398919,78040266324421,1), (778936500,33820246350692,0), (786304379,39381248902396,0), (814788839,53607972513496,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_1 : {xs : List Point // Path 126109485376875 (331525019,115818519086671,0) xs} :=
  ⟨arc19_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_1_ok : Path 126109485376875 (331525019,115818519086671,0) arc19_1 := checkedArc19_1.property

private def arc19_2 : List Point := [
  (815289419,79678051848796,1), (824863500,78040455508817,1), (832231379,124546096169896,0), (840172500,8707534976942,0),
  (845907419,10345131316921,0), (871014179,11502499754146,0), (874314000,67269199388192,1), (883679339,55245758037871,1),
  (901121879,74396317396,1), (903676500,113444930239442,1), (904932000,54712843701317,1), (905612519,45393741538546,0),
  (907143419,123898261006921,1), (911881919,108664255970671,0), (914797919,11982916841296,1), (929606339,14301119928496,0),
  (935550000,42156488014442,1), (937761419,54565340475046,0), (948307500,47433796926317,1), (949603500,31555654020692,1),
  (953070419,82953622897546,1), (959203739,60777833586871,1), (963616500,104210361771317,0), (964912500,88332218865692,0),
  (980221500,18999298333817,0), (980772419,110302041495046,1), (994234500,91654006084442,1), (995085000,108820424728817,0),
  (997466519,89613950696671,0), (998997419,42008984788171,1), (1008795179,14778070802896,1), (1009543500,22321085552567,0),
  (1014646500,125319597418817,0), (1026148500,63219507491942,0), (1029955500,55986676886942,1), (1041457500,119996072336942,1),
  (1043393519,48669312587296,0), (1051057739,104998042744996,0), (1071095519,76017731184796,0), (1075542419,57840911523796,0),
  (1086088500,53984939023817,1), (1089320519,7724674477921,0), (1096984739,64053404635621,1), (1100425500,91142739703817,1),
  (1112284019,50307098111671,0), (1115734500,21809819171942,0), (1131043500,78586384016942,0), (1135247519,92889521745421,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_2 : {xs : List Point // Path 126109485376875 (814788839,53607972513496,1) xs} :=
  ⟨arc19_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_2_ok : Path 126109485376875 (814788839,53607972513496,1) arc19_2 := checkedArc19_2.property

private def arc19_3 : List Point := [
  (1142911739,23108766526246,1), (1161661500,66030028330067,1), (1165875239,65691190159996,0), (1169539679,60636065485396,0),
  (1176970500,122806593175067,0), (1197382500,30362699132567,1), (1204138019,94527307269796,0), (1208876519,79293302233546,0),
  (1215466679,19691427376021,0), (1231840019,121875725867296,0), (1241730000,42702416522567,1), (1249830000,38046137395067,1),
  (1250065019,53582669160421,0), (1254803519,38348664124171,0), (1257039000,99478981367567,0), (1261393679,104856274643521,1),
  (1269796500,104756290279442,1), (1272348000,30146060835692,1), (1280448000,25489781708192,1), (1295757000,82266346553192,1),
  (1300414500,92199934592567,1), (1301710500,76321791686942,0), (1311066000,12933426021317,0), (1315723500,22867014060692,1),
  (1320826500,125865525926942,1), (1329171239,74244070120621,1), (1331032500,79643578905692,1), (1341919019,97802878318546,1),
  (1346341500,10310658373817,1), (1362946500,51209080313192,1), (1366753500,43976249708192,1), (1369621019,125151296916046,0),
  (1376959500,123863788063817,1), (1382062500,100752814553192,1), (1415548019,84206658806671,0), (1421914500,22355747680067,1),
  (1434803339,68348042232871,1), (1452245879,13176680512396,1), (1461475019,43262020697296,1), (1466952239,77519641169371,1),
  (1467841500,66575956838192,1), (1483150500,123352521683192,0), (1488253500,100241548172567,1), (1489915739,120102064803121,1),
  (1498459500,54019601151317,1), (1503562500,30908627640692,0), (1507402019,2317382587921,0), (1512879239,36575003059996,1)
]

set_option maxRecDepth 4096 in
private def checkedArc19_3 : {xs : List Point // Path 126109485376875 (1135247519,92889521745421,0) xs} :=
  ⟨arc19_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_3_ok : Path 126109485376875 (1135247519,92889521745421,0) arc19_3 := checkedArc19_3.property

private def arc19_4 : List Point := [
  (1513768500,110796165996317,0), (1526657339,112568251390996,1), (1534180500,18352271953817,0), (1549489500,75128836798817,0),
  (1549620839,29041189647871,0), (1564798500,5795916266942,1), (1572584339,71623613281621,0), (1580107500,62572481111942,0),
  (1586628000,26035710216317,0), (1590026879,16452251561146,0), (1595547839,114206036915371,0), (1612990379,59034675194896,0),
  (1619011919,56749054507546,0), (1623199500,7534799663192,1), (1632555000,70255919374442,1), (1635953879,101617098828646,0),
  (1642315500,57078533903192,0), (1649629919,113525619352546,0), (1652521500,10856586881942,0), (1672933500,44522178216317,1),
  (1673623739,82432997742496,1), (1681880879,60672460719271,1), (1683139500,124409716571942,0), (1684435500,108531573666317,1),
  (1687401839,32316760696621,1), (1688242500,101298743061317,0), (1695556919,72580981243171,1), (1703551500,31965822529442,0),
  (1722708000,124363500401942,1), (1729066500,42520440353192,0), (1753326000,111807144715067,1), (1756792919,60024625556296,1),
  (1768189500,75518785733192,0)
]

set_option maxRecDepth 4096 in
private def checkedArc19_4 : {xs : List Point // Path 126109485376875 (1512879239,36575003059996,1) xs} :=
  ⟨arc19_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc19_4_ok : Path 126109485376875 (1512879239,36575003059996,1) arc19_4 := checkedArc19_4.property

private def cycle19 : Orbit := (126109485376875, 75518785733192, (arc19_0 ++ (arc19_1 ++ (arc19_2 ++ (arc19_3 ++ arc19_4)))))

set_option maxRecDepth 4096 in
private lemma cycle19_ok : OrbitValid cycle19 :=
  ⟨by decide, by decide, (joinPath arc19_0_ok (joinPath arc19_1_ok (joinPath arc19_2_ok (joinPath arc19_3_ok arc19_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc20_0 : List Point := [
  (8164800,28433652909139,1), (15726960,21238141861414,0), (42677399,73884685142507,1), (61653960,106402989128914,1),
  (65629559,10158248193332,1), (66781379,34045999981232,1), (69553199,42754628434757,1), (77207699,49851699040382,1),
  (107580960,65458351019539,0), (126876899,25842976427507,0), (137781000,58605301791514,0), (145945800,31709223957889,0),
  (155442359,51394048173707,0), (160744500,101187725425264,1), (165609479,69628406966357,1), (180689940,55301654419489,1),
  (183708000,17660663682139,0), (191260440,14850951626989,1), (211076399,103910753089382,0), (226616940,14357016310114,1),
  (229635000,102825510949639,1), (234295859,116498189150582,1), (234499979,7392557040107,0), (237187440,100015798894489,1),
  (237952199,72780696381632,1), (306077940,101653584418864,0), (306690300,77567218640389,1), (311044979,78363263096357,1),
  (316186859,74323045514957,1), (318470940,58577225468239,1), (318699479,85460333701982,0), (322151699,24738987666632,1),
  (326353979,92557404307607,0), (336695940,32320663886989,1), (341434440,101159649101989,1), (352617300,36622580531014,1),
  (356511899,112645609219382,0), (364166399,119742679825007,1), (364397940,17632587358864,0), (385077359,12087195588707,1),
  (387589979,23224483775732,1), (393348960,6862024480789,0), (396401040,16925479957864,1), (397931940,19764308200114,1),
  (398544300,121787427798514,0), (405586440,33958449411364,1), (410324940,102797434626364,0), (420809699,46151516929757,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_0 : {xs : List Point // Path 126109485376875 (0,55329730742764,0) xs} :=
  ⟨arc20_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_0_ok : Path 126109485376875 (0,55329730742764,0) arc20_0 := checkedArc20_0.property

private def arc20_1 : List Point := [
  (428549940,76540873045114,0), (431757540,16431544640989,1), (440711399,64603900504382,0), (443858940,104929155467614,0),
  (445560059,60158367112082,1), (456251940,61852796516989,0), (461622359,83057901644957,0), (467587199,33473843796632,0),
  (471789479,101292260437607,1), (475241699,40570914402257,0), (476931359,97252042856207,0), (477684540,101596391908489,1),
  (479215440,104435220150739,0), (488255040,61145689115989,1), (489785940,63984517358239,0), (498981060,76631687819164,0),
  (523611540,60651753799114,1), (525142440,63490582041364,1), (531129960,10137595529539,1), (534182040,20201051006614,0),
  (551786699,111541620458507,1), (553476359,42113263535582,1), (554093460,52720019163289,0), (555988979,53250551722607,1),
  (566330940,79816444093864,1), (577056960,95302442797039,0), (580109040,105365898274114,1), (581554199,69080514271007,1),
  (590835060,120851896977289,0), (598650059,75990293847707,0), (603072540,21838836530989,1), (606304559,83087364453332,0),
  (612777960,119505273323914,0), (613798560,37324835234164,1), (614712359,98889828380582,1), (615465540,104871962957239,1),
  (616996440,107710791199489,0), (626036040,64421260164739,1), (628331699,56402841137882,0), (636762060,79907258867914,1),
  (659725560,122489682501664,0), (661392540,63927324847864,0), (675195059,20851514527082,0), (682849559,27948585132707,1),
  (690504059,35045655738332,0), (694926540,66059045689114,1), (704631960,37615997105164,0), (706566359,57945190271207,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_1 : {xs : List Point // Path 126109485376875 (420809699,46151516929757,1) xs} :=
  ⟨arc20_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_1_ok : Path 126109485376875 (420809699,46151516929757,1) arc20_1 := checkedArc20_1.property

private def arc20_2 : List Point := [
  (726989699,77815370401007,0), (737801460,15050952102664,0), (740853540,25114407579739,0), (742298699,92009511612257,0),
  (750558960,122780844372664,1), (751579560,40600406282914,0), (783111359,2806410950582,1), (790765859,9903481556207,0),
  (793278479,21040769743232,0), (796485960,81836206263289,1), (819449460,124418629897039,0), (828285059,36683441262707,0),
  (832707540,69334616737864,1), (835939559,43780511868332,1), (843594059,50877582473957,1), (859656359,73777117006832,1),
  (869823479,92011475799482,0), (887734199,100744367742257,0), (903043199,114938508953507,0), (912484559,114751217924582,1),
  (918540000,119203366193389,1), (920139059,121848288530207,0), (936201359,18638337686207,1), (971933699,52702659027257,1),
  (972631800,51362650250389,1), (995595300,93945073884139,1), (996684059,66709509209582,1), (1004338559,73806579815207,1),
  (1041522300,53000435774764,0), (1048478699,123673365083507,0), (1064485800,95582859408514,0), (1073229059,11570729888957,1),
  (1076266440,76592866236364,0), (1080883559,18667800494582,1), (1086496859,107945309189957,0), (1102248000,81534299132764,0),
  (1109800440,78724587077614,1), (1123102379,4565860542482,1), (1130756879,11662931148107,1), (1140418440,9391666545739,0),
  (1145156940,78230651760739,0), (1148175000,40589661023389,1), (1156339800,13693583189764,0), (1186345440,94556513813239,1),
  (1197071460,110042512516414,0), (1206150059,58745885416457,1), (1214956379,89730707809982,1), (1217065500,42227446547764,1)
]

set_option maxRecDepth 4096 in
private def checkedArc20_2 : {xs : List Point // Path 126109485376875 (706566359,57945190271207,0) xs} :=
  ⟨arc20_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_2_ok : Path 126109485376875 (706566359,57945190271207,0) arc20_2 := checkedArc20_2.property

private def arc20_3 : List Point := [
  (1233973559,34499727230207,1), (1235480040,119612032676614,1), (1247241359,4764821154332,0), (1247581440,82000158126364,0),
  (1270544940,124582581760114,1), (1278199440,12667237594489,0), (1290616859,87018049711832,0), (1291977540,38216691774739,0),
  (1293508440,41055520016989,1), (1298271359,94115120317457,1), (1310518559,105470433286457,0), (1337904540,123381539042239,1),
  (1357815960,29791021822039,1), (1366894559,81674882757707,1), (1371594060,55340476002289,0), (1373261040,122887603725364,1),
  (1393016940,99469870386364,1), (1396224540,39360541982239,1), (1400331359,20596747889957,1), (1406795040,125019324566614,0),
  (1407985859,27693818495582,1), (1417521060,14395837892914,0), (1419188040,81942965615989,1), (1420487399,90262540386257,0),
  (1429758540,41492262823489,0), (1435785059,19439032831457,0), (1443439559,26536103437082,0), (1451361359,109947047053082,1),
  (1452245879,57520925830607,1), (1452722040,84074686457239,1), (1459015859,117044117658707,0), (1469221859,84470383340582,0),
  (1475685540,547624714114,0), (1476876359,91567453946207,0), (1500179940,45968876590114,1), (1509375060,58616047051039,0),
  (1512330059,90409738887707,1), (1519984559,97506809493332,1), (1521136379,121394561281232,1), (1527639059,104603880098957,1),
  (1534005540,42636113030989,0), (1535560859,61905338338082,0), (1541523960,118231440138289,0), (1544576040,2185410238489,0),
  (1545766859,29331604019957,0), (1546106940,5024238480739,1), (1553421359,36428674625582,0), (1578265560,60253832575414,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_3 : {xs : List Point // Path 126109485376875 (1217065500,42227446547764,1) xs} :=
  ⟨arc20_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_3_ok : Path 126109485376875 (1217065500,42227446547764,1) arc20_3 := checkedArc20_3.property

private def arc20_4 : List Point := [
  (1579932540,1691474921614,1), (1581231899,113191537727507,0), (1588875059,35270959567082,0), (1590503040,87350257505989,1),
  (1597681379,66255781960607,1), (1608107699,82061481019757,1), (1623171960,101489632555789,0), (1625859540,86856322189114,1),
  (1637620859,114496451287457,0), (1645275359,121593521893082,1), (1647156060,61891618099789,1), (1650122399,50955687801257,0),
  (1657776899,58052758406882,0), (1665420059,106241665623332,0), (1665431399,65149829012507,0), (1671786540,45911684079739,1),
  (1673074559,113338736228957,0), (1680996359,70640194468082,1), (1681880879,18214073245607,1), (1684652699,26922701699132,0),
  (1688650859,77737265073707,1), (1714165859,59357671966832,0), (1716046560,63529403624164,0), (1721820359,66454742572457,1),
  (1726667399,121926393857507,1), (1737989460,62182779970789,1), (1741976399,10011049691882,1), (1749619559,58199956908332,1),
  (1757274059,65297027513957,0), (1758425879,89184779301857,1), (1760952960,104765203604539,1), (1761197699,97893407755382,1),
  (1761973560,22584765514789,0), (1768189500,55329730742764,0)
]

set_option maxRecDepth 4096 in
private def checkedArc20_4 : {xs : List Point // Path 126109485376875 (1578265560,60253832575414,0) xs} :=
  ⟨arc20_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc20_4_ok : Path 126109485376875 (1578265560,60253832575414,0) arc20_4 := checkedArc20_4.property

private def cycle20 : Orbit := (126109485376875, 55329730742764, (arc20_0 ++ (arc20_1 ++ (arc20_2 ++ (arc20_3 ++ arc20_4)))))

set_option maxRecDepth 4096 in
private lemma cycle20_ok : OrbitValid cycle20 :=
  ⟨by decide, by decide, (joinPath arc20_0_ok (joinPath arc20_1_ok (joinPath arc20_2_ok (joinPath arc20_3_ok arc20_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc21_0 : List Point := [
  (18928080,53945122940827,1), (19172819,26169428602376,1), (27930420,102828659192377,0), (52342319,58561186751126,0),
  (57200580,41388767253952,1), (61527719,26788147578251,1), (63154080,14213659293952,0), (75898620,107268877725127,1),
  (98035920,94241117104252,0), (98862120,74513167237627,0), (120999420,61485406616752,1), (121232819,9427621019876,0),
  (161288939,100669779101951,1), (165711420,32403881644252,0), (167159819,102781395909251,0), (167412539,79487752986701,1),
  (191931120,33169914662002,0), (212216879,96855558591851,1), (212610539,7217217149201,0), (213339539,46732042499201,1),
  (223885620,8273841585127,1), (223898580,37142656635202,1), (229450439,12021388020701,0), (236303039,30354187255451,1),
  (236643120,4088389689502,0), (243471420,96970759644877,0), (243957539,66931397299826,0), (258537539,100570992038576,1),
  (258780420,117170114445502,0), (260253000,39724176350977,1), (288183420,67889234672377,0), (294734819,81854136431126,1),
  (298457579,29742747326351,0), (312848039,17797831568576,1), (314126219,98850710650751,0), (321421079,13364892082601,1),
  (337089719,82472855407001,1), (337366620,35899557202627,1), (346357620,43759194613252,0), (359115120,39573742717627,1),
  (362993400,71594269480852,0), (373831319,81490184092376,1), (381252420,26545982096752,0), (403013880,59088982661827,1),
  (405688500,42453818891602,1), (413887439,46622856797576,0), (425964420,123573942501127,0), (436121939,116839661580701,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_0 : {xs : List Point // Path 126109485376875 (0,74663600870977,0) xs} :=
  ⟨arc21_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_0_ok : Path 126109485376875 (0,74663600870977,0) arc21_0 := checkedArc21_0.property

private def arc21_1 : List Point := [
  (439925580,41934695762077,1), (459814439,13867146310076,1), (462889080,9178985274577,0), (488648819,125710393250501,1),
  (488901539,102416750327951,0), (503724420,62031335124877,0), (505012439,67706095849451,1), (519519539,122616105128576,1),
  (519859620,62502740058877,1), (523737900,94523266822102,1), (524369819,44185069370501,1), (534828539,69661039840451,1),
  (540794880,114773690490577,1), (548436420,32949810152377,0), (550939439,34950385361951,1), (551056079,101805310398851,1),
  (556669379,103406700689351,1), (562397580,77420048790202,1), (563758380,82017980003077,1), (565446539,89860394641076,0),
  (570296819,11429358883001,1), (621932580,57887939943952,0), (623246400,36654844960852,0), (642331620,97988093087002,1),
  (664468920,84960332466127,1), (665941500,7514394371602,0), (666485939,118685419870076,1), (670908420,68435163180502,1),
  (686217420,88634517981127,1), (686230380,117503333031202,0), (695320319,104419181433626,1), (700178580,6995271242077,1),
  (712412939,85929709382576,1), (717807539,25232857917326,1), (720091620,36445485710752,1), (735376439,69551854138826,1),
  (741500039,48369828023576,1), (757610939,13659173545076,0), (763734539,118586632806701,0), (781303439,36796143651326,0),
  (782677080,80816937285202,1), (783990900,59583842302102,1), (786304379,65737633628726,0), (786698039,102208777562951,0),
  (803537939,107012948434451,1), (808689420,124119871009252,1), (809267879,49359778384976,0), (809661539,85830922319201,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_1 : {xs : List Point // Path 126109485376875 (436121939,116839661580701,1) xs} :=
  ⟨arc21_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_1_ok : Path 126109485376875 (436121939,116839661580701,1) arc21_1 := checkedArc21_1.property

private def arc21_2 : List Point := [
  (824011380,47078555483077,0), (857872620,92130193539502,0), (880836120,59374483052002,0), (895508579,108356452496351,1),
  (902584620,63048668567002,1), (911177219,51354930443876,1), (914749319,17980500980501,1), (918472079,91978597252601,1),
  (921771900,115268550130852,1), (949158000,65928744740977,1), (957104219,18599219956376,0), (961792380,102763263311827,0),
  (969433920,20939382973627,0), (994098539,120432391096076,0), (995653620,21705415991377,1), (1010209439,85721736617576,0),
  (1018617120,115059190880752,1), (1025056620,98534021595127,0), (1027621080,25678157964577,1), (1040365620,118733376395752,0),
  (1044243900,24644417782102,1), (1047193920,85506260974252,1), (1050571620,90163117803877,0), (1056865439,92480851480076,0),
  (1062502920,105705615774877,1), (1062989039,71298825364826,0), (1067207400,117998192671477,1), (1079099939,36588170886326,0),
  (1084264380,12139130963077,1), (1084829879,105044486213726,1), (1091905920,56424736001752,1), (1102792439,59725140992576,1),
  (1107214920,76624090802377,1), (1107227880,105492905852452,1), (1125143579,70687385435726,1), (1131150539,108759919660451,1),
  (1140812219,13685863383251,1), (1144139580,88338618952702,0), (1144384319,106420919296751,1), (1154114039,92382064416701,0),
  (1156398120,44634413332627,0), (1162497539,42364614434201,1), (1163775719,123417493516376,1), (1166715900,60129770810227,1),
  (1173043620,125648470832002,0), (1185461039,25986759190451,1), (1186739219,107039638272626,1), (1188352620,19738340255752,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_2 : {xs : List Point // Path 126109485376875 (809661539,85830922319201,1) xs} :=
  ⟨arc21_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_2_ok : Path 126109485376875 (809661539,85830922319201,1) arc21_2 := checkedArc21_2.property

private def arc21_3 : List Point := [
  (1194034079,21553819704476,0), (1206736380,47624483991202,0), (1209411000,30989320220977,0), (1209702719,90661783028876,1),
  (1229686920,112109443830502,1), (1239961079,114907594593851,1), (1243648080,30470197091452,0), (1245008880,35068128304327,0),
  (1252650420,79353733343002,0), (1255629719,57906072541376,0), (1266611580,123823971980827,0), (1286500439,54811784419451,1),
  (1292371319,56923401226751,1), (1310824620,55223693283877,0), (1331698439,108650733958826,0), (1332427439,22056073931951,1),
  (1333788120,22467982796377,1), (1337822039,87468707843576,0), (1344517380,103309191819952,1), (1352158920,21485311481752,1),
  (1355390939,5678218688201,0), (1360785539,71090852599826,1), (1361514539,110605677949826,0), (1377625439,75895023471326,0),
  (1390431420,8928955794877,1), (1401317939,99031993577576,0), (1401342120,115605119388877,0), (1404392580,53399194432702,1),
  (1406318879,1863998178101,0), (1406712539,38335142112326,0), (1425655080,46423441273327,1), (1430405039,61472112218576,1),
  (1439614620,103048763702002,1), (1446054120,86523594416377,0), (1446632579,93616382776976,1), (1448618580,13667730785827,0),
  (1452245879,95217773067476,1), (1452639539,5579431624826,1), (1461023039,81671467019201,0), (1462301219,36614860724501,0),
  (1465873319,3240431261126,1), (1468191420,73495833795502,1), (1488836819,112972061394251,1), (1489939920,77170019310502,1),
  (1505261880,128703784327,0), (1506950039,48915756531701,0), (1508228219,3859150237001,0), (1512903420,44414308823002,0)
]

set_option maxRecDepth 4096 in
private def checkedArc21_3 : {xs : List Point // Path 126109485376875 (1188352620,19738340255752,1) xs} :=
  ⟨arc21_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_3_ok : Path 126109485376875 (1188352620,19738340255752,1) arc21_3 := checkedArc21_3.property

private def arc21_4 : List Point := [
  (1534763819,80216350906751,0), (1562086620,12424631353252,0), (1568186039,89314466132951,1), (1568526120,122008947444502,1),
  (1584296939,54603811654451,1), (1586399580,69352438614577,1), (1590663420,108981186823627,0), (1605972420,3071056247377,1),
  (1607445000,51734603529727,0), (1607989439,77740781760701,0), (1613860319,79852398568001,0), (1630223939,21848101166951,0),
  (1630408500,18978893042227,0), (1630952939,61362926516951,1), (1635953879,90304416494351,1), (1653916439,44985071273201,1),
  (1658917379,73926561250601,0), (1660040039,23803045157951,0), (1676150939,115201876056326,0), (1676879939,28607216029451,1),
  (1687609080,111813544802077,1), (1699231079,39569460472601,1), (1699867620,68109339182002,0), (1710185400,83604696659602,0),
  (1714899719,108677423797001,0), (1718471819,75302994333626,1), (1725494400,103804051460227,0), (1728444420,38556409275502,0),
  (1729917000,87219956557852,1), (1731822120,43213266105127,1), (1741435319,58925139089876,1), (1744579620,39027814209502,0),
  (1750205880,71099409840577,1), (1768189500,74663600870977,1)
]

set_option maxRecDepth 4096 in
private def checkedArc21_4 : {xs : List Point // Path 126109485376875 (1512903420,44414308823002,0) xs} :=
  ⟨arc21_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc21_4_ok : Path 126109485376875 (1512903420,44414308823002,0) arc21_4 := checkedArc21_4.property

private def cycle21 : Orbit := (126109485376875, 74663600870977, (arc21_0 ++ (arc21_1 ++ (arc21_2 ++ (arc21_3 ++ arc21_4)))))

set_option maxRecDepth 4096 in
private lemma cycle21_ok : OrbitValid cycle21 :=
  ⟨by decide, by decide, (joinPath arc21_0_ok (joinPath arc21_1_ok (joinPath arc21_2_ok (joinPath arc21_3_ok arc21_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc22_0 : List Point := [
  (1099080,104132350848233,0), (3784439,159458665216204,1), (6161400,108644307147083,1), (6479039,231541062728329,0),
  (12400319,126145613394154,1), (14403719,139161627405154,0), (14707080,137130696228233,1), (14900879,36365016012679,1),
  (22606319,138519992911654,0), (24124079,132243541755679,1), (24609719,151536006922654,0), (26236080,59217936303233,1),
  (28274400,162266618389583,1), (30928079,140493128100679,0), (31413719,159785593267654,0), (32037120,8351597980433,1),
  (36779400,182890584252083,1), (39505439,202768993527454,1), (39959039,219199419664579,1), (40542120,28975563842933,1),
  (41179439,178331230803079,0), (41633039,194761656940204,0), (43246080,100465868028233,0), (44606880,199048424850983,0),
  (45284400,203514550114583,0), (51045120,1509679146683,1), (52405920,100092235969433,0), (53111880,219672390713483,1),
  (53880120,87786603004808,1), (57552120,70223495567933,0), (58327319,181830321222904,0), (58643039,215385622802704,1),
  (58983120,100160982522308,0), (59550120,22133645009183,0), (59845079,175553870066929,0), (60330719,194846335233904,0),
  (60344039,217448019388954,0), (62655120,82597875085433,1), (69415920,141340167694433,0), (69685920,115527473912558,1),
  (73158120,55131990389183,1), (74518920,153714547211933,0), (75224880,35087896244108,1), (75226439,7872516126829,0),
  (75337319,202454287085404,0), (76855079,196177835929429,0), (76900439,221641559114329,0), (77354039,238071985251454,0)
]

set_option maxRecDepth 4096 in
private def checkedArc22_0 : {xs : List Point // Path 238206805711875 (0,178399142797583,0) xs} :=
  ⟨arc22_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_0_ok : Path 238206805711875 (0,178399142797583,0) arc22_0 := checkedArc22_0.property

private def arc22_1 : List Point := [
  (78190920,136151439775058,1), (78361319,73783655621029,1), (83704439,229891145459329,0), (84498120,162032880109808,1),
  (85886039,36677321781454,1), (86695920,156775405637558,0), (90153000,158806375228208,1), (91252080,84539583278858,0),
  (91528920,194962478936933,0), (92236439,28496481989329,0), (92690039,44926908126454,0), (93865079,216801801791929,0),
  (93910439,4058719264954,1), (94048319,225140649534154,0), (96051719,238156663545154,1), (109246439,49120447851829,1),
  (113365080,138161894521358,0), (120362879,164233604360179,1), (121607039,79987650092704,0), (121829400,150923437165208,1),
  (121870080,158785860383858,0), (124288319,129468363449779,0), (129586079,21905324391304,0), (130071719,41197789558279,0),
  (133399080,80873100458858,0), (135437400,183921782545208,0), (143264880,200079623144108,1), (144967439,92430776163079,0),
  (147435120,76443421780433,0), (148782719,63884152007029,1), (149703120,2540877439808,0), (150409080,122121032183858,0),
  (156083879,207543932671429,1), (157328039,123297978403954,0), (160009319,172778691761029,0), (161043120,109441767160433,1),
  (161977439,113054742025579,0), (163240920,104184292688183,1), (164715120,91878659723558,0), (165352439,90679375887454,1),
  (165377880,15495128674733,1), (168073920,142371365987558,0), (168343920,116558672205683,1), (168779880,23744715019733,1),
  (175203000,126839228141333,0), (176578920,162995331850058,1), (176848920,137182638068183,1), (180688439,135741104474329,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_1 : {xs : List Point // Path 238206805711875 (77354039,238071985251454,0) xs} :=
  ⟨arc22_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_1_ok : Path 238206805711875 (77354039,238071985251454,0) arc22_1 := checkedArc22_1.property

private def arc22_2 : List Point := [
  (182362439,111303341749954,0), (182387880,56743060399733,1), (182500319,94178466307279,0), (183708000,147463194003833,1),
  (184807080,73196402054483,1), (185083920,183619297712558,0), (190186920,195993677230058,0), (191348039,164545910128954,0),
  (192706319,106552845824779,0), (193858920,178430569793183,1), (195730319,216089020072279,1), (198691920,216617643092558,1),
  (201028079,108525981013804,1), (201073439,133989704198704,1), (202010879,25021834788304,0), (206879400,118956290078333,0),
  (208814879,33271421133304,0), (211733039,162794509853329,1), (212300039,4677438240829,0), (214326000,221709471108833,0),
  (218083439,154613670061204,1), (219020879,45645800650804,1), (226954080,69529919234483,1), (228743039,183418475715829,0),
  (229750319,19130146085404,1), (230444039,185480872302079,1), (231451319,21192542671654,0), (232755120,18663580911683,1),
  (236819880,188736441919733,1), (237234719,171128774492029,0), (240562080,102528264614483,1), (241260120,39287546774183,0),
  (244079039,228480204302704,0), (245437319,170487139998529,0), (245780039,230542600888954,0), (246093120,77474620073558,0),
  (246363120,51661926291683,1), (247454039,206104838164579,0), (249765120,59911512636683,0), (253123920,110404218900683,1),
  (253804439,197923998372454,0), (254868120,72285892154183,0), (257572080,143776196339483,1), (258932880,4151947450358,1),
  (259701120,110472965453558,0), (260268120,32445627940433,1), (261628920,131028184763183,1), (261898920,105215490981308,0)
]

set_option maxRecDepth 4096 in
private def checkedArc22_2 : {xs : List Point // Path 238206805711875 (180688439,135741104474329,1) xs} :=
  ⟨arc22_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_2_ok : Path 238206805711875 (180688439,135741104474329,1) arc22_2 := checkedArc22_2.property

private def arc22_3 : List Point := [
  (262336439,234736140614329,1), (262790039,12959761039579,0), (263103120,118722551798558,1), (263965079,184834654705054,0),
  (265031039,68611732414579,0), (265471319,62440474396654,1), (266151719,206189516458279,0), (267437880,24775913312858,1),
  (271878120,113533823879183,1), (273452879,111642491410804,0), (275236920,164026530143183,1), (278908920,146463422706308,1),
  (279346439,17153300764954,1), (282041039,89235698277079,0), (282721439,232984740338704,0), (283161719,226813482320779,0),
  (283741920,184650496005683,1), (290871000,169118358159458,1), (293381039,23582740281454,1), (299731439,15401900489329,0),
  (299869319,236483830758529,1), (300171719,9230642471404,0), (300475080,115475532072608,1), (301192319,105750802707904,1),
  (307881000,210366289884458,1), (312984000,222740669401958,1), (314083080,148473877452608,1), (315521039,76894055213329,0),
  (316696079,10562143166929,1), (316741439,36025866351829,0), (322588080,169097843315108,1), (327650400,173609799613958,1),
  (328308120,197437354840433,0), (329014080,78810703872608,0), (329102039,66893068592704,0), (331052400,181859385958958,0),
  (332077439,81087594938704,1), (334815120,27944365549808,1), (335407079,33248505615679,1), (335452439,58712228800579,1),
  (335892719,52540970782654,1), (336155400,194233765476458,0), (343193879,196200751447054,0), (346679039,167606768554579,0),
  (348153120,86755404711683,1), (350788439,103773957387454,1), (352462439,79336194663079,1), (352487880,231015571937858,0)
]

set_option maxRecDepth 4096 in
private def checkedArc22_3 : {xs : List Point // Path 238206805711875 (261898920,105215490981308,0) xs} :=
  ⟨arc22_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_3_ok : Path 238206805711875 (261898920,105215490981308,0) arc22_3 := checkedArc22_3.property

private def arc22_4 : List Point := [
  (352600319,62211319220404,1), (353256120,99129784229183,1), (353483039,175856354899579,0), (354603719,75227333231404,0),
  (355453920,93872309756933,0), (358926120,33476826233558,0), (360286920,132059383056308,0), (360992880,13432732088483,0),
  (361448039,132578763042079,1), (361761120,119753750091683,1), (363689039,188230734417079,0), (364823039,110203396903954,0),
  (366095880,25807111605983,1), (367431120,54100792096058,0), (367798439,124397923249954,0), (368791920,152683348918808,0),
  (369061920,126870655136933,1), (369472439,99960160525579,1), (369610319,82835285082904,0), (370266120,140377715954183,0),
  (371173439,102022557111829,1), (372463920,135120241481933,0), (373894920,165057728436308,0), (375921000,137151211072583,0),
  (377020080,62884419123233,1), (377566920,147494620999433,1), (378914879,1304274046429,0), (380159039,155265125490829,0),
  (381833039,130827362766454,0), (382399920,185681694298808,0), (382400039,210917096865829,1), (385525080,83508384985733,1),
  (388183439,122646522974329,0), (392931000,178399142797583,1)
]

set_option maxRecDepth 4096 in
private def checkedArc22_4 : {xs : List Point // Path 238206805711875 (352487880,231015571937858,0) xs} :=
  ⟨arc22_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc22_4_ok : Path 238206805711875 (352487880,231015571937858,0) arc22_4 := checkedArc22_4.property

private def cycle22 : Orbit := (238206805711875, 178399142797583, (arc22_0 ++ (arc22_1 ++ (arc22_2 ++ (arc22_3 ++ arc22_4)))))

set_option maxRecDepth 4096 in
private lemma cycle22_ok : OrbitValid cycle22 :=
  ⟨by decide, by decide, (joinPath arc22_0_ok (joinPath arc22_1_ok (joinPath arc22_2_ok (joinPath arc22_3_ok arc22_4_ok rfl) rfl) rfl) rfl), by decide +kernel⟩


private def arc23_0 : List Point := [
  (1452245879,2026742451070838,0)
]

set_option maxRecDepth 4096 in
private def checkedArc23_0 : {xs : List Point // Path 2143861251406875 (0,1,0) xs} :=
  ⟨arc23_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_0_ok : Path 2143861251406875 (0,1,0) arc23_0 := checkedArc23_0.property

private def arc23_1 : List Point := [
  (1454014919,1706947236406913,1), (1474161239,389509903169888,0), (1477563239,1093818337374263,0), (1480284839,2086037335019138,0),
  (1480550519,1197741519261788,1), (1482688919,1211677427623163,1), (1484632919,1614139390025663,1), (1511168519,1104933672880538,0),
  (1538799239,908202644611763,0), (1541520839,1900421642256638,1), (1544099879,1748318911927088,1), (1565872679,1110625887458588,1),
  (1569417239,815394798230513,0), (1572138839,1807613795875388,0), (1572404519,919317980118038,1), (1574717879,1655511065545838,1),
  (1596490679,1017818041077338,1), (1596898919,1273843953294413,0), (1600035239,722586951849263,0), (1603022519,826510133736788,1),
  (1605335879,1562703219164588,0), (2060348519,1175791727022413,0), (2062026839,322688253775388,0), (2062292519,1578253689424913,0),
  (2064430919,1592189597786288,0), (2064605879,170585523445838,0), (2066374919,1994651560188788,1), (2086378679,1676753750384213,1),
  (2086786919,1932779662601288,0), (2092644839,229880407394138,0), (2095048919,1499381751405038,1), (2117139239,584406380570513,1),
  (2117404919,1839971816220038,1), (2123528519,1392637996662413,1), (2151159239,1195906968393638,0), (2152202519,897368187878663,1),
  (2153880839,44264714631638,1), (2154146519,1299830150281163,0), (2156284919,1313766058642538,0), (2158228919,1716228021045038,0),
  (2178232679,1398330211240463,0), (2178640919,1654356123457538,1), (2182820519,804560341497413,1), (2184764519,1207022303899913,0),
  (2186902919,1220958212261288,0), (2187077879,1943215389327713,1), (2188846919,1623420174663788,1), (2208993239,305982841426763,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_1 : {xs : List Point // Path 2143861251406875 (1452245879,2026742451070838,0) xs} :=
  ⟨arc23_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_1_ok : Path 2143861251406875 (1452245879,2026742451070838,0) arc23_1 := checkedArc23_1.property

private def arc23_2 : List Point := [
  (2215382519,1114214457518663,0), (2217520919,1128150365880038,1), (2217695879,1850407542946463,1), (2239611239,213174995045513,1),
  (2243013239,917483429249888,1), (2245734839,1909702426894763,1), (2248138919,1035342519498788,0), (2703326519,1370688204423038,0),
  (2707408919,1787086075186913,1), (2709352919,45686786182538,0), (2729356679,1871650227784838,0), (2729764919,2127676140001913,1),
  (2733944519,1277880358041788,1), (2735622839,424776884794763,0), (2735888519,1680342320444288,0), (2738201879,272674154465213,0),
  (2760117239,779302857971138,1), (2764562519,1185072511660538,0), (2766240839,331969038413513,1), (2766506519,1587534474063038,0),
  (2770588919,2003932344826913,1), (2790592679,1686034535022338,0), (2791000919,1942060447239413,1), (2794137239,1390803445794263,0),
  (2801206919,1911124498445663,0), (2825798519,999456818898038,0), (2827476839,146353345651013,0), (2827742519,1401918781300538,0),
  (2831824919,1818316652064413,1), (2851828679,1500418842259838,1), (2856416519,906648972516788,0), (2858360519,1309110934919288,1),
  (2882589239,408071472446138,0), (2882854919,1663636908095663,0)
]

set_option maxRecDepth 4096 in
private def checkedArc23_2 : {xs : List Point // Path 2143861251406875 (2208993239,305982841426763,1) xs} :=
  ⟨arc23_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_2_ok : Path 2143861251406875 (2208993239,305982841426763,1) arc23_2 := checkedArc23_2.property

private def arc23_3 : List Point := [
  (3346304519,1565584681823663,1), (3350386919,1981982552587538,0), (3352330919,240583263583163,0), (3378600839,619673362195388,1),
  (3378866519,1875238797844913,1), (3403095239,974199335371763,0), (3406497239,1678507769576138,0), (3433978919,2136956924640038,0),
  (3437115239,1585699923194888,1), (3438158519,1287161142679913,1), (3440102519,1689623105082413,1), (3442240919,1703559013443788,0),
  (3442415879,281954939103338,0), (3464188679,1788123166041713,1), (3467733239,1492892076813638,1), (3468776519,1194353296298663,1),
  (3470454839,341249823051638,0), (3470720519,1596815258701163,1), (3472858919,1610751167062538,1), (3494806679,1695315319660463,0),
  (3498351239,1400084230432388,1), (3499394519,1101545449917413,1), (3501072839,248441976670388,1), (3505420919,1920405283083788,0),
  (3525424679,1602507473279213,1), (3525567239,602967949846763,0), (3530012519,1008737603536163,1), (3531956519,1411199565938663,1),
  (3534094919,1425135474300038,1), (3536038919,1827597436702538,0), (3536379000,1,1)
]

set_option maxRecDepth 4096 in
private def checkedArc23_3 : {xs : List Point // Path 2143861251406875 (2882854919,1663636908095663,0) xs} :=
  ⟨arc23_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc23_3_ok : Path 2143861251406875 (2882854919,1663636908095663,0) arc23_3 := checkedArc23_3.property

private def cycle23 : Orbit := (2143861251406875, 1, (arc23_0 ++ (arc23_1 ++ (arc23_2 ++ arc23_3))))

set_option maxRecDepth 4096 in
private lemma cycle23_ok : OrbitValid cycle23 :=
  ⟨by decide, by decide, (joinPath arc23_0_ok (joinPath arc23_1_ok (joinPath arc23_2_ok arc23_3_ok rfl) rfl) rfl), by decide +kernel⟩


private def arc24_0 : List Point := [
  (15104999,1814780588000053,0), (35040600,809361650481731,1), (43279920,424581301478681,0), (50825999,2117952886178803,1),
  (52539959,1598333048366728,1), (65658600,716553804100481,1), (69209759,167648536485103,0), (91854000,1018282424668856,1),
  (94711799,407813636860303,1), (112061999,2025145039797553,1), (122472000,925474578287606,0), (130445759,74840690103853,1),
  (132911280,861163160166656,1), (135133920,146157762334931,1), (137576999,1629164895237553,1), (151803720,143270407114181,1),
  (153090000,832666731906356,0), (159203999,1273106856025678,1), (163529280,768355313785406,1), (165751920,53349915953681,1),
  (178741080,259444224724031,0), (194147280,675547467404156,0), (209359080,166636378342781,1), (217183799,222197944097803,1),
  (243657720,2008708119377306,1), (255383280,489931774641656,0), (260667720,1480734593297306,1), (270595080,2124881936987156,1),
  (278419799,129390097716553,0), (286001280,397123928260406,1), (321284999,1350741356093803,0), (339655799,36582251335303,1),
  (358220999,2043411980990053,0), (391502279,2044696559435203,0), (400891799,2087635656360928,0), (487778879,1350906347820703,0),
  (513974279,1859080866672703,1), (541928999,1764988441846303,1), (544213080,614913007768406,1), (555546600,1375489513407356,0),
  (585814799,54849192527803,0), (603164999,1672180595465053,1), (612360000,1584410287594481,1), (636067080,336489468624656,1),
  (636446279,1673465173910203,1), (647400600,1097065974263606,1), (666685080,243681622243406,1), (724762080,33611798529656,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_0 : {xs : List Point // Path 2143861251406875 (0,1296705963812606,0) xs} :=
  ⟨arc24_0, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_0_ok : Path 2143861251406875 (0,1296705963812606,0) arc24_0 := checkedArc24_0.property

private def arc24_1 : List Point := [
  (725636999,1486564902702553,1), (727921080,58065929480906,1), (734832000,1213178902069481,0), (755380080,2084665203555281,1),
  (765450000,1120371055688231,1), (769522799,1920286904790928,1), (770361959,1463246071967353,0), (775889280,1056059637567281,1),
  (788732759,149086967208853,1), (794781720,338166884514806,1), (821719080,454340702124656,0), (830758799,1827479058409678,0),
  (849968759,56279120827603,1), (867743280,777636098423531,1), (882955080,268725009362156,0), (891994799,1734671212028428,1),
  (898361280,684828252042281,0), (903645720,1675631070697931,1), (928979280,592020405661031,1), (953230799,1641863365647178,1),
  (955770959,1301347939946728,0), (959597280,499212559279781,1), (972440759,2014524679471978,1), (974809080,2134162721625281,0),
  (987056280,381950581947281,1), (995499720,1397207531554181,1), (1015305959,1092014686442353,0), (1017674280,289142735566031,0),
  (1026117720,1304399685172931,0), (1078242959,1115732247184228,0), (1078910280,103527042803531,1), (1109528280,10719196422281,0),
  (1139478959,1022924400802978,0), (1153073999,447411651316303,0), (1156148759,1736101140328228,1), (1198524600,1570385990807981,0),
  (1200714959,930116554421728,0), (1259760600,1384770298045481,0), (1275545999,261795958553803,1), (1277259959,1886037372148603,0),
  (1285751999,960948401292553,0), (1285956000,1686498918613856,0), (1320996600,1199154605282981,0), (1322687999,1653619026188803,0),
  (1336781999,168988112172553,1), (1337122080,321316122311531,1), (1338495959,1793229525767353,1), (1383923999,1560811179807553,0)
]

set_option maxRecDepth 4096 in
private def checkedArc24_1 : {xs : List Point // Path 2143861251406875 (724762080,33611798529656,1) xs} :=
  ⟨arc24_1, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_1_ok : Path 2143861251406875 (724762080,33611798529656,1) arc24_1 := checkedArc24_1.property

private def arc24_2 : List Point := [
  (1398017999,76180265791303,0), (1399731959,1700421679386103,1), (1407141720,625871208296681,1), (1423532999,1824061372638178,1),
  (1428976080,42892583167781,1), (1437759720,533063361915431,0), (1441903799,509902267879678,0), (1452245879,961113393019453,0),
  (1459594080,2093945988193406,0), (1460967959,1607613833004853,1), (1468377720,440255515534181,1), (1498995720,347447669152931,0),
  (1503139799,417094421498428,1), (1506395999,1375195487045053,0), (1525933080,463621486762781,1), (1546623720,1870527548098556,0),
  (1550281799,1808917489133428,1), (1567631999,1282387640663803,1), (1568798280,762462752110406,1), (1600913279,1283672219108953,1),
  (1625611799,231478728735928,0), (1628867999,1189579794282553,1), (1630034280,576847059347906,0), (1635953879,682689853875703,1),
  (1660652280,484039212966656,1), (1662149279,1190864372727703,0), (1669095720,1499296162573556,1), (1681342920,1890945274302431,0),
  (1686847799,138670882354678,1), (1690103999,1096771947901303,0), (1691270280,391231366585406,0), (1697189879,589882007494453,1),
  (1721888280,298423520204156,0), (1733989799,1530493949989678,0), (1734828959,1073453117166103,1), (1742578920,1705329581539931,1),
  (1758425879,497074161113203,1), (1773196920,1612521735158681,1), (1795225799,1437686103608428,0), (1861166279,1961169497692078,1),
  (1896206879,1360187132458828,0), (1922402279,1868361651310828,1), (1933356600,1486858929064856,1), (1963974600,1394051082683606,0),
  (1980100080,516212599712156,0), (1983638279,1775553804929578,0), (1990170000,1695779703251981,1), (1994592600,1301243236302356,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_2 : {xs : List Point // Path 2143861251406875 (1383923999,1560811179807553,0) xs} :=
  ⟨arc24_2, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_2_ok : Path 2143861251406875 (1383923999,1560811179807553,0) arc24_2 := checkedArc24_2.property

private def arc24_3 : List Point := [
  (2041336080,330596906949656,0), (2056317959,1658142549367978,0), (2071954080,237789060568406,1), (2102572080,144981214187156,1),
  (2135924759,251175598228228,1), (2178776999,2108672101540678,1), (2189601720,2065424025499181,0), (2197160759,158367751846978,1),
  (2212894080,1988469134210906,0), (2240012999,2015864255159428,1), (2242394280,864551383129781,1), (2263084920,127596193058681,0),
  (2265527999,1619884110599428,1), (2273012280,771743536748531,1), (2293702920,34788346677431,0), (2301261959,1286911163842978,0),
  (2302962959,1403436570966103,1), (2312073720,1694192639974181,0), (2319632759,2116613310491353,1), (2326763999,1527076264218178,0),
  (2334248280,586127843986031,1), (2354938920,1993033905321806,0), (2364866280,493319997604781,1), (2439029999,642308128716928,1),
  (2446792920,1714610366178056,1), (2449235999,1341460571455678,0), (2467606799,27301466697178,0), (2486670959,1125013031822353,0),
  (2528842799,2078354871722803,0), (2608643999,1848515503589428,1), (2623078080,711109077112781,1), (2641925279,1849800082034578,1),
  (2651314799,1892739178960303,1), (2676965879,1248817716801328,1), (2712550799,1799931332579053,0), (2727859799,704798745280303,0),
  (2745209999,178268896810678,0), (2776168080,247069845206531,1), (2794636080,225120052967156,0), (2806445999,85461050429428,0),
  (2806786080,154261998825281,0), (2825254080,132312206585906,0), (2825633279,1571376542890828,0), (2836237799,2003813966534053,0)
]

set_option maxRecDepth 4096 in
private def checkedArc24_3 : {xs : List Point // Path 2143861251406875 (1994592600,1301243236302356,1) xs} :=
  ⟨arc24_3, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_3_ok : Path 2143861251406875 (1994592600,1301243236302356,1) arc24_3 := checkedArc24_3.property

private def arc24_4 : List Point := [
  (2850331799,519183052517803,1), (2885372280,1059447860530406,0), (2886490080,2090557765230281,1), (2897473799,1911006120152803,1),
  (2911567799,426375206136553,0), (2917108080,1997749918849031,0), (2921909879,877586331276328,0), (2936680920,229684824078056,0),
  (2946608280,873832167767906,1), (2947726080,1904942072467781,0), (2958709799,1818198273771553,1), (2967298920,136876977696806,0),
  (2977226280,781024321386656,1), (2978344080,1812134226086531,1), (2983145879,784778484895078,0), (3014586720,41181776094806,0),
  (3020784959,1268349594566728,0), (3026312280,666266682766031,0), (3028534920,2095122536341181,1), (3034039799,240759513374053,1),
  (3038462280,595408628624156,0), (3075822720,1999427334739181,0), (3081181799,1632582581009053,0), (3106440720,1906619488357931,1),
  (3118166280,387843143622281,1), (3137058720,1813811641976681,1), (3142417799,1539774734627803,0), (3148784280,295035297241031,0),
  (3161627759,1912436048452603,0), (3204492959,989926055422978,0), (3225232080,1744369766824031,1), (3265728959,897118209041728,0),
  (3284099759,1726820355690103,0), (3345335759,1634012509308853,1), (3403496999,252515173915678,0), (3421880759,446072075628853,0),
  (3437614080,420016530367781,0), (3536379000,1296705963812606,1)
]

set_option maxRecDepth 4096 in
private def checkedArc24_4 : {xs : List Point // Path 2143861251406875 (2836237799,2003813966534053,0) xs} :=
  ⟨arc24_4, checkPathQM_sound (by decide +kernel)⟩

private lemma arc24_4_ok : Path 2143861251406875 (2836237799,2003813966534053,0) arc24_4 := checkedArc24_4.property

private def cycle24 : Orbit := (2143861251406875, 1296705963812606, (arc24_0 ++ (arc24_1 ++ (arc24_2 ++ (arc24_3 ++ arc24_4)))))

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

private def lifts : List ℕ := [1539699, 1540245, 1546463, 1547513, 1548353, 1548435, 1549095, 1549695, 1557885, 1566413, 1567253, 1568049, 1574769, 1575863, 1576703, 1576785, 1577499, 1584219, 1584345, 1585313, 1586235, 1586949, 1727385, 1727903, 1727985, 1728645, 1728699, 1729245, 1735419, 1735545, 1737353, 1738095, 1744913, 1744995, 1746885, 1755413, 1755735, 1756253, 1756335, 1756995, 1757595, 1763769, 1763895, 1765185, 1765785, 1766445, 1766499, 1767045, 1773263, 1775235, 1775895, 1775949, 1782713, 1783763, 1784603, 1785345, 1925835, 1927095, 1927695, 1933869, 1933995, 1935285, 1935803, 1935885, 1936599, 1943363, 1944735, 1945253, 1945335, 1946595, 1952769, 1952895, 1953863, 1956045, 1963635, 1964153, 1964235, 1965495, 1971669, 1973085, 1973685, 1981163, 1981245, 2124285, 2125545, 2126145, 2134253, 2134335, 2141813, 2142863, 2151345, 2152313, 2152635, 2153235, 2153895, 2153949, 2160669, 2161763, 2162085, 2162603, 2162685, 2163345, 2170119, 2171213, 2171535, 2172053, 2173395, 2179569, 2179613, 2180985, 2181585, 2182245, 2182845]

private def EvenRows (rs : List ℕ) : Prop :=
  ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

private lemma append_rows {xs ys : List ℕ} (hx : EvenRows xs) (hy : EvenRows ys) :
    EvenRows (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

private def batch0 : List ℕ := [1539699, 1540245, 1546463, 1547513, 1548353, 1548435, 1549095, 1549695, 1557885, 1566413, 1567253, 1568049, 1574769, 1575863, 1576703, 1576785]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate0 : checkRows22 cycles batch0 [
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,0,64), (18,0,19), (8,0,88), (16,0,97), (21,0,181), (13,0,5), (5,0,24), (3,0,33), (10,0,115), (9,0,108), (20,0,173), (19,0,182), (12,0,92), (11,0,77), (17,0,49), (22,0,154), (24,0,104), (23,0,1), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,15,1), (7,58,12), (18,38,68), (8,131,215), (16,154,52), (21,224,176), (14,0,11), (5,104,138), (3,12,47), (10,175,61), (9,151,39), (20,18,202), (19,129,90), (12,151,11), (11,47,125), (17,175,220), (22,189,122), (24,48,150), (23,0,2), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,23,16), (7,104,8), (18,85,137), (8,123,8), (16,132,41), (21,89,52), (15,0,8), (6,0,37), (4,0,34), (10,160,54), (9,141,41), (20,141,115), (19,86,56), (12,224,116), (11,204,83), (17,113,174), (22,178,123), (24,27,131), (23,0,3), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,89,99), (18,91,146), (8,125,13), (16,112,13), (21,5,193), (15,23,35), (6,29,62), (4,51,27), (10,157,51), (9,111,218), (20,81,32), (19,156,118), (12,203,98), (11,178,64), (17,120,187), (22,1,165), (24,204,69), (23,0,4), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,77,39), (18,95,158), (8,207,108), (16,90,212), (21,152,107), (15,33,42), (6,7,50), (4,21,58), (10,13,134), (9,162,57), (20,64,19), (19,221,181), (12,140,29), (11,201,88), (17,83,141), (22,28,196), (24,124,217), (23,0,5), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,57,34), (18,101,161), (8,10,134), (16,180,75), (21,169,128), (14,98,120), (5,23,125), (3,103,40), (10,3,126), (9,163,59), (20,152,124), (19,47,5), (12,160,50), (11,99,11), (17,206,31), (22,39,213), (24,73,171), (23,0,6), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,20,31), (7,14,17), (18,50,113), (8,19,143), (16,129,37), (21,177,136), (14,82,109), (5,46,159), (3,120,67), (10,199,102), (9,178,75), (20,129,104), (19,150,110), (12,222,127), (11,72,208), (17,194,19), (22,182,131), (24,153,18), (23,0,7), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,40,55), (18,110,176), (8,149,49), (16,147,56), (21,57,24), (14,51,78), (5,33,145), (3,145,98), (10,140,31), (9,38,143), (20,24,216), (19,131,93), (12,179,82), (11,35,155), (17,30,97), (22,77,37), (24,52,154), (23,0,8), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,38,76), (18,169,81), (8,30,179), (16,173,82), (21,14,212), (14,30,59), (5,124,136), (3,74,87), (10,193,106), (9,51,169), (20,156,130), (19,49,13), (12,184,118), (11,92,33), (17,71,133), (22,143,110), (24,76,173), (23,0,9), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,5,7), (7,51,70), (18,29,179), (8,157,122), (16,103,22), (21,134,103), (15,15,38), (6,43,4), (4,29,59), (10,93,217), (9,94,3), (20,95,58), (19,163,134), (12,21,212), (11,149,108), (17,79,153), (22,224,193), (24,210,78), (23,0,10), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,23,16), (7,41,8), (18,35,194), (8,26,208), (16,84,4), (21,67,37), (15,24,51), (6,24,55), (4,57,32), (10,174,94), (9,148,64), (20,77,38), (19,223,194), (12,189,155), (11,181,137), (17,38,114), (22,24,6), (24,132,221), (23,0,11), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,54,76), (18,13,163), (8,57,25), (16,201,111), (21,205,173), (13,18,26), (5,131,53), (3,75,160), (10,131,48), (9,89,2), (20,11,211), (19,8,202), (12,81,37), (11,194,154), (17,52,123), (22,100,81), (24,8,120), (23,0,12), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,74,34), (18,64,48), (8,114,105), (16,49,179), (21,58,36), (13,10,23), (5,31,21), (3,5,157), (10,150,77), (9,112,42), (20,122,105), (19,41,14), (12,20,13), (11,152,146), (17,212,60), (22,112,109), (24,2,116), (23,0,13), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,32,109), (18,100,96), (8,171,165), (16,98,32), (21,213,187), (15,47,9), (6,13,11), (4,15,13), (10,60,195), (9,193,120), (20,101,69), (19,164,139), (12,47,43), (11,138,134), (17,179,18), (22,101,99), (24,212,81), (23,0,14), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,11,10), (7,20,49), (18,105,107), (8,41,43), (16,77,12), (21,130,102), (15,54,16), (6,59,60), (4,44,45), (10,139,74), (9,34,176), (20,88,51), (19,1,199), (12,213,215), (11,169,171), (17,137,216), (22,125,126), (24,134,222), (23,0,15), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,6,13), (7,2,45), (18,111,112), (8,65,67), (16,162,89), (21,153,120), (14,17,66), (5,155,157), (3,1,3), (10,135,64), (9,36,177), (20,169,145), (19,57,21), (12,3,6), (11,73,74), (17,24,109), (22,136,137), (24,79,177), (23,0,16), (0,0,0)]
] = true := by decide +kernel

private theorem rows0 : EvenRows batch0 :=
  checkRows22_sound cycles_valid certificate0

private def batch1 : List ℕ := [1577499, 1584219, 1584345, 1585313, 1586235, 1586949, 1727385, 1727903, 1727985, 1728645, 1728699, 1729245, 1735419, 1735545, 1737353, 1738095]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate1 : checkRows22 cycles batch1 [
  [(0,0,0), (0,0,1), (1,8,9), (2,18,19), (7,35,4), (18,80,84), (8,75,78), (16,194,116), (21,45,18), (13,29,14), (5,58,69), (3,39,49), (10,100,18), (9,189,119), (20,17,222), (19,9,208), (12,109,111), (11,184,188), (17,146,221), (22,216,219), (24,11,128), (23,0,17), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,54,76), (18,129,163), (8,133,159), (16,44,187), (21,123,100), (13,25,8), (5,137,28), (3,139,37), (10,120,55), (9,214,150), (20,125,113), (19,43,16), (12,45,84), (11,141,179), (17,76,160), (22,3,14), (24,6,122), (23,0,18), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,7,55), (18,167,11), (8,204,15), (16,209,133), (21,161,138), (14,10,77), (5,68,135), (3,80,142), (10,8,176), (9,113,52), (20,46,22), (19,137,111), (12,128,148), (11,68,95), (17,154,2), (22,177,195), (24,219,89), (23,0,19), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,13,39), (18,168,20), (8,186,218), (16,88,38), (21,51,32), (15,10,44), (6,53,16), (4,4,33), (10,16,177), (9,78,10), (20,106,87), (19,167,145), (12,83,114), (11,126,166), (17,36,122), (22,217,5), (24,214,85), (23,0,20), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,27,7), (7,92,82), (18,182,28), (8,82,118), (16,155,99), (21,3,206), (14,68,15), (5,93,4), (3,137,57), (10,103,35), (9,133,71), (20,177,155), (19,59,27), (12,32,66), (11,66,97), (17,124,208), (22,27,51), (24,80,179), (23,0,21), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,6,13), (7,15,45), (18,147,2), (8,87,130), (16,186,120), (21,106,91), (13,13,28), (5,2,84), (3,2,99), (10,67,213), (9,73,9), (20,21,6), (19,12,214), (12,131,171), (11,173,214), (17,10,98), (22,93,113), (24,17,133), (23,0,22), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,10,99), (18,170,120), (8,205,96), (16,62,163), (21,29,63), (14,64,49), (5,114,22), (3,112,30), (10,107,206), (9,53,155), (20,146,184), (19,94,135), (12,4,126), (11,199,75), (17,92,28), (22,214,44), (24,206,113), (23,0,23), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,17,13), (7,56,27), (18,27,177), (8,95,203), (16,210,93), (21,108,154), (15,1,56), (6,40,2), (4,35,3), (10,52,158), (9,121,6), (20,159,207), (19,30,74), (12,172,55), (11,17,115), (17,37,214), (22,92,151), (24,156,57), (23,0,24), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,12,16), (7,33,24), (18,31,185), (8,119,3), (16,73,183), (21,129,170), (14,45,23), (5,98,12), (3,138,66), (10,39,151), (9,122,8), (20,43,93), (19,81,108), (12,192,79), (11,143,41), (17,166,107), (22,102,159), (24,115,9), (23,0,25), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,23,16), (7,104,8), (18,180,137), (8,127,14), (16,35,130), (21,137,182), (14,29,6), (5,127,40), (3,153,77), (10,2,125), (9,136,26), (20,16,59), (19,187,3), (12,22,144), (11,109,13), (17,152,96), (22,30,82), (24,183,92), (23,0,26), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,69,95), (18,3,152), (8,129,20), (16,100,218), (21,30,65), (13,1,31), (5,3,92), (3,6,101), (10,214,118), (9,62,170), (20,117,143), (19,42,80), (12,56,175), (11,27,130), (17,48,219), (22,169,8), (24,43,178), (23,0,27), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,6,13), (7,15,45), (18,42,2), (8,31,148), (16,54,149), (21,25,60), (14,1,108), (5,108,30), (3,16,104), (10,168,63), (9,207,99), (20,133,165), (19,169,205), (12,208,105), (11,69,196), (17,218,169), (22,147,204), (24,94,223), (23,0,28), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,86,55), (18,49,32), (8,183,97), (16,157,63), (21,105,150), (13,32,27), (5,71,43), (3,107,92), (10,17,141), (9,83,198), (20,1,33), (19,75,102), (12,2,145), (11,222,121), (17,210,159), (22,180,35), (24,40,176), (23,0,29), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,42,34), (18,90,79), (8,42,176), (16,110,19), (21,144,190), (14,40,27), (5,10,150), (3,51,31), (10,146,46), (9,197,102), (20,136,175), (19,171,210), (12,77,214), (11,133,59), (17,55,1), (22,142,223), (24,21,157), (23,0,30), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,5,7), (7,36,70), (18,97,94), (8,116,36), (16,202,101), (21,189,6), (15,34,28), (6,9,5), (4,22,18), (10,6,137), (9,1,123), (20,166,219), (19,33,77), (12,198,123), (11,8,144), (17,136,84), (22,200,63), (24,159,61), (23,0,31), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,11,10), (7,83,49), (18,56,55), (8,145,72), (16,31,134), (21,215,28), (14,84,67), (5,52,50), (3,126,122), (10,192,104), (9,17,139), (20,20,70), (19,190,10), (12,48,204), (11,100,38), (17,11,195), (22,135,220), (24,186,96), (23,0,32), (0,0,0)]
] = true := by decide +kernel

private theorem rows1 : EvenRows batch1 :=
  checkRows22_sound cycles_valid certificate1

private def batch2 : List ℕ := [1744913, 1744995, 1746885, 1755413, 1755735, 1756253, 1756335, 1756995, 1757595, 1763769, 1763895, 1765185, 1765785, 1766445, 1766499, 1767045]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate2 : checkRows22 cycles batch2 [
  [(0,0,0), (0,0,1), (1,7,9), (2,2,22), (7,44,79), (18,156,191), (8,38,206), (16,26,143), (21,198,15), (15,31,29), (6,45,63), (4,48,8), (10,122,26), (9,84,215), (20,42,100), (19,121,170), (12,86,26), (11,4,172), (17,23,211), (22,23,107), (24,66,205), (23,0,33), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,21,76), (18,160,196), (8,64,9), (16,105,24), (21,222,34), (14,95,93), (5,109,1), (3,18,73), (10,117,15), (9,86,216), (20,140,186), (19,173,219), (12,107,44), (11,123,78), (17,151,104), (22,34,115), (24,23,164), (23,0,34), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,21,4), (7,107,106), (18,173,21), (8,153,110), (16,64,198), (21,47,88), (14,31,33), (5,130,29), (3,78,146), (10,187,109), (9,110,18), (20,62,111), (19,83,125), (12,10,200), (11,119,82), (17,121,77), (22,94,184), (24,119,24), (23,0,35), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,10,99), (18,30,120), (8,60,48), (16,213,125), (21,172,2), (15,17,21), (6,46,36), (4,30,19), (10,83,219), (9,149,72), (20,199,25), (19,201,26), (12,88,70), (11,189,176), (17,130,95), (22,167,62), (24,16,161), (23,0,36), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,65,109), (18,183,75), (8,39,32), (16,50,182), (21,11,55), (14,112,122), (5,78,49), (3,17,155), (10,218,148), (9,134,58), (20,160,221), (19,98,152), (12,90,78), (11,167,151), (17,143,106), (22,86,190), (24,213,130), (23,0,37), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,110,39), (18,36,133), (8,152,144), (16,188,109), (21,97,148), (15,25,32), (6,26,18), (4,62,52), (10,167,95), (9,205,128), (20,180,10), (19,39,88), (12,16,8), (11,215,206), (17,99,56), (22,192,78), (24,166,71), (23,0,38), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,87,34), (18,44,136), (8,164,161), (16,61,203), (21,109,165), (14,86,97), (5,56,39), (3,42,29), (10,162,85), (9,206,131), (20,68,118), (19,85,133), (12,35,28), (11,110,104), (17,217,185), (22,208,88), (24,121,29), (23,0,39), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,20,31), (7,48,17), (18,195,86), (8,173,166), (16,18,148), (21,113,174), (14,65,83), (5,97,80), (3,64,44), (10,133,62), (9,220,142), (20,30,96), (19,195,19), (12,110,104), (11,86,80), (17,204,168), (22,128,19), (24,191,110), (23,0,40), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,73,55), (18,59,149), (8,83,80), (16,34,169), (21,10,53), (14,47,52), (5,74,64), (3,83,76), (10,73,205), (9,77,219), (20,148,201), (19,175,224), (12,59,54), (11,49,46), (17,41,4), (22,29,134), (24,101,4), (23,0,41), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,31,64), (18,66,188), (8,11,34), (16,135,76), (21,90,145), (13,11,19), (5,35,86), (3,11,63), (10,144,78), (9,166,105), (20,12,72), (19,79,127), (12,87,108), (11,190,211), (17,29,224), (22,68,183), (24,46,187), (23,0,42), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,6,13), (7,96,45), (18,99,24), (8,92,115), (16,94,40), (21,119,183), (14,80,104), (5,141,20), (3,115,156), (10,49,191), (9,69,221), (20,150,213), (19,177,4), (12,150,173), (11,105,124), (17,111,73), (22,26,149), (24,28,170), (23,0,43), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,46,39), (18,57,189), (8,61,84), (16,45,190), (21,73,124), (14,46,61), (5,15,65), (3,149,34), (10,184,128), (9,16,168), (20,167,5), (19,100,158), (12,115,137), (11,153,187), (17,9,205), (22,197,96), (24,216,135), (23,0,44), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,72,76), (18,115,54), (8,185,210), (16,59,211), (21,192,13), (14,18,41), (5,161,48), (3,7,70), (10,129,66), (9,92,24), (20,75,123), (19,87,138), (12,64,97), (11,101,129), (17,81,44), (22,90,225), (24,127,32), (23,0,45), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,8,25), (7,28,59), (18,71,5), (8,189,219), (16,11,156), (21,194,19), (14,4,26), (5,25,94), (3,26,91), (10,101,32), (9,106,43), (20,39,103), (19,196,25), (12,132,161), (11,76,102), (17,70,32), (22,20,146), (24,194,114), (23,0,46), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,105,34), (18,83,22), (8,192,1), (16,80,21), (21,74,126), (13,30,36), (5,67,139), (3,43,105), (10,92,21), (9,28,182), (20,132,183), (19,58,95), (12,162,187), (11,218,19), (17,202,170), (22,162,66), (24,51,195), (23,0,47), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,52,95), (18,125,72), (8,99,137), (16,30,175), (21,72,122), (14,100,123), (5,11,79), (3,53,121), (10,30,183), (9,173,114), (20,153,214), (19,178,6), (12,89,122), (11,36,65), (17,139,110), (22,132,48), (24,105,10), (23,0,48), (0,0,0)]
] = true := by decide +kernel

private theorem rows2 : EvenRows batch2 :=
  checkRows22_sound cycles_valid certificate2

private def batch3 : List ℕ := [1773263, 1775235, 1775895, 1775949, 1782713, 1783763, 1784603, 1785345, 1925835, 1927095, 1927695, 1933869, 1933995, 1935285, 1935803, 1935885]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate3 : checkRows22 cycles batch3 [
  [(0,0,0), (0,0,1), (1,2,9), (2,32,4), (7,98,88), (18,165,141), (8,89,147), (16,9,164), (21,180,12), (15,53,2), (6,32,12), (4,12,56), (10,11,179), (9,167,115), (20,67,120), (19,130,184), (12,157,211), (11,197,25), (17,80,51), (22,119,50), (24,74,218), (23,0,49), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,18,19), (7,50,4), (18,186,166), (8,200,45), (16,55,219), (21,31,84), (14,69,110), (5,99,62), (3,140,110), (10,97,40), (9,190,138), (20,86,128), (19,89,144), (12,94,152), (11,94,162), (17,182,147), (22,199,117), (24,129,35), (23,0,50), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,10,99), (18,135,120), (8,205,54), (16,3,163), (21,38,92), (14,56,92), (5,129,105), (3,154,134), (10,71,4), (9,203,154), (20,47,112), (19,198,31), (12,156,219), (11,67,127), (17,165,134), (22,124,59), (24,198,118), (23,0,51), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,84,76), (18,151,138), (8,211,58), (16,71,29), (21,147,209), (13,15,21), (5,5,146), (3,9,152), (10,59,216), (9,126,81), (20,138,197), (19,60,99), (12,186,18), (11,205,44), (17,66,33), (22,55,187), (24,53,203), (23,0,52), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,20,31), (7,80,17), (18,34,62), (8,107,193), (16,2,170), (21,22,79), (15,14,37), (6,3,17), (4,2,11), (10,200,164), (9,56,4), (20,74,126), (19,132,192), (12,183,39), (11,186,51), (17,181,155), (22,12,168), (24,77,220), (23,0,53), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,65,109), (18,43,75), (8,111,199), (16,192,142), (21,155,223), (15,39,61), (6,33,48), (4,54,6), (10,196,161), (9,14,191), (20,223,56), (19,207,51), (12,163,23), (11,150,28), (17,189,167), (22,56,211), (24,25,172), (23,0,54), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,11,10), (7,53,49), (18,53,82), (8,198,76), (16,167,124), (21,78,139), (15,49,3), (6,10,34), (4,23,41), (10,72,22), (9,74,35), (20,203,37), (19,50,96), (12,101,195), (11,183,55), (17,149,127), (22,75,15), (24,169,83), (23,0,55), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,17,13), (7,102,27), (18,7,33), (8,4,103), (16,220,168), (21,99,166), (14,115,39), (5,54,117), (3,128,10), (10,28,203), (9,87,50), (20,54,119), (19,200,40), (12,181,51), (11,60,159), (17,22,3), (22,16,172), (24,202,126), (23,0,56), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,8,25), (7,61,59), (18,45,172), (8,135,79), (16,150,67), (21,121,23), (14,2,79), (5,44,101), (3,85,132), (10,70,188), (9,208,118), (20,50,158), (19,140,34), (12,95,33), (11,223,163), (17,6,74), (22,54,18), (24,13,188), (23,0,57), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,9), (2,2,22), (7,44,79), (18,60,191), (8,46,214), (16,122,48), (21,17,132), (14,85,42), (5,59,123), (3,129,15), (10,185,105), (9,79,204), (20,137,29), (19,7,122), (12,113,60), (11,132,87), (17,68,132), (22,87,67), (24,225,174), (23,0,58), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,18,19), (7,67,4), (18,118,58), (8,167,128), (16,137,60), (21,116,20), (14,54,13), (5,42,111), (3,150,48), (10,130,37), (9,146,61), (20,26,147), (19,209,97), (12,63,12), (11,89,52), (17,138,207), (22,212,179), (24,141,82), (23,0,59), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,15,1), (7,26,12), (18,123,88), (8,102,81), (16,51,176), (21,219,104), (13,17,3), (5,14,128), (3,82,32), (10,197,123), (9,21,158), (20,121,15), (19,103,11), (12,91,61), (11,15,219), (17,126,201), (22,25,10), (24,84,34), (23,0,60), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,21,4), (7,90,106), (18,162,134), (8,182,160), (16,221,126), (21,21,142), (14,96,58), (5,115,55), (3,21,133), (10,108,19), (9,140,63), (20,34,154), (19,211,101), (12,158,133), (11,160,131), (17,203,39), (22,206,188), (24,59,1), (23,0,61), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,43,99), (18,116,89), (8,151,132), (16,145,69), (21,200,93), (14,53,24), (5,149,113), (3,54,8), (10,27,171), (9,93,7), (20,60,171), (19,142,44), (12,124,103), (11,212,191), (17,103,180), (22,156,145), (24,19,192), (23,0,62), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,17,13), (7,85,27), (18,171,150), (8,35,16), (16,81,8), (21,61,191), (15,59,43), (6,52,41), (4,9,60), (10,189,119), (9,157,82), (20,82,194), (19,76,197), (12,46,31), (11,26,12), (17,50,125), (22,43,36), (24,196,149), (23,0,63), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,12,16), (7,66,24), (18,175,153), (8,55,37), (16,165,87), (21,77,208), (14,32,121), (5,134,100), (3,79,41), (10,181,113), (9,159,85), (20,164,80), (19,115,18), (12,69,52), (11,156,136), (17,178,14), (22,57,47), (24,155,103), (23,0,64), (0,0,0)]
] = true := by decide +kernel

private theorem rows3 : EvenRows batch3 :=
  checkRows22_sound cycles_valid certificate3

private def batch4 : List ℕ := [1936599, 1943363, 1944735, 1945253, 1945335, 1946595, 1952769, 1952895, 1953863, 1956045, 1963635, 1964153, 1964235, 1965495, 1971669, 1973085]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate4 : checkRows22 cycles batch4 [
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,100,95), (18,143,124), (8,68,52), (16,199,113), (21,201,95), (13,33,24), (5,38,13), (3,108,81), (10,149,76), (9,103,25), (20,14,135), (19,84,204), (12,168,149), (11,37,24), (17,65,135), (22,116,111), (24,90,36), (23,0,65), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,93,39), (18,26,41), (8,177,187), (16,115,58), (21,70,203), (15,57,46), (6,19,30), (4,39,47), (10,81,1), (9,23,172), (20,157,76), (19,166,73), (12,166,176), (11,21,30), (17,177,21), (22,80,83), (24,112,55), (23,0,66), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,17,13), (7,22,27), (18,187,12), (8,162,178), (16,140,78), (21,43,168), (14,113,90), (5,87,122), (3,20,59), (10,211,152), (9,192,124), (20,65,182), (19,143,52), (12,143,159), (11,200,220), (17,198,42), (22,49,58), (24,22,199), (23,0,67), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,5,7), (7,68,70), (18,39,73), (8,53,73), (16,74,16), (21,125,35), (15,26,13), (6,27,44), (4,63,14), (10,163,96), (9,48,194), (20,89,205), (19,78,203), (12,80,100), (11,18,34), (17,144,222), (22,152,160), (24,200,152), (23,0,68), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,47,64), (18,47,76), (8,74,86), (16,159,92), (21,149,50), (14,87,60), (5,63,110), (3,46,90), (10,155,87), (9,49,196), (20,174,92), (19,119,23), (12,102,119), (11,145,170), (17,35,118), (22,161,164), (24,158,109), (23,0,69), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,27,7), (7,29,82), (18,63,87), (8,202,6), (16,127,68), (21,40,167), (14,48,25), (5,83,133), (3,88,136), (10,65,208), (9,132,66), (20,44,163), (19,212,109), (12,120,141), (11,70,91), (17,101,186), (22,202,221), (24,145,87), (23,0,70), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,100,95), (18,70,124), (8,142,181), (16,39,191), (21,117,33), (13,12,4), (5,41,148), (3,14,116), (10,138,79), (9,5,165), (20,127,31), (19,107,20), (12,139,185), (11,224,42), (17,85,176), (22,17,46), (24,86,37), (23,0,71), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,54,76), (18,102,163), (8,216,40), (16,204,136), (21,158,68), (14,81,63), (5,147,85), (3,119,62), (10,36,194), (9,125,68), (20,49,172), (19,215,114), (12,207,24), (11,135,193), (17,162,12), (22,198,4), (24,63,15), (23,0,72), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,8,25), (7,61,59), (18,104,172), (8,196,28), (16,85,43), (21,49,185), (15,48,40), (6,20,61), (4,16,61), (10,43,198), (9,91,37), (20,107,8), (19,17,147), (12,169,216), (11,209,31), (17,46,131), (22,7,31), (24,58,5), (23,0,73), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,15,1), (7,11,12), (18,128,8), (8,220,63), (16,121,70), (21,101,16), (14,102,91), (5,16,143), (3,56,13), (10,23,186), (9,12,180), (20,52,178), (19,218,117), (12,142,202), (11,61,114), (17,193,45), (22,84,114), (24,147,93), (23,0,74), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,97,109), (18,126,37), (8,197,66), (16,128,86), (21,186,86), (14,101,99), (5,120,144), (3,118,141), (10,153,110), (9,174,130), (20,84,209), (19,146,65), (12,194,49), (11,180,43), (17,158,13), (22,40,76), (24,26,211), (23,0,75), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,30,39), (18,184,98), (8,85,168), (16,65,25), (21,44,184), (15,19,18), (6,42,51), (4,36,46), (10,98,53), (9,30,200), (20,102,3), (19,82,217), (12,130,217), (11,2,79), (17,108,199), (22,140,185), (24,207,163), (23,0,76), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,9,34), (18,190,103), (8,106,188), (16,144,104), (21,62,202), (14,72,70), (5,103,132), (3,143,4), (10,89,41), (9,32,202), (20,188,110), (19,123,36), (12,147,7), (11,120,3), (17,223,87), (22,155,191), (24,165,117), (23,0,77), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,103,55), (18,199,122), (8,21,113), (16,117,79), (21,178,85), (14,36,38), (5,116,153), (3,22,68), (10,207,169), (9,116,76), (20,63,191), (19,220,126), (12,170,30), (11,56,142), (17,58,150), (22,194,22), (24,148,97), (23,0,78), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,63,64), (18,6,157), (8,169,70), (16,23,205), (21,41,179), (13,6,9), (5,81,7), (3,113,38), (10,75,29), (9,211,175), (20,139,57), (19,113,32), (12,188,85), (11,202,85), (17,40,140), (22,13,71), (24,91,45), (23,0,79), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,77,39), (18,198,158), (8,213,117), (16,123,91), (21,26,159), (14,35,44), (5,45,154), (3,89,24), (10,121,86), (9,60,22), (20,90,220), (19,149,72), (12,218,117), (11,168,62), (17,17,117), (22,144,207), (24,30,215), (23,0,80), (0,0,0)]
] = true := by decide +kernel

private theorem rows4 : EvenRows batch4 :=
  checkRows22_sound cycles_valid certificate4

private def batch5 : List ℕ := [1973685, 1981163, 1981245, 2124285, 2125545, 2126145, 2134253, 2134335, 2141813, 2142863, 2151345, 2152313, 2152635, 2153235, 2153895, 2153949]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate5 : checkRows22 cycles batch5 [
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,101,76), (18,65,23), (8,126,24), (16,139,108), (21,127,46), (14,5,16), (5,32,142), (3,109,58), (10,57,12), (9,129,97), (20,196,116), (19,128,48), (12,177,68), (11,112,22), (17,94,191), (22,42,97), (24,167,125), (23,0,81), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,32,4), (7,18,88), (18,108,109), (8,29,174), (16,96,72), (21,115,42), (15,45,55), (6,47,49), (4,49,50), (10,166,143), (9,212,185), (20,187,114), (19,174,91), (12,34,190), (11,207,117), (17,93,196), (22,73,150), (24,123,75), (23,0,82), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,27,7), (7,108,82), (18,114,117), (8,50,195), (16,184,158), (21,141,56), (14,3,20), (5,118,119), (3,23,27), (10,159,136), (9,213,186), (20,73,210), (19,222,136), (12,58,210), (11,106,45), (17,215,86), (22,79,158), (24,72,31), (23,0,83), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,20,31), (7,1,17), (18,119,25), (8,51,59), (16,47,185), (21,9,211), (14,55,117), (5,156,9), (3,60,72), (10,20,173), (9,147,80), (20,162,142), (19,180,154), (12,178,182), (11,16,23), (17,156,115), (22,106,2), (24,56,41), (23,0,84), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,93,39), (18,130,41), (8,184,194), (16,15,152), (21,111,96), (14,14,71), (5,6,27), (3,100,123), (10,154,84), (9,15,164), (20,35,13), (19,55,22), (12,193,205), (11,157,177), (17,213,184), (22,153,53), (24,39,33), (23,0,85), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,6,76), (18,192,106), (8,90,104), (16,33,172), (21,8,210), (14,114,50), (5,151,18), (3,124,151), (10,90,9), (9,90,19), (20,149,131), (19,24,2), (12,146,165), (11,107,118), (17,54,16), (22,52,163), (24,175,168), (23,0,86), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,25,99), (18,46,9), (8,172,217), (16,177,118), (21,163,143), (15,27,60), (6,31,1), (4,1,37), (10,156,99), (9,104,46), (20,192,168), (19,106,92), (12,135,180), (11,48,84), (17,200,173), (22,98,11), (24,3,224), (23,0,87), (0,0,0)],
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,5,95), (18,52,15), (8,191,17), (16,57,215), (21,188,160), (14,88,34), (5,72,8), (3,50,147), (10,147,91), (9,107,47), (20,79,53), (19,161,141), (12,153,201), (11,185,7), (17,91,62), (22,108,21), (24,190,180), (23,0,88), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,32,109), (18,100,96), (8,98,165), (16,5,166), (21,175,157), (15,20,62), (6,57,56), (4,28,26), (10,38,202), (9,181,135), (20,71,48), (19,206,188), (12,14,93), (11,40,98), (17,90,67), (22,139,70), (24,151,146), (23,0,89), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,32,4), (7,18,88), (18,108,109), (8,100,174), (16,197,141), (21,80,69), (15,50,22), (6,22,25), (4,17,20), (10,34,201), (9,144,98), (20,218,198), (19,64,46), (12,221,73), (11,14,81), (17,102,75), (22,175,105), (24,99,88), (23,0,90), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,9,31), (7,105,34), (18,174,22), (8,141,22), (16,83,53), (21,39,27), (14,12,107), (5,89,160), (3,95,158), (10,212,178), (9,67,29), (20,161,151), (19,28,15), (12,62,174), (11,164,50), (17,78,59), (22,41,203), (24,111,100), (23,0,91), (0,0,0)],
  [(0,0,0), (0,0,1), (1,4,9), (2,20,31), (7,1,17), (18,178,25), (8,120,5), (16,189,146), (21,151,135), (15,11,58), (6,58,28), (4,5,38), (10,215,180), (9,31,210), (20,2,212), (19,69,54), (12,17,134), (11,6,103), (17,197,183), (22,69,9), (24,102,95), (23,0,92), (0,0,0)],
  [(0,0,0), (0,0,1), (1,11,9), (2,17,13), (7,56,27), (18,131,177), (8,101,209), (16,28,206), (21,220,204), (14,103,62), (5,126,37), (3,125,36), (10,145,114), (9,13,195), (20,185,170), (19,185,176), (12,19,138), (11,213,90), (17,209,190), (22,218,157), (24,62,54), (23,0,93), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,78,64), (18,193,40), (8,7,124), (16,46,7), (21,94,81), (14,73,43), (5,107,26), (3,148,71), (10,82,45), (9,88,55), (20,94,78), (19,165,151), (12,206,99), (11,158,54), (17,47,26), (22,103,61), (24,197,189), (23,0,94), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,11,10), (7,37,49), (18,139,197), (8,12,136), (16,217,171), (21,98,87), (14,57,28), (5,140,61), (3,159,96), (10,56,7), (9,101,65), (20,61,40), (19,62,45), (12,36,164), (11,122,29), (17,34,15), (22,38,201), (24,44,38), (23,0,95), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,12,16), (7,3,24), (18,155,17), (8,18,138), (16,66,36), (21,221,207), (13,16,37), (5,17,112), (3,19,106), (10,42,220), (9,27,209), (20,144,134), (19,124,105), (12,71,191), (11,39,148), (17,172,148), (22,170,118), (24,143,137), (23,0,96), (0,0,0)]
] = true := by decide +kernel

private theorem rows5 : EvenRows batch5 :=
  checkRows22_sound cycles_valid certificate5

private def batch6 : List ℕ := [2160669, 2161763, 2162085, 2162603, 2162685, 2163345, 2170119, 2171213, 2171535, 2172053, 2173395, 2179569, 2179613, 2180985, 2181585, 2182245]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate6 : checkRows22 cycles batch6 [
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,19,95), (18,10,93), (8,77,212), (16,119,95), (21,71,64), (13,7,34), (5,88,66), (3,117,102), (10,68,33), (9,54,20), (20,27,23), (19,155,148), (12,15,167), (11,9,139), (17,100,82), (22,186,148), (24,139,136), (23,0,97), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,8,25), (7,91,59), (18,51,144), (8,139,62), (16,181,153), (21,1,218), (15,41,30), (6,38,35), (4,55,53), (10,182,165), (9,127,109), (20,4,224), (19,70,61), (12,40,196), (11,221,128), (17,63,43), (22,171,130), (24,107,98), (23,0,98), (0,0,0)],
  [(0,0,0), (0,0,1), (1,1,9), (2,5,7), (7,36,70), (18,1,94), (8,121,44), (16,20,214), (21,54,48), (14,37,8), (5,51,47), (3,94,84), (10,116,88), (9,117,95), (20,193,181), (19,186,179), (12,42,199), (11,203,111), (17,72,61), (22,95,64), (24,65,60), (23,0,99), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,81,109), (18,61,154), (8,2,154), (16,160,131), (21,146,133), (15,52,36), (6,15,14), (4,25,24), (10,58,25), (9,187,160), (20,215,204), (19,116,104), (12,209,136), (11,20,165), (17,20,8), (22,205,166), (24,14,7), (23,0,100), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,21,4), (7,60,106), (18,67,159), (8,27,170), (16,42,14), (21,164,156), (14,7,111), (5,36,34), (3,114,111), (10,50,14), (9,188,161), (20,99,91), (19,168,157), (12,1,154), (11,147,71), (17,142,129), (22,222,174), (24,201,193), (23,0,101), (0,0,0)],
  [(0,0,0), (0,0,1), (1,2,9), (2,32,4), (7,18,88), (18,14,109), (8,33,180), (16,208,178), (21,171,162), (14,116,94), (5,70,77), (3,131,135), (10,10,209), (9,199,179), (20,66,55), (19,63,53), (12,65,220), (11,113,53), (17,128,119), (22,138,104), (24,47,42), (23,0,102), (0,0,0)],
  [(0,0,0), (0,0,1), (1,10,9), (2,12,16), (7,3,24), (18,78,17), (8,91,47), (16,114,102), (21,140,131), (13,22,20), (5,19,82), (3,86,144), (10,24,5), (9,152,137), (20,36,28), (19,159,153), (12,38,223), (11,1,174), (17,192,188), (22,74,60), (24,140,138), (23,0,103), (0,0,0)],
  [(0,0,0), (0,0,1), (1,8,9), (2,29,19), (7,75,99), (18,121,69), (8,155,112), (16,174,161), (21,66,59), (15,4,63), (6,6,39), (4,43,7), (10,157,142), (9,11,218), (20,9,7), (19,71,67), (12,72,25), (11,210,161), (17,157,145), (22,65,45), (24,108,106), (23,0,104), (0,0,0)],
  [(0,0,0), (0,0,1), (1,3,9), (2,26,1), (7,16,109), (18,74,18), (8,140,93), (16,17,222), (21,118,112), (14,89,74), (5,158,60), (3,61,130), (10,80,69), (9,217,201), (20,200,195), (19,189,183), (12,76,27), (11,192,140), (17,171,161), (22,209,181), (24,67,64), (23,0,105), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,62,39), (18,127,77), (8,23,201), (16,151,138), (21,225,217), (15,12,5), (6,54,21), (4,10,42), (10,13,221), (9,70,57), (20,225,217), (19,120,112), (12,5,197), (11,10,195), (17,116,112), (22,89,72), (24,20,12), (23,0,106), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,3,28), (7,23,55), (18,142,92), (8,175,146), (16,1,207), (21,114,110), (14,22,9), (5,152,75), (3,127,45), (10,140,132), (9,156,143), (20,179,176), (19,35,29), (12,41,9), (11,63,32), (17,69,64), (22,141,120), (24,182,181), (23,0,107), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,0,10), (7,94,64), (18,145,132), (8,109,94), (16,107,106), (21,216,214), (13,2,35), (5,121,95), (3,55,28), (10,210,204), (9,40,33), (20,45,41), (19,162,160), (12,67,57), (11,216,198), (17,57,53), (22,176,173), (24,144,142), (23,0,108), (0,0,0)],
  [(0,0,0), (0,0,1), (1,0,9), (2,11,10), (7,71,49), (18,181,164), (8,163,158), (16,200,196), (21,7,4), (15,7,6), (6,23,8), (4,40,31), (10,127,124), (9,153,145), (20,98,97), (19,216,213), (12,129,112), (11,5,217), (17,7,5), (22,127,121), (24,162,160), (23,0,109), (0,0,0)],
  [(0,0,0), (0,0,1), (1,5,9), (2,14,28), (7,110,39), (18,140,133), (8,156,150), (16,10,6), (21,199,197), (14,21,19), (5,96,76), (3,25,161), (10,47,44), (9,100,96), (20,208,206), (19,193,191), (12,106,96), (11,182,175), (17,27,25), (22,91,85), (24,70,68), (23,0,110), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,30,25), (7,21,76), (18,4,196), (8,64,56), (16,27,24), (21,76,75), (14,119,118), (5,73,57), (3,52,35), (10,193,190), (9,171,169), (20,109,108), (19,173,172), (12,53,44), (11,123,116), (17,105,104), (22,215,210), (24,209,208), (23,0,111), (0,0,0)],
  [(0,0,0), (0,0,1), (1,6,9), (2,8,25), (7,91,59), (18,148,144), (8,71,69), (16,195,193), (21,83,82), (14,106,105), (5,106,102), (3,69,65), (10,172,170), (9,184,183), (20,85,83), (19,68,66), (12,125,121), (11,96,93), (17,89,88), (22,133,129), (24,50,49), (23,0,112), (0,0,0)]
] = true := by decide +kernel

private theorem rows6 : EvenRows batch6 :=
  checkRows22_sound cycles_valid certificate6

private def batch7 : List ℕ := [2182845]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate7 : checkRows22 cycles batch7 [
  [(0,0,0), (0,0,1), (1,7,9), (2,24,22), (7,5,95), (18,16,15), (8,191,190), (16,216,215), (21,196,195), (14,76,75), (5,91,90), (3,97,93), (10,112,111), (9,45,44), (20,190,189), (19,38,37), (12,75,74), (11,58,57), (17,164,163), (22,33,32), (24,185,184), (23,0,113), (0,0,0)]
] = true := by decide +kernel

private theorem rows7 : EvenRows batch7 :=
  checkRows22_sound cycles_valid certificate7

set_option maxRecDepth 4096 in
private theorem allRows : EvenRows lifts :=
  (append_rows (append_rows (append_rows rows0 rows1) (append_rows rows2 rows3)) (append_rows (append_rows rows4 rows5) (append_rows rows6 rows7)))

end PascalColumnTwentyTwo

open PascalColumnTwentyTwo

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := allRows
