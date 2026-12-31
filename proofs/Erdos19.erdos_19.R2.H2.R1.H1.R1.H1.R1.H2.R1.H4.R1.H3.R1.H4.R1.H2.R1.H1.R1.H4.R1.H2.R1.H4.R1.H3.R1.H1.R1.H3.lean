import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

/-! The verified C_5 high certificate (1 orbit), cut into 25 parts so that the check fits in 16 GB. -/

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi State.aMask State.aNbr State.acCnt State.cap8 State.aEdges
  CycCache PackedStream addAEdge checkDualDC checkOrbits checkStream computeDualWP computeMaxDP ctz12 foldValidFast get12 get3 get7 getAEdge getWParams hasCycEdge hasDupW initReqInfo mkBase mkCycCache mkMustD9 okPairFast or12 or7 orMaskRYes pdMax popc12 popc7 runBranchAC runBranchAW runBranchE runStep sameW set3 setRNoSameW setRdHi setRdLo sigToU sumCAndD9 sumCap sumRdUy tvExtract unpackChunk unpackStream orbits5Hi orbits5Hi_0
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
open E19CycCert

/- Each long certificate stream is cut into subtree streams. A cut state is a leaf of the stream above it (token 24).
   Every part has its own kernel check, because Lean frees the memory only between checks.
   `run_sub` puts the parts together again: it gives one stream for the start state. -/
private lemma and_fffff_eq_mod (x : Nat) : x &&& 0xfffff = x % 1048576 := by
  have h : (0xfffff : Nat) = 2 ^ 20 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private lemma pack_extract_lo {t w : Nat} (ht : t < 1048576) :
    (t + (w <<< 20)) &&& 0xfffff = t := by
  rw [and_fffff_eq_mod, Nat.shiftLeft_eq]
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  rw [h20, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private lemma pack_extract_hi {t w : Nat} (ht : t < 1048576) :
    (t + (w <<< 20)) >>> 20 = w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  rw [h20, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

private def packChunk : List Nat -> Nat
  | [] => 0
  | t :: ts => t + (packChunk ts <<< 20)

private lemma unpackChunk_succ (k w : Nat) (acc : List Nat) :
    unpackChunk (k + 1) w acc = (w &&& 0xfffff) :: unpackChunk k (w >>> 20) acc := rfl

private lemma unpackChunk_packChunk :
    ∀ (xs acc : List Nat), (∀ t ∈ xs, t < 1048576) →
      unpackChunk xs.length (packChunk xs) acc = xs ++ acc
  | [], _, _ => rfl
  | t :: ts, acc, hxs => by
    have ht : t < 1048576 := hxs t (by simp)
    have hts : ∀ x ∈ ts, x < 1048576 := fun x hx => hxs x (by simp [hx])
    change unpackChunk (ts.length + 1) (t + (packChunk ts <<< 20)) acc = t :: (ts ++ acc)
    rw [unpackChunk_succ, pack_extract_lo ht, pack_extract_hi ht, unpackChunk_packChunk ts acc hts]

private def packWords : List Nat -> List Nat
  | [] => []
  | t :: ts => packChunk ((t :: ts).take 32) :: packWords ((t :: ts).drop 32)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]; omega

private lemma unpackStream_packWords :
    ∀ (xs : List Nat), (∀ t ∈ xs, t < 1048576) →
      unpackStream xs.length (packWords xs) = xs
  | [], _ => by simp [packWords, unpackStream]
  | t :: ts, hxs => by
    conv_lhs => rw [packWords]
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    rw [hlen]
    simp only [unpackStream]
    have hk : min 32 (ts.length + 1) = ((t :: ts).take 32).length := by
      rw [List.length_take]; simp
    have hrem : ts.length + 1 - ((t :: ts).take 32).length = ((t :: ts).drop 32).length := by
      rw [List.length_take, List.length_drop]; simp; omega
    rw [hk, hrem]
    rw [unpackChunk_packChunk _ _ (fun x hx => hxs x (List.mem_of_mem_take hx))]
    rw [unpackStream_packWords ((t :: ts).drop 32) (fun x hx => hxs x (List.mem_of_mem_drop hx))]
    exact List.take_append_drop 32 (t :: ts)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]; omega

private lemma unpackChunk_lt (k w : Nat) (acc : List Nat) (hacc : ∀ t ∈ acc, t < 1048576) :
    ∀ t ∈ unpackChunk k w acc, t < 1048576 := by
  induction k generalizing w with
  | zero => exact hacc
  | succ k ih =>
    intro t ht
    rw [unpackChunk_succ, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rw [and_fffff_eq_mod]; exact Nat.mod_lt _ (by omega)
    · exact ih (w >>> 20) t ht

private lemma unpackStream_lt : ∀ (n : Nat) (ws : List Nat), ∀ t ∈ unpackStream n ws, t < 1048576
  | 0, _, _, ht => by simp [unpackStream] at ht
  | _ + 1, [], _, ht => by simp [unpackStream] at ht
  | m + 1, w :: ws, t, ht => by
    unfold unpackStream at ht
    exact unpackChunk_lt _ _ _ (unpackStream_lt _ ws) t ht

private def CanRefute (s : State) : Prop :=
  ∃ ts : List Nat, (∀ t ∈ ts, t < 1048576) ∧
    ∀ f tail, ts.length ≤ f → runStep f s (ts ++ tail) = some tail

/-- `b` can finish on some stream, and the tokens that `a` did not use are good. -/
private def Good (a : Option (List Nat)) (b : Nat → List Nat → Option (List Nat)) : Prop :=
  ∀ rest, a = some rest →
    (∃ out : List Nat, (∀ t ∈ out, t < 1048576) ∧ ∀ f tail, out.length ≤ f → b f (out ++ tail) = some tail) ∧
    ∀ t ∈ rest, t < 1048576

private lemma good_nl {P : Prop} [Decidable P] {a : Option (List Nat)} {b : Nat → List Nat → Option (List Nat)}
    (h : ¬ P → Good a b) : Good (if P then none else a) (fun f ts => if P then none else b f ts) := by
  by_cases hP : P
  · intro rest hr; rw [if_pos hP] at hr; cases hr
  · simpa only [if_neg hP] using h hP

private lemma good_nr {P : Prop} [Decidable P] {a : Option (List Nat)} {b : Nat → List Nat → Option (List Nat)}
    (h : P → Good a b) : Good (if P then a else none) (fun f ts => if P then b f ts else none) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h hP
  · intro rest hr; rw [if_neg hP] at hr; cases hr

private lemma good_ite {P : Prop} [Decidable P] {a1 a2 : Option (List Nat)} {b1 b2 : Nat → List Nat → Option (List Nat)}
    (h1 : P → Good a1 b1) (h2 : ¬ P → Good a2 b2) :
    Good (if P then a1 else a2) (fun f ts => if P then b1 f ts else b2 f ts) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h1 hP
  · simpa only [if_neg hP] using h2 hP

private lemma good_leaf {rs : List Nat} (hrs : ∀ t ∈ rs, t < 1048576) :
    Good (some rs) (fun _ ts => some ts) := by
  intro rest hr; injection hr with hr; subst hr
  exact ⟨⟨[], by simp, fun _ _ _ => rfl⟩, hrs⟩

private lemma good_none {b : Nat → List Nat → Option (List Nat)} : Good none b := by
  intro rest hr; cases hr

private lemma good_seq {x : Option (List Nat)} {k : List Nat → Option (List Nat)}
    {b1 b2 b : Nat → List Nat → Option (List Nat)} (h1 : Good x b1)
    (h2 : ∀ ts', (∀ t ∈ ts', t < 1048576) → Good (k ts') b2)
    (hb : ∀ f ts ts', b1 f ts = some ts' → b f ts = b2 f ts') {a : Option (List Nat)}
    (ha : ∀ rest, a = some rest → ∃ ts', x = some ts' ∧ k ts' = some rest) : Good a b := by
  intro rest hr
  obtain ⟨ts', hx, hk⟩ := ha rest hr
  obtain ⟨⟨o1, l1, r1⟩, g1⟩ := h1 ts' hx
  obtain ⟨⟨o2, l2, r2⟩, g2⟩ := h2 ts' g1 rest hk
  refine ⟨⟨o1 ++ o2, fun t ht => (List.mem_append.mp ht).elim (l1 t) (l2 t), fun f tail hle => ?_⟩, g2⟩
  rw [List.length_append] at hle
  rw [List.append_assoc, hb f _ _ (r1 f (o2 ++ tail) (by omega))]
  exact r2 f tail (by omega)

private lemma good_AW {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep f s ts))
    (s : State) (a c : Nat) : ∀ (rem seenW : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchAW step s a c rem seenW ts)
        (fun f ts => runBranchAW (fun t ts => runStep f t ts) s a c rem seenW ts)
  | 0, _, _, h => by simpa only [runBranchAW] using good_leaf h
  | rem + 1, seenW, ts, h => by
    unfold runBranchAW; dsimp only
    refine good_ite (fun _ => good_AW hs s a c rem seenW ts h) fun _ =>
      good_ite (fun _ => good_AW hs s a c rem seenW ts h) fun _ => ?_
    cases hadd : addAEdge s a (11 - rem) c with
    | none => exact good_none
    | some ns =>
      dsimp only
      refine good_seq (hs ns ts h) (fun ts' h' => good_AW hs s a c rem (seenW ||| (1 <<< (11 - rem))) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        cases hx : step ns ts with
        | none => rw [hx] at hr; cases hr
        | some ts' => rw [hx] at hr; exact ⟨ts', rfl, hr⟩

private lemma good_E {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep f s ts))
    (a : Nat) : ∀ (rem : Nat) (cur : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchE step a rem cur ts) (fun f ts => runBranchE (fun t ts => runStep f t ts) a rem cur ts)
  | 0, _, _, h => by simpa only [runBranchE] using good_leaf h
  | rem + 1, cur, ts, h => by
    unfold runBranchE; dsimp only
    refine good_ite (fun _ => good_E hs a rem cur ts h) fun _ => ?_
    refine good_seq (hs (State.mk (State.m cur) (or12 (State.rYes cur) a (11 - rem)) (State.rNo cur) (State.uYes cur) (State.uNo cur) (State.rdLo cur) (State.rdHi cur) (State.aMask cur) (State.aNbr cur) (State.acCnt cur) (State.cap8 cur) (State.aEdges cur)) ts h)
      (fun ts' h' => good_E hs a rem (setRNoSameW cur a (11 - rem)) ts' h') ?_ ?_
    · intro f ts ts' hr; simp only [hr]
    · intro rest hr
      split at hr
      · cases hr
      · rename_i ts' hx; exact ⟨ts', hx, hr⟩

private lemma good_bind {x : Option (List Nat)} {k : List Nat → Option (List Nat)} {b1 b2 b : Nat → List Nat → Option (List Nat)}
    (h1 : Good x b1) (h2 : ∀ ts', (∀ t ∈ ts', t < 1048576) → Good (k ts') b2)
    (hb : ∀ f ts ts', b1 f ts = some ts' → b f ts = b2 f ts') :
    Good (match x with | none => none | some ts' => k ts') b :=
  good_seq h1 h2 hb fun rest hr => by
    cases x with
    | none => cases hr
    | some ts' => exact ⟨ts', rfl, hr⟩

private def runL (ok : State → Bool) (fuel : Nat) (s : State) (toks : List Nat) : Option (List Nat) :=
  match fuel, toks with
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    let op := tok &&& 31
    match op with
    | 0 => -- OP_DEAD_V
      let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 (State.rYes s) a)
      let rn := popc12 (get12 (State.rNo s) a)
      let uy := popc7 (get7 (State.uYes s) a)
      let un := popc7 (get7 (State.uNo s) a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let nLo := max (get3 (State.rdLo s) a) ry
      let nHi := min (get3 (State.rdHi s) a) (min 5 (min (12 - rn) (min (sCap - uy) (pMax - get3 (State.acCnt s) a))))
      let uHi := min (7 - un) (sCap - nLo)
      if (get12 (State.rYes s) a &&& get12 (State.rNo s) a) != 0 || (get7 (State.uYes s) a &&& get7 (State.uNo s) a) != 0 ||
         (get7 (State.aMask s) a &&& get7 (State.uNo s) a) != 0 || (get12 (State.aNbr s) a &&& get12 (State.rYes s) a) != 0 ||
         nLo > nHi || uy > uHi then some rest else none
    | 1 => -- OP_DEAD_SUM
      if sumRdUy s > 100 then some rest else none
    | 2 => -- OP_DEAD_D9
      if popc12 (mkMustD9 s) > 5 then some rest else none
    | 3 => -- OP_DEAD_C3
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 (State.rdLo s) a == 5 && get3 (State.rdLo s) b == 5 && get3 (State.rdLo s) c == 5 &&
         (get12 (State.rYes s) a &&& (1 <<< b)) != 0 && (get12 (State.rYes s) a &&& (1 <<< c)) != 0 &&
         (get12 (State.rYes s) b &&& (1 <<< c)) != 0 then some rest else none
    | 4 => -- OP_DEAD_PAIR
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      if (get12 (State.rYes s) a &&& (1 <<< b)) != 0 &&
         popc7 (get7 (State.uYes s) a &&& get7 (State.uYes s) b) + get3 (State.rdLo s) a + get3 (State.rdLo s) b > sumCap s a + sumCap s b - 7
      then some rest else none
    | 5 => -- OP_DEAD_DC
      let code := (tok >>> 5) &&& 127
      if checkDualDC s code then some rest else none
    | 6 => -- OP_V_UPD
      let a := (tok >>> 5) &&& 15
      if a >= 12 then none else
      let ry := popc12 (get12 (State.rYes s) a)
      let rn := popc12 (get12 (State.rNo s) a)
      let uy := popc7 (get7 (State.uYes s) a)
      let un := popc7 (get7 (State.uNo s) a)
      let sCap := sumCap s a
      let pMax := pdMax s a
      let s1 := setRdLo s a ry
      let rh := min (get3 (State.rdHi s1) a) (min 5 (min (12 - rn) (min (sCap - uy) (pMax - get3 (State.acCnt s1) a))))
      let s2 := setRdHi s1 a rh
      let uHi := min (7 - un) (sCap - get3 (State.rdLo s2) a)
      let s3 := if uy == uHi then (State.mk (State.m s2) (State.rYes s2) (State.rNo s2) (State.uYes s2) (or7 (State.uNo s2) a (0x7f - get7 (State.uYes s2) a)) (State.rdLo s2) (State.rdHi s2) (State.aMask s2) (State.aNbr s2) (State.acCnt s2) (State.cap8 s2) (State.aEdges s2)) else s2
      let s4 := if get3 (State.rdLo s3) a == 12 - rn then (State.mk (State.m s3) (orMaskRYes (State.rYes s3) a (0xfff - get12 (State.rNo s3) a)) (State.rNo s3) (State.uYes s3) (State.uNo s3) (State.rdLo s3) (State.rdHi s3) (State.aMask s3) (State.aNbr s3) (State.acCnt s3) (State.cap8 s3) (State.aEdges s3)) else s3
      let s5 := if ry == get3 (State.rdHi s4) a then (State.mk (State.m s4) (State.rYes s4) (orMaskRYes (State.rNo s4) a (0xfff - get12 (State.rYes s4) a)) (State.uYes s4) (State.uNo s4) (State.rdLo s4) (State.rdHi s4) (State.aMask s4) (State.aNbr s4) (State.acCnt s4) (State.cap8 s4) (State.aEdges s4)) else s4
      runL ok fuel s5 rest
    | 7 => -- OP_CAP8
      let m9 := mkMustD9 s
      if popc12 m9 != 5 then none
      else runL ok fuel (State.mk (State.m s) (State.rYes s) (State.rNo s) (State.uYes s) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) ((State.cap8 s) ||| (0xfff - m9)) (State.aEdges s)) rest
    | 8 => -- OP_C3_HI
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 (State.rdLo s) a == 5 && get3 (State.rdLo s) b == 5 &&
         (get12 (State.rYes s) a &&& (1 <<< b)) != 0 && (get12 (State.rYes s) a &&& (1 <<< c)) != 0 &&
         (get12 (State.rYes s) b &&& (1 <<< c)) != 0
      then runL ok fuel (setRdHi s c 4) rest else none
    | 9 => -- OP_C3_NO
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if a >= 12 || b >= 12 || c >= 12 then none else
      if get3 (State.rdLo s) a == 5 && get3 (State.rdLo s) b == 5 && get3 (State.rdLo s) c == 5 &&
         (get12 (State.rYes s) a &&& (1 <<< b)) != 0 && (get12 (State.rYes s) a &&& (1 <<< c)) != 0
      then runL ok fuel (State.mk (State.m s) (State.rYes s) (or12 (State.rNo s) b c) (State.uYes s) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s)) rest else none
    | 10 => -- OP_PAIR_Y
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 || (get12 (State.rYes s) a &&& (1 <<< b)) == 0 then none else
      let ov := popc7 (get7 (State.uYes s) a &&& get7 (State.uYes s) b)
      let lim := sumCap s a + sumCap s b - 7
      let s1 := (State.mk (State.m s) (State.rYes s) (State.rNo s) (or7 (or7 (State.uYes s) a (get7 (State.uNo s) b)) b (get7 (State.uNo s) a)) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s))
      let s2 := if lim >= ov + get3 (State.rdLo s1) b then setRdHi s1 a (lim - ov - get3 (State.rdLo s1) b) else s1
      let s3 := if lim >= ov + get3 (State.rdLo s2) a then setRdHi s2 b (lim - ov - get3 (State.rdLo s2) a) else s2
      runL ok fuel s3 rest
    | 11 => -- OP_PAIR_N
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 then none else
      let ov := popc7 (get7 (State.uYes s) a &&& get7 (State.uYes s) b)
      let lim := sumCap s a + sumCap s b - 7
      if (get7 (State.uNo s) a &&& get7 (State.uNo s) b) != 0 || ov + get3 (State.rdLo s) a + get3 (State.rdLo s) b > lim then
        runL ok fuel (State.mk (State.m s) (State.rYes s) (or12 (State.rNo s) a b) (State.uYes s) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s)) rest
      else none
    | 12 => -- OP_A_TRIG
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge (State.aEdges s) k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 (State.rYes s) v &&& (1 <<< u)) == 0 || (get7 (State.uNo s) u &&& (1 <<< col)) == 0 then none
        else
          let s1 := (State.mk (State.m s) (State.rYes s) (State.rNo s) (or7 (or7 (State.uYes s) w (get7 (State.uNo s) v)) v (get7 (State.uNo s) w)) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s))
          let rlu := get3 (State.rdLo s1) u
          let s2 := if rlu > 0 then setRdLo s1 w (rlu - 1) else s1
          runL ok fuel s2 rest
    | 13 => -- OP_L3
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      let z := (tok >>> 15) &&& 15
      if u >= 12 || z >= 12 then none else
      match getAEdge (State.aEdges s) k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || z == u || z == v || z == w ||
           (get12 (State.rYes s) v &&& (1 <<< u)) == 0 || (get7 (State.uNo s) u &&& (1 <<< col)) == 0 then none
        else
          let s1 := if (get12 (State.rYes s) w &&& (1 <<< z)) != 0 then (State.mk (State.m s) (State.rYes s) (State.rNo s) (or7 (State.uYes s) z (1 <<< col)) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s)) else s
          let s2 := if (get7 (State.uNo s1) z &&& (1 <<< col)) != 0 then (State.mk (State.m s1) (State.rYes s1) (or12 (State.rNo s1) w z) (State.uYes s1) (State.uNo s1) (State.rdLo s1) (State.rdHi s1) (State.aMask s1) (State.aNbr s1) (State.acCnt s1) (State.cap8 s1) (State.aEdges s1)) else s1
          runL ok fuel s2 rest
    | 16 => -- OP_BRANCH_A
      let a := (tok >>> 5) &&& 15
      let cMask := (tok >>> 9) &&& 127
      if a >= 12 then none else
      let uy := popc7 (get7 (State.uYes s) a)
      let need := 2 * uy + get3 (State.rdLo s) a
      if need <= 11 + get3 (State.acCnt s) a then none
      else
        let rem := need - 11 - get3 (State.acCnt s) a
        let avail := 0x7f - (get7 (State.uNo s) a ||| get7 (State.aMask s) a)
        if popc7 (avail &&& (0x7f - cMask)) >= rem then none
        else runBranchAC (fun t ts => runL ok fuel t ts) s a cMask avail 7 rest
    | 17 => -- OP_BRANCH_E
      let a := (tok >>> 5) &&& 15
      if a >= 12 || popc12 (get12 (State.rYes s) a) >= get3 (State.rdLo s) a then none
      else runBranchE (fun t ts => runL ok fuel t ts) a 12 s rest
    | 18 => -- OP_TV_UPD
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      match tvExtract s v with
      | none => none
      | some (x, y, cMask) =>
        let s1 := (State.mk (State.m s) (State.rYes s) (or12 (State.rNo s) x y) (or7 (or7 (State.uYes s) x cMask) y cMask) (State.uNo s) (State.rdLo s) (State.rdHi s) (State.aMask s) (State.aNbr s) (State.acCnt s) (State.cap8 s) (State.aEdges s))
        runL ok fuel s1 rest
    | 19 => -- OP_DEAD_TV
      let v := (tok >>> 5) &&& 15
      if v >= 12 then none else
      match tvExtract s v with
      | none => none
      | some (x, y, cMask) =>
        if (get12 (State.rYes s) x &&& (1 <<< y)) != 0 || (get12 (State.aNbr s) x &&& (1 <<< y)) != 0 ||
           (get7 (State.aMask s) x &&& cMask) != 0 || (get7 (State.aMask s) y &&& cMask) != 0 ||
           (get7 (State.uNo s) x &&& cMask) != 0 || (get7 (State.uNo s) y &&& cMask) != 0 then some rest else none
    | 24 => -- a cut state
      if ok s then some rest else none
    | _ => none

private lemma good_AC {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep f s ts))
    (s : State) (a cMask avail : Nat) : ∀ (rem : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchAC step s a cMask avail rem ts)
        (fun f ts => runBranchAC (fun t ts => runStep f t ts) s a cMask avail rem ts)
  | 0, _, h => by simpa only [runBranchAC] using good_leaf h
  | rem + 1, ts, h => by
    unfold runBranchAC; dsimp only
    refine good_ite (fun _ => ?_) fun _ => good_AC hs s a cMask avail rem ts h
    refine good_seq (good_AW hs s a (6 - rem) 12 0 ts h) (fun ts' h' => good_AC hs s a cMask avail rem ts' h') ?_ ?_
    · intro f ts ts' hr; simp only [hr]
    · intro rest hr
      cases hx : runBranchAW step s a (6 - rem) 12 0 ts with
      | none => rw [hx] at hr; cases hr
      | some ts' => rw [hx] at hr; exact ⟨ts', rfl, hr⟩

set_option maxHeartbeats 4000000 in
private lemma run_sub {ok : State → Bool} (hok : ∀ s, ok s = true → CanRefute s) :
    ∀ (f : Nat) (s : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runL ok f s ts) (fun f ts => runStep f s ts)
  | 0, _, _, _ => by intro rest hr; simp [runL] at hr
  | _ + 1, _, [], _ => by intro rest hr; simp [runL] at hr
  | f + 1, s, tok :: rs, h => by
    have htok := h tok (by simp)
    have hrs : ∀ t ∈ rs, t < 1048576 := fun t ht => h t (by simp [ht])
    have ih := fun s' => run_sub hok f s' rs hrs
    by_cases h24 : (tok &&& 31) = 24
    · intro rest hr
      rw [runL] at hr; dsimp only at hr; rw [h24] at hr
      by_cases ho : ok s = true
      · simp only [ho, if_true] at hr; injection hr with hr; subst hr
        exact ⟨hok s ho, hrs⟩
      · simp only [ho] at hr; cases hr
    -- a step that is not a cut state: keep the token
    suffices hb : Good (runL ok (f + 1) s (tok :: rs)) (fun g ts => runStep (g + 1) s (tok :: ts)) by
      intro rest hr
      obtain ⟨⟨out, hl, hrun⟩, hg⟩ := hb rest hr
      refine ⟨⟨tok :: out, fun t ht => ?_, fun g tail hle => ?_⟩, hg⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact htok
        · exact hl t ht
      · cases g with
        | zero => simp at hle
        | succ g => exact hrun g tail (by simpa using hle)
    have h32 : (tok &&& 31) < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    simp only [runL, runStep]
    generalize (tok &&& 31) = op at h24 h32 ⊢
    have hL := good_leaf hrs
    interval_cases op <;> (try dsimp only) <;> first
      | exact absurd rfl h24
      | exact good_none
      | exact ih _
      | exact good_nr fun _ => hL
      | exact good_nl fun _ => ih _
      | exact good_nl fun _ => good_nr fun _ => hL
      | exact good_nl fun _ => good_nr fun _ => ih _
      | exact good_nl fun _ => good_nl fun _ => good_nl fun _ => good_AC (run_sub hok f) s _ _ _ 7 rs hrs
      | exact good_nl fun _ => good_nl fun _ => good_AC (run_sub hok f) s _ _ _ 7 rs hrs
      | exact good_nl fun _ => good_E (run_sub hok f) _ 12 s rs hrs
      | (refine good_nl fun _ => ?_
         cases getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
         | none => exact good_none
         | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => ih _)
      | (refine good_nl fun _ => ?_
         cases tvExtract s ((tok >>> 5) &&& 15) with
         | none => exact good_none
         | some e => rcases e with ⟨x, y, cm⟩; exact ih _)
      | (refine good_nl fun _ => ?_
         cases tvExtract s ((tok >>> 5) &&& 15) with
         | none => exact good_none
         | some e => rcases e with ⟨x, y, cm⟩; exact good_nr fun _ => hL)

private def stEq (a b : State) : Bool :=
  State.m a == State.m b && State.rYes a == State.rYes b && State.rNo a == State.rNo b && State.uYes a == State.uYes b &&
  State.uNo a == State.uNo b && State.rdLo a == State.rdLo b && State.rdHi a == State.rdHi b && State.aMask a == State.aMask b &&
  State.aNbr a == State.aNbr b && State.acCnt a == State.acCnt b && State.cap8 a == State.cap8 b && State.aEdges a == State.aEdges b

private lemma stEq_eq {a b : State} (h : stEq a b = true) : a = b := by
  unfold stEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases a; cases b
  simp_all

private def okL (l : List State) (s : State) : Bool := l.any fun t => stEq s t

/-- the check of one part: stream `(n, w)` refutes `s`, and its cut states are in `l` -/
private def chkP (s : State) (n : Nat) (w : List Nat) (l : List State) : Bool :=
  let ts := unpackStream n w
  match runL (okL l) ts.length s ts with
  | some [] => true
  | _ => false

private lemma chkP_sound {s : State} {n : Nat} {w : List Nat} {l : List State}
    (h : chkP s n w l = true) (hl : ∀ t ∈ l, CanRefute t) : CanRefute s := by
  unfold chkP at h; dsimp only at h
  have hok : ∀ t, okL l t = true → CanRefute t := by
    intro t ht
    obtain ⟨u, hu, he⟩ := List.any_eq_true.mp ht
    exact stEq_eq he ▸ hl u hu
  cases hr : runL (okL l) (unpackStream n w).length s (unpackStream n w) with
  | none => rw [hr] at h; cases h
  | some rest => exact (run_sub hok _ s _ (unpackStream_lt n w) rest hr).1

private lemma exists_stream {s : State} (h : CanRefute s) : ∃ ps : PackedStream, checkStream s ps = true := by
  obtain ⟨ts, hlt, hrun⟩ := h
  refine ⟨(ts.length, packWords ts), ?_⟩
  unfold checkStream; dsimp only
  rw [unpackStream_packWords ts hlt]
  have hr := hrun ts.length [] (le_refl _)
  simp only [List.append_nil] at hr
  rw [hr]

private def s0 : State := State.mk 5 19356983674581838899597554 16735088306740099349917855138097897521917709 9747372273435448515160051 25821255692 606428013 49085307757 296300826683963883571 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 5), (0, 2, 0), (0, 3, 1)]
private def w0 : List Nat := [
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac05050001261888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x18ac00045018ac00000184ad018ad018ac00000184ad018ad018ac050501888d0088c00025208ad008ac0004500106208ad008ac0130b000000286c0284c012ab000a6208ad008ac00025018ac00045,
  0x18ad018ac00000184ad018ad018ac03050001062088d0088c000000286c0284c000a62088d0088c00025208ad008ac0002500106208ad008ac000000286c0284c000a6208ad008ac00025018ac00045,
  0x8c0883038c0d0102a00026000452088d0088c00025188ad008ac0004500126188ad008ac0130b0002018cad098ad188ad008ac0002009cad188ad008ac00025018ac000450130b018ac00000184ad,
  0x98cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d,
  0x208cd008cc00045188cd008cc000010016600146000c6000a6588cd508cd5808d5008d5882d5082d0172a0152a012ca012aa001660014600126188cd008cc000000386c0384c000e6008cc0002018ccd,
  0x180ad000ac00045208cd008cc00025040ec00020040ec00025040ec00020040ec00020040ec0063000106208cd008cc000000386c0384c000e6208cd008cc000000286c0284c012ab010ab00eab000a6,
  0x16600146000e6000c6000a6588cd5808d5882d3882d0172a012ea012ca012aa00166001260152b00126188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x384c014eb012eb010eb000e6208cd008cc000000286c0284c014ab012ab010ab000a6208cd008cc00025188cd008cc00120000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc00001,
  0x13000000386c0384c012eb010eb000e6210ad010ac00020124ad414ad314ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450150b00106208cd008cc000000386c,
  0xe6000c6000a6588ad5882d3882d0172a012ea012ca012aa00166001260152b00126188ad008ac0130b00025188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c,
  0x130b0124b00126040ec00025000e6040ec00020040ec00020040ec006300150b00106018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050188ad000010016600146,
  0x1460152b0150b00146020ec0002020ced0a0ed00025010eb020ec0002020ced0a0ed020ec0c070018cc00025040ec000450130b0124b00126040ec00025000e6040ec00020040ec00025040ec00045,
  0x120ed210ed010ec000000286c0284c014ab012ab010ab000a6120ed210ed010ec00020214ed120ed410ed310ed290ed010ec00025020ec000010016600126000e6000c6000a63a0ed014ea014ca014aa,
  0x10ab000a6208cd008cc00025018cc0001300013000a0390ed310ed290ed598cd5882d3882d0172a012ea012ca012aa00166001260152b0130b00126010ec00045120ed210ed0150b0130b0010600025,
  0x8ac000000286c0284c014ab010ab000a6208ad008ac00025188ad008ac00025208cd008cc000450150b00106208cd008cc000000386c0384c014eb010eb000e6208cd008cc000000286c0284c014ab,
  0x45018cc000450150b00106018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc03050208ad000450150b00106208ad008ac000000386c0384c014eb010eb000e6208ad,
  0x140000e6000c6000a6588cd5882d3882d0172a012ea012ca012aa00166001260152b00126188cd008cc0130b00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc00025018cc,
  0x104ad010ad000ac00000014ad100ad000ac018300130b001260108c000000386c0384c010eb000e62108d0108c000201248d4148d3148d2948d2108d0108c00025208ad008ac00025188cd008cc,
  0x150b00106018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050012eb010eb020cc0002020ccd0a0cd020cc0c0700152b100ad000ac00000104ad010ad100ad000ac,
  0x284c014ab012ab010ab00eab000a6208ed008ec00001018ec000003d46d0546c014ca014aa001460150b014eb0014600000598ed3108d2908d3cc6d04c6c5882d0172a012ca012aa001660012600025,
  0x14ca014aa001460150b00146020cc0002020ccd0a0cd00001208ed008ec00025208ed00120000c6000a6588ed5880d0170a010ca010aa00166001060150b00106208ed008ec000004a86d0286c4a84d,
  0x120cd210cd0150b0010600025012eb120cd210cd010cc000004a86d0286c4a84d0284c014ab012ab010ab000a6120cd210cd010cc000250172b020cc000010016600126000e6000c6000a63a0cd014ea,
  0x1660014600126188cd000004b86d0386c4b84d0384c000e6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac000130001300045,
  0xeab000a6208ed008ec00001018ec000250002500106018ec00000184ed018ed018ec00000184ed018ed018ec05050188cd008cc000a0588cd508cd3108d2908d5882d5082d0172a0152a012ca012aa,
  0x4a86d0286c4a84d0284c012ab010ab00eab000a6208cd008cc00001208ed008ec0002500106208ed008ec000004b86d0386c4b84d0384c000e6208ed008ec000004a86d0286c4a84d0284c012ab010ab,
  0x152b180ad000ac00045208cd008cc000254c0ed040ec00020040ec000254c0ed040ec00020040ec000204c0ed040ec0063000106208cd008cc000004b86d0386c4b84d0384c000e6208cd008cc00000,
  0x1460150b00146008cc000a0588cd3908d3108d2908d5882d3882d0172a012ea012ca012aa0016600126188cd00025012eb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x386c4b84d0384c014eb012eb010eb000e6208cd008cc000004a86d0286c4a84d0284c014ab012ab010ab000a6208cd008cc00025188cd008cc000010016600126000e6000c6000a6014ea014ca014aa,
  0x3ac6d32c6d0286c0284c000a600a8a000a600091000a6000710142a00146000260001300025208cd008cc01504014ea014ca014aa00146208cd008cc000450150b00106208cd008cc000004b86d,
  0x18c8d0988d1888d0088c0002039c8d09c8d1888d0088c0605000e4a000e6000002b06d0306c3b44d2b44d0304c000c6000003ac6d32c6d0286c3ac4d32c4d0284c000a600a4a000a60005100c8a000c6,
  0x164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050012cb001261888d0088c0002038c8d18c8d0988d1888d0088c0002009c8d38c8d,
  0x104a144280014600046015240150b012ea014cb012aa001660014600126018ac0130b0164a0104a0016600046000a05888d3888d5882d3882d0172a0152a012ea012aa0016600146001260130b018ac,
  0x106208ad008ac0130b0164a0144a14428001660014600046000200a4ad38cad208ad008ac000003ac6d32c6d0286c3a84d0284c012ab00cab000a638cad008ac000010014600126018ac0130b0144a,
  0x144a0104a1442800146000460000100166001260010658cad40cad38cad208ad008ac0130b0164a0104a0016600046000a05888d3888d5882d3882d0172a0152a012ea010cb012aa001660014600126,
  0x2088d0088c000200a48d38c8d2088d0088c000003ac6d32c6d0286c3a84d0284c00cab000a638c8d0088c000251888d0088c0002038c8d18c8d0988d1888d0088c000010014600126208ad008ac0130b,
  0x5880d3880d0170a0150a010ea010aa0016600146001060130b018ac0164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050010cb00106,
  0x8ac0002039cad09cad188ad008ac000010014600106018ac0130b0144a0124a14428001460004601504010ea014cb010aa001660014600106018ac0130b0164a0124a0016600046000a05888d3888d,
  0x5880d3880d0170a0150a010ea012cb010aa00166001460012600106188ad008ac0130b0164a0144a144280016600146000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad,
  0x18ac0305038c8d2088d0088c000010014600106188ad008ac0130b0144a0124a1442800146000460002058cad48cad38cad18cad098ad188ad008ac0130b0164a0124a0016600046000a05888d3888d,
  0x3444d2c44d0444c0150b0130b010cb00106018ac58c8d40c8d0164a0104a001660004600025018ac58c8d0164a0124a001660004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad,
  0x40c8d0164a0104a00166000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad008ac0002039cad09cad188ad008ac0000100106018ac40c8d0124a0104a00046000003c44d,
  0x1048d0108d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a000252088d0088c0000100106188ad008ac40c8d0124a0104a00046000010012600106188ad008ac58c8d,
  0x2c44d0444c0130b010cb00106000ac00025012eb504ad180ad000ac0000001cad504ad180ad000ac090300164a0144a144280016600146000461008d0008c000005148d0148d1008d0008c000005048d,
  0x2b86d0386c5b84d5384d4384d0384c012eb010eb00ecb000e6210ad010ac00020124ad290ad210ad010ac000003dc4d35c4d2dc4d05c4c0172b0170b016cb00166180ad000ac000003c44d3444d,
  0x384c010eb00ecb000e62108d0108c000201248d2908d2108d0108c000250144a0124a1442800146000461008d0008c00013000003c44d3444d2c44d0444c0130b010cb010ab00106294ad210ad010ac,
  0x10ad000ac00000504ad104ad010ad000ac00000514ad014ad100ad000ac018300130b012cb001260108c000003c44d3444d2c44d0444c010cb010ab001062948d2108d0108c000002b86d0386c4384d,
  0x18cc03050012eb504ad180ad000ac0000001cad504ad180ad000ac000002948d3cc4d34c4d2cc4d04c4c0172b0144a144280014600046100ad000ac00000514ad014ad100ad000ac00000504ad104ad,
  0x1460004600000018cc2948d3cc4d34c4d2cc4d04c4c0164a001660004601524012aa0164a0144a144280016600146001260004600000184cd018cd018cc00000184cd018cd018cc00000184cd018cd,
  0x386c4b84d4384d0384c010eb00ecb000e6008cc0002018ccd098cd188cd008cc0002009ccd18ccd098cd188cd008cc0002009ccd188cd008cc00000018cc2948d3cc4d34c4d2cc4d04c4c0144a14428,
  0x2cc4d04c4c0144a1442800146000460000058ccd18ccd098cd188cd008cc2948d3cc4d34c4d2cc4d04c4c0164a001660004601524012aa0164a0144a1442800166001460012600046000004b86d2b86d,
  0x18cd018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc030500172b180ad000ac000003c44d3444d2c44d0444c010cb00106000ac00000188cd008cc2948d3cc4d34c4d,
  0x8cc00000018cc2948d3cc4d34c4d2cc4d04c4c0170b016cb0164a0004600000518cd3908d2908d34c6d04c6c3882d0152a0170b012ea016cb012aa0164a0144a1442800146001260004600000184cd,
  0x2908d34c6d04c6c3882d0152a0170b012ea016cb012aa0164a0144a1442800146001260004600001188cd008cc0002018ccd098cd188cd008cc0002009ccd18ccd098cd188cd008cc0002009ccd188cd,
  0x460001300000008cc2948d3cc4d34c4d2cc4d04c4c0144a1442800146000460000018ccd098cd188cd008cc2948d3cc4d34c4d2cc4d04c4c0170b016cb0164a000460000009ccd388cd188cd3908d,
  0x88c000251888d0088c0002058c8d48c8d18c8d0988d1888d0088c0002009c8d58c8d48c8d18c8d0988d1888d0088c0002059c8d49c8d09c8d1888d0088c060500164a0144a0124a144280016600146,
  0x150a010ea010aa0016600146001060130b010cb001062088d0088c00025012eb2088d0088c000200a48d58c8d2088d0088c000003ac6d32c6d0286c5a84d5284d4a84d0284c012ab00cab000a658c8d,
  0x384c000e61888d0088c0002018c8d0988d1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d3888d1888d0088c0605000e8a0e808000e60004000040000a05888d3888d5880d3880d0170a,
  0x25018ac000450152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050001261888d0088c000002b86d0386c,
  0x16600086208ad008ac000450168a00166001460010600086208ad008ac0130b000200a4ad208ad008ac000002b06d0306c0304c012cb000c6008ac000003ac6d32c6d0286c0284c012ab000a6008ac,
  0x88c000251888d0088c0002018c8d0988d1888d0088c00025001060130b0108a0014600086208ad008ac000a05888d3888d0172a012ea012ca012aa0016600126001060152b0150b0130b0168a0108a,
  0x18ad018ac00000184ad598ad518ad018ad018ac030500168a001660014600106000862088d0088c000200a48d2088d0088c000002b06d0306c0304c000c60088c000003ac6d32c6d0286c0284c000a6,
  0x2009cad18cad098ad188ad008ac0002009cad588ad388ad188ad008ac000250170b018ac000250150b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad,
  0x108a00166000862088d0088c000250170b188ad008ac0002018cad098ad188ad008ac0004500126188ad008ac0130b000002b86d0386c0384c010eb000e6188ad008ac0002018cad098ad188ad008ac,
  0x250130b018ac0002500000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad018ad018ac000250002500025000250002500040044ac01450001060150b0168a,
  0x32c6d0286c4284d0284c010ab000a65848d5048d1008d0008c000000148d5848d5008d1008d0008c01890001060168a0108a00166001460008600025001060108a00146000862088d0088c00001018ac,
  0x1cad180ad000ac00000584ad184ad018ad500ad000ac030900130b1008d0008c00025010eb5848d5048d1008d0008c000002b06d0306c4304d0304c010cb000c65848d5048d1008d0008c000003ac6d,
  0x98ad018ac0002058cad18cad098ad018ac00000584ad504ad184ad018ad180ad000ac00000584ad504ad184ad018ad180ad000ac0000001cad584ad504ad184ad018ad180ad000ac0000059cad51cad,
  0x188d1808d0008c0000059c8d51c8d01c8d1808d0008c000005848d1848d0188d5008d0008c000002b86d0386c4384d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad,
  0x504ad100ad000ac00000014ad584ad500ad100ad000ac028900130b1808d0008c000005848d5048d1848d0188d1808d0008c000005848d5048d1848d0188d1808d0008c0000001c8d5848d5048d1848d,
  0x18cad098ad018ac00025012eb010eb584ad504ad100ad000ac000002b06d0306c4304d0304c012cb010cb000c6584ad504ad100ad000ac000003ac6d32c6d0286c4284d0284c012ab010ab000a6584ad,
  0x988d0088c0002009c8d1888d0088c0605000e6a000e60008000080000002b86d0386c4384d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad,
  0x146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac050500166a0146a001660014600126000661888d0088c0002009c8d1888d0088c0002018c8d,
  0x8ac0130b0000033c6d2bc6d5b86d5386d0386c0384c012eb000e6208ad008ac000005a86d5286d3a86d0286c0284c012ab000a6208ad008ac000250172b018ac000003d46d3546d2d46d0546c0152b,
  0x146a0126a00146000661888d0088c0002018c8d0988d1888d0088c000003dc6d35c6d2dc6d05c6c0172b00166208ad008ac000003d46d3546d2d46d0546c0152b00146208ad008ac0002500106208ad,
  0x184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050001062088d0088c0000033c6d2bc6d0386c0384c000e62088d0088c000003a86d0286c0284c000a62088d0088c00025,
  0x8ac000250166a0146a00166001460012600066188ad008ac0130b0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac000450150b00146018ac000450130b018ac,
  0x18ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac030502088d0088c000250130b0146a0126a0014600066188ad008ac0002018cad098ad188ad,
  0x146a0126a00066188ad008ac000003d46d3546d2d46d0546c001460152b0166a0146a001660012600066188ad008ac0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025,
  0x88c0002009c8d1888d0088c000250088c0002018c8d0988d0088c0002009c8d1888d0088c060500166a0146a0126a001660014600066000452088d0088c000003d46d3546d2d46d0546c001460152b,
  0x18ac00000184ad018ad018ac03050001062088d0088c0130b000252088d0088c000005a86d5286d4a86d0286c0284c012ab000a62088d0088c0002009c8d1888d0088c0002009c8d18c8d0988d1888d,
  0x3880d0150a010ea010ca010aa00146001060170b018ac000003d46d3546d2d46d0546c0152b0150b00146018ac000003cc6d34c6d2cc6d04c6c00126018ac00000184ad018ad018ac00000184ad018ad,
  0x188ad008ac000010016600146000c6000a65888d0170a0150a010ca010aa001660014600106010eb008ac0002018cad098ad008ac0002009cad188ad008ac000010016600146000e6000c6000a63888d,
  0x6000060000003dc6d35c6d2dc6d05c6c0172b001662088d0088c000003d46d3546d2d46d0546c0152b001462088d0088c0002009cad188ad008ac0002009cad18cad098ad188ad008ac0002009cad
]
private def s1 : State := State.mk 5 19347538941616099608908018 16735088306740099349917855138097897521917709 9747372273435448515160051 25821255692 606428013 49085307757 296300826683963883571 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 5), (0, 2, 0), (0, 3, 1)]
private def w1 : List Nat := [
  0xc070012cb010cb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c0883038c0d30c0d0102a0001800031,
  0x126000450108b00106000000304c00c8b000c600045014501890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050084300002020ccd0a0cd020cc,
  0x5192d5808d5008d3cc6d34c6d04c6c5882d5082d0172a0152a012aa001660014600126012eb001260192c00020040ec010eb001060192c000001852d0192d0192c000001852d0192d0192c0004500045,
  0x584ad0162a00166000260990d1890d0090c000010016600146000e6000a65890d5090d5808d5008d5882d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c000250192c000005992d,
  0x304c00c8b000c600045014502090d0090c00020040ec001062090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab000a62090d0090c00025,
  0x1890d0090c06050000250192c00045001260192c00020040ec001060192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c000450004500126000250108b001060004500000,
  0x5882d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c000003a0cd0384c3882d00e8b000e61890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d,
  0x2090d0090c000e600000028ec0286c0284c012ab010ab00cab000a62090d0090c00025584ad0162a00166000260990d1890d0090c00001001660014600106000e6000a65890d5090d44ced5808d5008d,
  0x251890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050584ad0162a0016600026000452090d0090c00045000e6040ec001062090d0090c000e0,
  0xa62090d0090c0002018d0d0990d1890d0090c000251890d0090c00001001660014600106000e6000a644ced04cec5808d5008d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c,
  0x58ec0172b0170b016cb001662090d0090c000250146b2090d0090c00025040ec001062090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab,
  0xecb020cc000130016600026000000386c0384c012eb010eb00ecb000e6210ed010ec00020124ed414ed294ed210ed010ec000004d8ed5008d35c6d05c6c3882d016ea012ea016aa012aa0016600126,
  0x410cd290cd010cc00025584ad0162a00166000260a0cd020cc0002020ccd0a0cd000010172a0152a0166a0146a001660014600066000a65808d5008d5882d5082d012aa001660014600126012eb010eb,
  0x40ec00020040ec00020040ec00630120cd210cd0010600045120cd210cd010cc00000120cd210cd0306c0304c000c6000000286c0284c012ab010ab00cab000a6120cd210cd010cc00020214cd120cd,
  0x290cd5808d5008d5882d5082d3882d0172a0152a012ea012aa00166001460012600025040ec584ad0162a001660002600045000e6040ec00020040ec00025040ec584ad0162a001660002600045000e6,
  0x3082d0172a012ea012ca012aa00166001260152b00126188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050180ad000ac0162a001660002600013000a0390cd,
  0x14ab012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc000010016600126000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc0000100166000e6000c6000a65808d3882d,
  0x20124ad414ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450150b00106208cd008cc000000306c0304c014cb012cb010cb000c6208cd008cc000000286c0284c,
  0xcc090300150b00146020ac0002020cad0a0ad00025010cb020ac0002020cad0a0ad020ac0c0701008d0008c0162a0016600026000130016600026000000306c0304c012cb010cb000c6210ad010ac,
  0x126000e6000c6000a63a0ad320ad014ea014ca014aa001460152b0130b180cd000cc0000100126000e6000a63a0ad0152a014ea014aa00146014cb010cb584cd180cd000cc0000001ccd584cd180cd,
  0xa0ad020ac00001000e6000c6000a63a0ad320ad0130b014ea014ca014aa0014600126010cc0152b000000306c0304c014cb010cb000c6210cd010cc00020124cd414cd294cd210cd010cc0000100166,
  0x1260152b0130b00126120ad010ac00045120ad210ad0150b0010600025120ad210ad010ac000000286c0284c014ab010ab000a6120ad210ad010ac00020214ad120ad410ad290ad010ac0002020cad,
  0x100ad000ac018300130b001260108c000000306c0304c010cb000c62108d0108c000201248d4148d2948d2108d0108c0001300013000a0390ad310ad290ad3882d3082d0172a012ea012ca012aa00166,
  0x150b00146020cc0002020ccd0a0cd00025012cb010cb020cc0002020ccd0a0cd020cc0c0700152b100ad000ac0162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x10600025012cb120cd210cd010cc000004a86d0286c4a84d0284c014ab012ab010ab000a6120cd210cd010cc0002020ccd0a0cd020cc00001000e6000c6000a63a0cd320cd014ea014ca014aa00146,
  0x4b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec0605000c30012cb010cb180ad000ac0000001cad180ad000ac000130001300045120cd210cd0150b,
  0x5990d5190d2908d3cc6d34c6d04c6c5882d5082d0172a0152a012aa00166001460012600020040cc010eb001060190c000001850d0190d0190c000001850d0190d0190c05050012eb188ed008ec,
  0x2090d0090c00020040cc010eb001062090d0090c000004b06d0306c4b04d0304c00ecb000c62090d0090c00000028cc4a86d0286c4a84d0284c012ab010ab00eab00cab000a62090d0090c000250190c,
  0x284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed3908d2908d5882d5082d3882d0172a0152a012ea012aa001660014600126188ed00025,
  0x3050208ed008ec00020040cc00106208ed008ec000004b86d0386c4b84d0384c012eb010eb00ecb000e6208ed008ec000004b06d0306c4b04d0304c000c6208ed008ec00000028cc4a86d0286c4a84d,
  0x4b04d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c0004500020040cc001060190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c,
  0x8ec060500000100146504ad0152b0142a000260990d1890d0090c000a05890d5090d3908d2908d5882d3882d0172a0152a012ea012aa00166001261890d00025012eb1890d0090c000004b06d0306c,
  0x3882d0172a0152a012ea012aa001660014600126188ed000004b84d0384c012eb00e8b000e6188ed008ec000004b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed,
  0xc6208ed008ec000004a8cd028cc4a86d0286c4a84d0284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed44ccd3908d2908d5882d5082d,
  0x190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c03050208ed008ec00045000e64c0cd040cc00106208ed008ec000e0208ed008ec000e6000004b06d0306c4b04d0304c,
  0x388ed4b84d0384c012eb00e8b000e61890d0090c000004b06d0306c4b04d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c0002500025000e64c0cd040cc00106,
  0x188ed008ec06050584ad0162a00166000260000100146504ad0152b0142a000260990d1890d0090c000a05890d5090d44ccd3908d2908d5882d3882d0172a0152a012ea012aa00166001261890d00000,
  0x44ccd04ccc3908d2908d5082d3882d0172a0152a012ea012aa001660014600126188ed00025012eb188ed008ec000004b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced,
  0x208ed008ec000004b06d0306c4b04d0304c000c6208ed008ec000004a8cd028cc4a86d0286c4a84d0284c012ab010ab00cab000a6208ed008ec0002018ced098ed188ed008ec00025188ed008ec000a0,
  0x100cd000cc0000100166001264d8cd058cc0172b0170b016cb00166208ed008ec000250146b208ed008ec000254c0cd040cc00106208ed008ec000004b86d0386c4b84d0384c012eb010eb00ecb000e6,
  0x188cd008cc0002009ccd188cd008cc060500152b180ad000ac0162a0016600026000250152b100cd000cc584ad0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd,
  0x8cc00001000e6000c6000a6014ea014ca014aa001460150b00146008cc000a03908d3108d2908d3882d3082d0172a012ea012ca012aa0016600126188cd00025012cb188cd008cc0002018ccd098cd,
  0x8cc000450150b00106208cd008cc000004b06d0306c4b04d0304c014cb012cb010cb000c6208cd008cc000004a86d0286c4a84d0284c014ab012ab010ab000a6208cd008cc0002018ccd098cd188cd,
  0x8c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c088300162a0142a001660014600026000130016600026000250172b208cd008cc01504014ea014ca014aa00146208cd,
  0x8ac0002018cad098ad188ad008ac0004500126188ad008ac0130b00045188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c000005848d5048d1048d0108d1008d,
  0x450150b00146018cc000450130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000106208ad008ac00045208ad008ac000000286c0284c010ab000a6208ad,
  0x504ad180ad000ac090301008d0008c00045208ad008ac0002018ccd098cd188cd008cc0004500126188cd008cc0130b00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc,
  0x188cd008cc0002500126188cd008cc00025188cd008cc000000306c0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad,
  0x3880d0170a0150a010ea010aa001660014600106208cd008cc0130b010cb00025208cd008cc000000306c0304c000c6208cd008cc000000286c0284c012ab00cab000a6208cd008cc0002018ccd098cd,
  0x2020d2d0a12d0212c0c070000001050d0110d0110c000001050d0110d0110c048700003208230084300130b000ac000250152b014cb00146208cd008cc00001001660014600126000e6000a6388cd,
  0x1854d0194d0194c000001854d0194d0194c05050001260003300000028ec028cc0286c0284c012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000000306c0304c012cb010cb000c60212c,
  0xa05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c00000,
  0xa05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c,
  0x12ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c000a05994d2912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2096d0096c00045001062096d0096c00106,
  0x12ca012aa00166001260152b2094d0094c00045001062094d0094c00106000a02912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2094d0094c00000028ec028cc0286c0284c,
  0x112c000001052d0112d0112c08870000000306c0304c012cb010cb000c60210c0002020d0d0a10d0210c00020050ec050cc0152b0150b001460110c00013000a02912d5808d3882d3082d0172a012ea,
  0x1854d0194d0194c000001854d0194d0194c05050001260003300000028ec028cc0286c0284c012ab010ab000a61212d2112d0112c00020050ec050cc0152b0150b001460112c000001052d0112d,
  0x96c000a05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c,
  0x96c000a05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d,
  0x94c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c000a05994d2912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2096d,
  0x20d0d0a10d0210c00013000a02912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2094d0094c000a02912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2094d,
  0x92c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050001260190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c050500003200020,
  0x12cb00c6b000c62092d0092c000004a8ed028ec028cc4a86d0286c0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045012eb0092c000004b06d0306c012cb00c8b000c61892d,
  0x28ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012eb2092d0092c000004b06d0306c3080d,
  0x306c0304c012cb010cb000c6210ed010ec0003200020124ed294ed210ed010ec00032000452090d0090c00045001062090d0090c000452090d0090c000000306c3080d00c6b000c62090d0090c00000,
  0x18d2d0992d1892d0092c0002009d2d1892d0092c06050001260190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c0505000032000330823000000,
  0xc6b000c62092d0092c00000028ec4a8cd028cc4a86d0286c0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045012eb0092c000000304c012cb00c8b000c61892d0092c00020,
  0x28ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012eb2092d0092c000000304c3080d012cb,
  0x10cc00020124cd294cd210cd010cc0003300020124ed294ed210ed010ec0003200033000452090d0090c00045001062090d0090c000452090d0090c000000304c3080d00c6b000c62090d0090c00000,
  0x18ccd098cd188cd008cc0002009ccd188cd008cc060500130b00106210ad010ac000000306c0304c012cb000c6210ad010ac00020124ad294ad210ad010ac000000306c0304c012cb010cb000c6210cd,
  0x184ed018ed018ec0305000045010cb208cd008cc000000286c4284d0284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc0004500126188cd008cc00045010cb188cd008cc00020,
  0x9ced188ed008ec000a0388cd308cd390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001060152b0150b00146018ec0004500126018ec00000184ed018ed018ec00000184ed018ed018ec,
  0x208cd008cc0002018ced098ed188ed008ec0004500126188ed008ec000a0388cd390ad290ad3880d0170a0150a010ea010aa001660014600106010cb188ed008ec0002018ced098ed188ed008ec00020,
  0x8ac0130b00045010cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac06050001062108d0108c000000306c0304c000c62108d0108c000201248d2948d2108d0108c000450150b,
  0x184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000045010cb208ad008ac000000286c4284d0284c010ab000a6208ad008ac0002018cad098ad188ad008ac0004500126188ad,
  0x8ac0002018ccd098cd188cd008cc0004500126188cd008cc0130b00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450150b00146018cc000450130b018cc00000,
  0x9ccd188cd008cc060500130b100ad000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac01830001260108c000450150b208ad,
  0x8cc00045012cb208cd008cc000004a86d0286c4a84d0284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc00045188cd00045012cb188cd008cc0002018ccd098cd188cd008cc00020,
  0xa6388cd308cd580ad3880d3080d0170a010ea010ca010aa00166001060152b0150b00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000106208cd,
  0x16600146000e6000a6388cd580ad500ad3880d0170a0150a010ea010aa001660014600106012cb010cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec0000100166000e6000c6,
  0x18ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac000450152b208cd008cc0002018ced098ed188ed008ec00045188ed00001,
  0xc6208cd008cc000004a86d0286c4a84d0284c012ab00cab000a6208cd008cc0002018ccd098cd188cd008cc00025188cd00025012eb188cd008cc000004b06d0306c4b04d0304c000c6008cc00020,
  0xac000250152b014cb00146208cd008cc00001000e6000a6388cd3880d0170a0150a010ea010aa001660014600106208cd008cc0130b010cb00025012eb208cd008cc000004b06d0306c4b04d0304c,
  0x92c00045012cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200a3000c300130b,
  0x50cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012cb2092d0092c00000028ec028cc4a86d0286c0284c012ab010ab000a62092d0092c0002018d2d0992d1892d,
  0x14cb001460192c00045000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c05050012cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000204d0ed050ec,
  0x10ea010aa001660014600106010cb001062092d0092c00025012eb2092d0092c00000028ec028cc4a86d0286c4a84d0284c012ab010ab00cab000a62092d0092c000204d0ed050ec050cc0152b0150b,
  0x1460192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c050501890d000250152b2092d0092c000010016600146000e6000c6000a63892d580ad500ad3880d0170a0150a,
  0x2092d0092c000a03890d3908d2908d3882d0172a0152a012ea012aa001660014600126012cb2092d0092c00000028ec028cc0286c0284c012ab010ab000a62092d0092c00020050ec050cc0152b0150b,
  0x33000330003300033000330002004870000320002018d0d0990d1890d0090c000a03890d3090d3908d3108d2908d3882d3082d0172a012ea012ca012aa00166001260152b2092d0092c0004500106,
  0x4a86d0286c4a84d0284c012ab010ab000a61212d2112d0112c0003300033000330003300033000200887000033000004b06d0306c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c00033,
  0x504ed104ed010ed100ed000ec0003200000594ed514ed014ed100ed000ec000320002020d0d0a10d0210c0001300033000003210d4b06d0306c012cb000c61212d2112d0112c000004a8ed028ec028cc,
  0x1852d0192d0192c000001852d0192d0192c0305000033000c00190c0002018d0d0990d0190c0002018d0d0990d0190c00033000330003300033000330003300020028900003200a3000000584ed,
  0x2094d0094c0002018d4d0994d1894d0094c00045012eb1894d0094c000000304c012cb00c8b000c61894d0094c0002018d4d0994d1894d0094c06050000001852d0192d0192c000001852d0192d0192c,
  0x150b001460192c000450152b2094d0094c00045001062094d0094c00045012eb0094c000000304c3080d012cb00c6b000c62094d0094c00000028ec4a8cd028cc4a86d0286c0284c012ab010ab000a6,
  0x2018d0d0990d0190c0002018d2d0992d1892d0092c00045012eb1892d0092c000004b04d0304c012cb00c8b000c61892d0092c0002018d2d0992d1892d0092c000204d0ed050ec4d0cd050cc0152b,
  0x2112d0112c0003300033000330003300033000200887000033000004b04d0304c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c000330003300033000330003300033000200487000032,
  0x14ed100ed000ec00032000330002020d0d0a10d0210c0001300033000003210d4b04d0304c012cb000c61212d2112d0112c00000028ec4a8cd028cc4a86d0286c4a84d0284c012ab010ab000a61212d,
  0x584cd504cd104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed
]
private def s2 : State := State.mk 5 19356983674581838899597554 16735088306740099349917855138097897521917709 9747372273435448515160051 25821255692 606428013 49085307757 296300826683961802803 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 5), (0, 3, 0), (0, 2, 1)]
private def w2 : List Nat := [
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac05050001261888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x18ac00045018ac00000184ad018ad018ac00000184ad018ad018ac050501888d0088c00025208ad008ac0004500106208ad008ac0130b000000286c0284c012ab000a6208ad008ac00025018ac00045,
  0x18ad018ac00000184ad018ad018ac03050001062088d0088c000000286c0284c000a62088d0088c00025208ad008ac0002500106208ad008ac000000286c0284c000a6208ad008ac00025018ac00045,
  0x8c0883038c0d0102a00026000452088d0088c00025188ad008ac0004500126188ad008ac0130b0002018cad098ad188ad008ac0002009cad188ad008ac00025018ac000450130b018ac00000184ad,
  0x98cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d,
  0x208cd008cc00045188cd008cc000010016600146000c6000a6588cd508cd5808d5008d5882d5082d0172a0152a012ca012aa001660014600126188cd008cc000000386c0384c000e6008cc0002018ccd,
  0x180ad000ac00045208cd008cc00025040ec00020040ec00020040ec00025040ec00020040ec0063000106208cd008cc000000386c0384c000e6208cd008cc000000286c0284c012ab010ab00eab000a6,
  0x16600146000e6000c6000a6588cd5808d5882d3882d0172a012ea012ca012aa00166001260152b00126188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x384c014eb012eb010eb000e6208cd008cc000000286c0284c014ab012ab010ab000a6208cd008cc00025188cd008cc00120000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc00001,
  0x13000000386c0384c012eb010eb000e6210ad010ac00020124ad414ad314ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450150b00106208cd008cc000000386c,
  0xe6000c6000a6588ad5882d3882d0172a012ea012ca012aa00166001260152b00126188ad008ac0130b00025188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c,
  0x40ec000450130b0124b00126040ec00025000e6040ec00020040ec006300150b00106018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050188ad000010016600146,
  0x1460152b0150b00146020ec0002020ced0a0ed00025010eb020ec0002020ced0a0ed020ec0c070018cc00025040ec000450130b0124b00126040ec00025000e6040ec00020040ec00020040ec00025,
  0x120ed210ed010ec000000286c0284c014ab012ab010ab000a6120ed210ed010ec00020214ed120ed410ed310ed290ed010ec00025020ec000010016600126000e6000c6000a63a0ed014ea014ca014aa,
  0x10ab000a6208cd008cc00025018cc0001300013000a0390ed310ed290ed598cd5882d3882d0172a012ea012ca012aa00166001260152b0130b00126010ec00045120ed210ed0150b0130b0010600025,
  0x8ac000000286c0284c014ab010ab000a6208ad008ac00025188ad008ac00025208cd008cc000450150b00106208cd008cc000000386c0384c014eb010eb000e6208cd008cc000000286c0284c014ab,
  0x45018cc000450150b00106018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc03050208ad000450150b00106208ad008ac000000386c0384c014eb010eb000e6208ad,
  0x140000e6000c6000a6588cd5882d3882d0172a012ea012ca012aa00166001260152b00126188cd008cc0130b00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc00025018cc,
  0x104ad010ad000ac00000014ad100ad000ac018300130b001260108c000000386c0384c010eb000e62108d0108c000201248d4148d3148d2948d2108d0108c00025208ad008ac00025188cd008cc,
  0x150b00106018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050012eb010eb020cc0002020ccd0a0cd020cc0c0700152b100ad000ac00000104ad010ad100ad000ac,
  0x284c014ab012ab010ab00eab000a6208ed008ec00001018ec000003d44d0544c014ca014aa001460150b014eb0014600000598ed3108d2908d3cc4d04c4c5882d0172a012ca012aa001660012600025,
  0x14ca014aa001460150b00146020cc0002020ccd0a0cd00001208ed008ec00025208ed00120000c6000a6588ed5880d0170a010ca010aa00166001060150b00106208ed008ec000004a86d0286c4a84d,
  0x120cd210cd0150b0010600025012eb120cd210cd010cc000004a86d0286c4a84d0284c014ab012ab010ab000a6120cd210cd010cc000250172b020cc000010016600126000e6000c6000a63a0cd014ea,
  0x1660014600126188cd000004b86d0386c4b84d0384c000e6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac000130001300045,
  0xeab000a6208ed008ec00001018ec000250002500106018ec00000184ed018ed018ec00000184ed018ed018ec05050188cd008cc000a0588cd508cd3108d2908d5882d5082d0172a0152a012ca012aa,
  0x4a86d0286c4a84d0284c012ab010ab00eab000a6208cd008cc00001208ed008ec0002500106208ed008ec000004b86d0386c4b84d0384c000e6208ed008ec000004a86d0286c4a84d0284c012ab010ab,
  0x152b180ad000ac00045208cd008cc000254c0ed040ec00020040ec000204c0ed040ec000254c0ed040ec00020040ec0063000106208cd008cc000004b86d0386c4b84d0384c000e6208cd008cc00000,
  0x1460150b00146008cc000a0588cd3908d3108d2908d5882d3882d0172a012ea012ca012aa0016600126188cd00025012eb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x386c4b84d0384c014eb012eb010eb000e6208cd008cc000004a86d0286c4a84d0284c014ab012ab010ab000a6208cd008cc00025188cd008cc000010016600126000e6000c6000a6014ea014ca014aa,
  0x286c3ac4d32c4d0284c000a600a8a000a600091000a6000710142a00146000260001300025208cd008cc01504014ea014ca014aa00146208cd008cc000450150b00106208cd008cc000004b86d,
  0x18c8d0988d1888d0088c0002039c8d09c8d1888d0088c0605000e4a000e6000003b46d2b46d0306c2b04d0304c000c6000003ac6d32c6d0286c3ac4d32c4d0284c000a600a4a000a60005100c8a000c6,
  0x164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050012cb001261888d0088c0002038c8d18c8d0988d1888d0088c0002009c8d38c8d,
  0x104a144280014600046015240150b012ea014cb012aa001660014600126018ac0130b0164a0104a0016600046000a05888d3888d5882d3882d0172a0152a012ea012aa0016600146001260130b018ac,
  0x106208ad008ac0130b0164a0144a14428001660014600046000200a4ad38cad208ad008ac000003a86d0286c3ac4d32c4d0284c012ab00cab000a638cad008ac000010014600126018ac0130b0144a,
  0x144a0104a1442800146000460000100166001260010658cad40cad38cad208ad008ac0130b0164a0104a0016600046000a05888d3888d5882d3882d0172a0152a012ea010cb012aa001660014600126,
  0x2088d0088c000200a48d38c8d2088d0088c000003a86d0286c3ac4d32c4d0284c00cab000a638c8d0088c000251888d0088c0002038c8d18c8d0988d1888d0088c000010014600126208ad008ac0130b,
  0x5880d3880d0170a0150a010ea010aa0016600146001060130b018ac0164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050010cb00106,
  0x8ac0002039cad09cad188ad008ac000010014600106018ac0130b0144a0124a14428001460004601504010ea014cb010aa001660014600106018ac0130b0164a0124a0016600046000a05888d3888d,
  0x5880d3880d0170a0150a010ea012cb010aa00166001460012600106188ad008ac0130b0164a0144a144280016600146000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad,
  0x18ac0305038c8d2088d0088c000010014600106188ad008ac0130b0144a0124a1442800146000460002058cad48cad38cad18cad098ad188ad008ac0130b0164a0124a0016600046000a05888d3888d,
  0x3446d2c46d0446c0150b0130b010cb00106018ac58c8d40c8d0164a0104a001660004600025018ac58c8d0164a0124a001660004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad,
  0x40c8d0164a0104a00166000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad008ac0002039cad09cad188ad008ac0000100106018ac40c8d0124a0104a00046000003c46d,
  0x1048d0108d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a000252088d0088c0000100106188ad008ac40c8d0124a0104a00046000010012600106188ad008ac58c8d,
  0x2c46d0446c0130b010cb00106000ac00025012eb504ad180ad000ac0000001cad504ad180ad000ac090300164a0144a144280016600146000461008d0008c000005148d0148d1008d0008c000005048d,
  0x5b86d5386d4386d0386c2b84d0384c012eb010eb00ecb000e6210ad010ac00020124ad290ad210ad010ac000003dc6d35c6d2dc6d05c6c0172b0170b016cb00166180ad000ac000003c46d3446d,
  0x384c010eb00ecb000e62108d0108c000201248d2908d2108d0108c000250144a0124a1442800146000461008d0008c00013000003c46d3446d2c46d0446c0130b010cb010ab00106294ad210ad010ac,
  0x10ad000ac00000504ad104ad010ad000ac00000514ad014ad100ad000ac018300130b012cb001260108c000003c46d3446d2c46d0446c010cb010ab001062948d2108d0108c000004386d0386c2b84d,
  0x18cc03050012eb504ad180ad000ac0000001cad504ad180ad000ac000002948d3cc6d34c6d2cc6d04c6c0172b0144a144280014600046100ad000ac00000514ad014ad100ad000ac00000504ad104ad,
  0x1460004600000018cc2948d3cc6d34c6d2cc6d04c6c0164a001660004601524012aa0164a0144a144280016600146001260004600000184cd018cd018cc00000184cd018cd018cc00000184cd018cd,
  0x386c4b84d2b84d0384c010eb00ecb000e6008cc0002018ccd098cd188cd008cc0002009ccd18ccd098cd188cd008cc0002009ccd188cd008cc00000018cc2948d3cc6d34c6d2cc6d04c6c0144a14428,
  0x2cc6d04c6c0144a1442800146000460000058ccd18ccd098cd188cd008cc2948d3cc6d34c6d2cc6d04c6c0164a001660004601524012aa0164a0144a1442800166001460012600046000004b86d4386d,
  0x18cd018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc030500172b180ad000ac000003c46d3446d2c46d0446c010cb00106000ac00000188cd008cc2948d3cc6d34c6d,
  0x8cc00000018cc2948d3cc6d34c6d2cc6d04c6c0170b016cb0164a0004600000518cd3908d2908d34c4d04c4c3882d0152a0170b012ea016cb012aa0164a0144a1442800146001260004600000184cd,
  0x2908d34c4d04c4c3882d0152a0170b012ea016cb012aa0164a0144a1442800146001260004600001188cd008cc0002018ccd098cd188cd008cc0002009ccd18ccd098cd188cd008cc0002009ccd188cd,
  0x460001300000008cc2948d3cc6d34c6d2cc6d04c6c0144a1442800146000460000018ccd098cd188cd008cc2948d3cc6d34c6d2cc6d04c6c0170b016cb0164a000460000009ccd388cd188cd3908d,
  0x88c000251888d0088c0002058c8d48c8d18c8d0988d1888d0088c0002009c8d58c8d48c8d18c8d0988d1888d0088c0002059c8d49c8d09c8d1888d0088c060500164a0144a0124a144280016600146,
  0x150a010ea010aa0016600146001060130b010cb001062088d0088c00025012eb2088d0088c000200a48d58c8d2088d0088c000005a86d5286d4a86d0286c3ac4d32c4d0284c012ab00cab000a658c8d,
  0x384c000e61888d0088c0002018c8d0988d1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d3888d1888d0088c0605000e8a0e808000e60004000040000a05888d3888d5880d3880d0170a,
  0x25018ac000450152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050001261888d0088c000000386c2b84d,
  0x16600086208ad008ac000450168a00166001460010600086208ad008ac0130b000200a4ad208ad008ac000000306c2b04d0304c012cb000c6008ac000000286c3ac4d32c4d0284c012ab000a6008ac,
  0x88c000251888d0088c0002018c8d0988d1888d0088c00025001060130b0108a0014600086208ad008ac000a05888d3888d0172a012ea012ca012aa0016600126001060152b0150b0130b0168a0108a,
  0x18ad018ac00000184ad598ad518ad018ad018ac030500168a001660014600106000862088d0088c000200a48d2088d0088c000000306c2b04d0304c000c60088c000000286c3ac4d32c4d0284c000a6,
  0x2009cad18cad098ad188ad008ac0002009cad588ad388ad188ad008ac000250170b018ac000250150b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad,
  0x108a00166000862088d0088c000250170b188ad008ac0002018cad098ad188ad008ac0004500126188ad008ac0130b000000386c2b84d0384c010eb000e6188ad008ac0002018cad098ad188ad008ac,
  0x250130b018ac0002500000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad018ad018ac000250002500025000250002500040044ac01250001060150b0168a,
  0x286c3ac4d32c4d0284c010ab000a65848d5048d1008d0008c000000148d5848d5008d1008d0008c01890001060168a0108a00166001460008600025001060108a00146000862088d0088c00001018ac,
  0x1cad180ad000ac00000584ad184ad018ad500ad000ac030900130b1008d0008c00025010eb5848d5048d1008d0008c000004306d0306c2b04d0304c010cb000c65848d5048d1008d0008c000004286d,
  0x98ad018ac0002058cad18cad098ad018ac00000584ad504ad184ad018ad180ad000ac00000584ad504ad184ad018ad180ad000ac0000001cad584ad504ad184ad018ad180ad000ac0000059cad51cad,
  0x188d1808d0008c0000059c8d51c8d01c8d1808d0008c000005848d1848d0188d5008d0008c000004386d0386c2b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad,
  0x504ad100ad000ac00000014ad584ad500ad100ad000ac028900130b1808d0008c000005848d5048d1848d0188d1808d0008c000005848d5048d1848d0188d1808d0008c0000001c8d5848d5048d1848d,
  0x18cad098ad018ac00025012eb010eb584ad504ad100ad000ac000004306d0306c2b04d0304c012cb010cb000c6584ad504ad100ad000ac000004286d0286c3ac4d32c4d0284c012ab010ab000a6584ad,
  0x988d0088c0002009c8d1888d0088c0605000e6a000e60008000080000004386d0386c2b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad,
  0x146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac050500166a0146a001660014600126000661888d0088c0002009c8d1888d0088c0002018c8d,
  0x8ac0130b000000386c33c4d2bc4d5b84d5384d0384c012eb000e6208ad008ac000000286c5a84d5284d3a84d0284c012ab000a6208ad008ac000250172b018ac000003d44d3544d2d44d0544c0152b,
  0x146a0126a00146000661888d0088c0002018c8d0988d1888d0088c000003dc4d35c4d2dc4d05c4c0172b00166208ad008ac000003d44d3544d2d44d0544c0152b00146208ad008ac0002500106208ad,
  0x184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050001062088d0088c000000386c33c4d2bc4d0384c000e62088d0088c000000286c3a84d0284c000a62088d0088c00025,
  0x8ac000250166a0146a00166001460012600066188ad008ac0130b0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac000450150b00146018ac000450130b018ac,
  0x18ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac030502088d0088c000250130b0146a0126a0014600066188ad008ac0002018cad098ad188ad,
  0x146a0126a00066188ad008ac000003d44d3544d2d44d0544c001460152b0166a0146a001660012600066188ad008ac0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025,
  0x88c0002009c8d1888d0088c000250088c0002018c8d0988d0088c0002009c8d1888d0088c060500166a0146a0126a001660014600066000452088d0088c000003d44d3544d2d44d0544c001460152b,
  0x18ac00000184ad018ad018ac03050001062088d0088c0130b000252088d0088c000000286c5a84d5284d4a84d0284c012ab000a62088d0088c0002009c8d1888d0088c0002009c8d18c8d0988d1888d,
  0x3880d0150a010ea010ca010aa00146001060170b018ac000003d44d3544d2d44d0544c0152b0150b00146018ac000003cc4d34c4d2cc4d04c4c00126018ac00000184ad018ad018ac00000184ad018ad,
  0x188ad008ac000010016600146000c6000a65888d0170a0150a010ca010aa001660014600106010eb008ac0002018cad098ad008ac0002009cad188ad008ac000010016600146000e6000c6000a63888d,
  0x6000060000003dc4d35c4d2dc4d05c4c0172b001662088d0088c000003d44d3544d2d44d0544c0152b001462088d0088c0002009cad188ad008ac0002009cad18cad098ad188ad008ac0002009cad
]
private def s3 : State := State.mk 5 19347538941616099608908018 16735088306740099349917855138097897521917709 9747372273435448515160051 25821255692 606428013 49085307757 296300826683961802803 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 5), (0, 3, 0), (0, 2, 1)]
private def w3 : List Nat := [
  0xc070012cb010cb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c0883038c0d30c0d0102a0001800031,
  0x126000450108b00106000000306c00c8b000c600045012501890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050082300002020ccd0a0cd020cc,
  0x5192d5808d5008d3cc4d34c4d04c4c5882d5082d0172a0152a012aa001660014600126012eb001260192c00020040ec010eb001060192c000001852d0192d0192c000001852d0192d0192c0004500045,
  0x584ad0162a00166000260990d1890d0090c000010016600146000e6000a65890d5090d5808d5008d5882d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c000250192c000005992d,
  0x306c00c8b000c600045012502090d0090c00020040ec001062090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab000a62090d0090c00025,
  0x1890d0090c06050000250192c00045001260192c00020040ec001060192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c000450004500126000250108b001060004500000,
  0x5882d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c000003a0cd0386c3882d00e8b000e61890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d,
  0x2090d0090c000e600000028ec0286c0284c012ab010ab00cab000a62090d0090c00025584ad0162a00166000260990d1890d0090c00001001660014600106000e6000a65890d5090d44ced5808d5008d,
  0x251890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050584ad0162a0016600026000452090d0090c00045000e6040ec001062090d0090c000e0,
  0xa62090d0090c0002018d0d0990d1890d0090c000251890d0090c00001001660014600106000e6000a644ced04cec5808d5008d5082d3882d0172a0152a012ea012aa0016600146001261890d0090c,
  0x58ec0172b0170b016cb001662090d0090c000250146b2090d0090c00025040ec001062090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab,
  0xecb020cc000130016600026000000386c0384c012eb010eb00ecb000e6210ed010ec00020124ed414ed294ed210ed010ec000004d8ed5008d35c4d05c4c3882d016ea012ea016aa012aa0016600126,
  0x410cd290cd010cc00025584ad0162a00166000260a0cd020cc0002020ccd0a0cd000010172a0152a0166a0146a001660014600066000a65808d5008d5882d5082d012aa001660014600126012eb010eb,
  0x45000e6040ec00020040ec00630120cd210cd0010600045120cd210cd010cc00000120cd210cd0306c0304c000c6000000286c0284c012ab010ab00cab000a6120cd210cd010cc00020214cd120cd,
  0x290cd5808d5008d5882d5082d3882d0172a0152a012ea012aa00166001460012600025040ec584ad0162a001660002600045000e6040ec00020040ec00020040ec00025040ec584ad0162a0016600026,
  0x3082d0172a012ea012ca012aa00166001260152b00126188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050180ad000ac0162a001660002600013000a0390cd,
  0x14ab012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc000010016600126000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc0000100166000e6000c6000a65808d3882d,
  0x20124ad414ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450150b00106208cd008cc000000306c0304c014cb012cb010cb000c6208cd008cc000000286c0284c,
  0xcc090300150b00146020ac0002020cad0a0ad00025010cb020ac0002020cad0a0ad020ac0c0701008d0008c0162a0016600026000130016600026000000306c0304c012cb010cb000c6210ad010ac,
  0x126000e6000c6000a63a0ad320ad014ea014ca014aa001460152b0130b180cd000cc0000100126000e6000a63a0ad0152a014ea014aa00146014cb010cb584cd180cd000cc0000001ccd584cd180cd,
  0xa0ad020ac00001000e6000c6000a63a0ad320ad0130b014ea014ca014aa0014600126010cc0152b000000306c0304c014cb010cb000c6210cd010cc00020124cd414cd294cd210cd010cc0000100166,
  0x1260152b0130b00126120ad010ac00045120ad210ad0150b0010600025120ad210ad010ac000000286c0284c014ab010ab000a6120ad210ad010ac00020214ad120ad410ad290ad010ac0002020cad,
  0x100ad000ac018300130b001260108c000000306c0304c010cb000c62108d0108c000201248d4148d2948d2108d0108c0001300013000a0390ad310ad290ad3882d3082d0172a012ea012ca012aa00166,
  0x150b00146020cc0002020ccd0a0cd00025012cb010cb020cc0002020ccd0a0cd020cc0c0700152b100ad000ac0162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x10600025012cb120cd210cd010cc000004a86d0286c4a84d0284c014ab012ab010ab000a6120cd210cd010cc0002020ccd0a0cd020cc00001000e6000c6000a63a0cd320cd014ea014ca014aa00146,
  0x4b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec0605000a30012cb010cb180ad000ac0000001cad180ad000ac000130001300045120cd210cd0150b,
  0x5990d5190d2908d3cc4d34c4d04c4c5882d5082d0172a0152a012aa00166001460012600020040cc010eb001060190c000001850d0190d0190c000001850d0190d0190c05050012eb188ed008ec,
  0x2090d0090c00020040cc010eb001062090d0090c000004b06d0306c4b04d0304c00ecb000c62090d0090c00000028cc4a86d0286c4a84d0284c012ab010ab00eab00cab000a62090d0090c000250190c,
  0x284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed3908d2908d5882d5082d3882d0172a0152a012ea012aa001660014600126188ed00025,
  0x3050208ed008ec00020040cc00106208ed008ec000004b86d0386c4b84d0384c012eb010eb00ecb000e6208ed008ec000004b06d0306c4b04d0304c000c6208ed008ec00000028cc4a86d0286c4a84d,
  0x4b04d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c0004500020040cc001060190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c,
  0x8ec060500000100146504ad0152b0142a000260990d1890d0090c000a05890d5090d3908d2908d5882d3882d0172a0152a012ea012aa00166001261890d00025012eb1890d0090c000004b06d0306c,
  0x3882d0172a0152a012ea012aa001660014600126188ed000004b86d0386c012eb00e8b000e6188ed008ec000004b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed,
  0xc6208ed008ec000004a8cd028cc4a86d0286c4a84d0284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed44ccd3908d2908d5882d5082d,
  0x190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c03050208ed008ec00045000e64c0cd040cc00106208ed008ec000e0208ed008ec000e6000004b06d0306c4b04d0304c,
  0x388ed4b86d0386c012eb00e8b000e61890d0090c000004b06d0306c4b04d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c0002500025000e64c0cd040cc00106,
  0x188ed008ec06050584ad0162a00166000260000100146504ad0152b0142a000260990d1890d0090c000a05890d5090d44ccd3908d2908d5882d3882d0172a0152a012ea012aa00166001261890d00000,
  0x44ccd04ccc3908d2908d5082d3882d0172a0152a012ea012aa001660014600126188ed00025012eb188ed008ec000004b06d0306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced,
  0x208ed008ec000004b06d0306c4b04d0304c000c6208ed008ec000004a8cd028cc4a86d0286c4a84d0284c012ab010ab00cab000a6208ed008ec0002018ced098ed188ed008ec00025188ed008ec000a0,
  0x100cd000cc0000100166001264d8cd058cc0172b0170b016cb00166208ed008ec000250146b208ed008ec000254c0cd040cc00106208ed008ec000004b86d0386c4b84d0384c012eb010eb00ecb000e6,
  0x188cd008cc0002009ccd188cd008cc060500152b180ad000ac0162a0016600026000250152b100cd000cc584ad0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd,
  0x8cc00001000e6000c6000a6014ea014ca014aa001460150b00146008cc000a03908d3108d2908d3882d3082d0172a012ea012ca012aa0016600126188cd00025012cb188cd008cc0002018ccd098cd,
  0x8cc000450150b00106208cd008cc000004b06d0306c4b04d0304c014cb012cb010cb000c6208cd008cc000004a86d0286c4a84d0284c014ab012ab010ab000a6208cd008cc0002018ccd098cd188cd,
  0x8c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c088300162a0142a001660014600026000130016600026000250172b208cd008cc01504014ea014ca014aa00146208cd,
  0x8ac0002018cad098ad188ad008ac0004500126188ad008ac0130b00045188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c000005848d5048d1048d0108d1008d,
  0x450150b00146018cc000450130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000106208ad008ac00045208ad008ac000000286c0284c010ab000a6208ad,
  0x504ad180ad000ac090301008d0008c00045208ad008ac0002018ccd098cd188cd008cc0004500126188cd008cc0130b00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc,
  0x188cd008cc0002500126188cd008cc00025188cd008cc000000306c0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad,
  0x3880d0170a0150a010ea010aa001660014600106208cd008cc0130b010cb00025208cd008cc000000306c0304c000c6208cd008cc000000286c0284c012ab00cab000a6208cd008cc0002018ccd098cd,
  0x2020d2d0a12d0212c0c070000001050d0110d0110c000001050d0110d0110c048700003208430082300130b000ac000250152b014cb00146208cd008cc00001001660014600126000e6000a6388cd,
  0x1854d0194d0194c000001854d0194d0194c05050001260003300000028ec028cc0286c0284c012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000000306c0304c012cb010cb000c60212c,
  0xa05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c00000,
  0xa05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c,
  0x12ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c000a05994d2912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2096d0096c00045001062096d0096c00106,
  0x12ca012aa00166001260152b2094d0094c00045001062094d0094c00106000a02912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2094d0094c00000028ec028cc0286c0284c,
  0x112c000001052d0112d0112c08870000000306c0304c012cb010cb000c60210c0002020d0d0a10d0210c00020050ec050cc0152b0150b001460110c00013000a02912d5808d3882d3082d0172a012ea,
  0x1854d0194d0194c000001854d0194d0194c05050001260003300000028ec028cc0286c0284c012ab010ab000a61212d2112d0112c00020050ec050cc0152b0150b001460112c000001052d0112d,
  0x96c000a05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c,
  0x96c000a05994d5194d2912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d,
  0x94c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c000a05994d2912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2096d,
  0x20d0d0a10d0210c00013000a02912d5808d3882d3082d0172a012ea012ca012aa00166001260152b2094d0094c000a02912d5808d5008d3882d0172a0152a012ea012aa001660014600126012cb2094d,
  0x92c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050001260190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c050500003200020,
  0x12cb00c6b000c62092d0092c000004a8ed028ec028cc0286c4a84d0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045012eb0092c000004b04d0304c012cb00c8b000c61892d,
  0x28ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012eb2092d0092c000004b04d0304c3080d,
  0x306c0304c012cb010cb000c6210ed010ec0003200020124ed294ed210ed010ec00032000452090d0090c00045001062090d0090c000452090d0090c000000304c3080d00c6b000c62090d0090c00000,
  0x18d2d0992d1892d0092c0002009d2d1892d0092c06050001260190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c0505000032000330843000000,
  0xc6b000c62092d0092c00000028ec4a8cd028cc0286c4a84d0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045012eb0092c000000306c012cb00c8b000c61892d0092c00020,
  0x28ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012eb2092d0092c000000306c3080d012cb,
  0x10cc00020124cd294cd210cd010cc0003300020124ed294ed210ed010ec0003200033000452090d0090c00045001062090d0090c000452090d0090c000000306c3080d00c6b000c62090d0090c00000,
  0x18ccd098cd188cd008cc0002009ccd188cd008cc060500130b00106210ad010ac000000306c0304c012cb000c6210ad010ac00020124ad294ad210ad010ac000000306c0304c012cb010cb000c6210cd,
  0x184ed018ed018ec0305000045010cb208cd008cc000004286d0286c0284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc0004500126188cd008cc00045010cb188cd008cc00020,
  0x9ced188ed008ec000a0388cd308cd390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001060152b0150b00146018ec0004500126018ec00000184ed018ed018ec00000184ed018ed018ec,
  0x208cd008cc0002018ced098ed188ed008ec0004500126188ed008ec000a0388cd390ad290ad3880d0170a0150a010ea010aa001660014600106010cb188ed008ec0002018ced098ed188ed008ec00020,
  0x8ac0130b00045010cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac06050001062108d0108c000000306c0304c000c62108d0108c000201248d2948d2108d0108c000450150b,
  0x184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000045010cb208ad008ac000004286d0286c0284c010ab000a6208ad008ac0002018cad098ad188ad008ac0004500126188ad,
  0x8ac0002018ccd098cd188cd008cc0004500126188cd008cc0130b00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450150b00146018cc000450130b018cc00000,
  0x9ccd188cd008cc060500130b100ad000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac01830001260108c000450150b208ad,
  0x8cc00045012cb208cd008cc000004a86d0286c4a84d0284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc00045188cd00045012cb188cd008cc0002018ccd098cd188cd008cc00020,
  0xa6388cd308cd580ad3880d3080d0170a010ea010ca010aa00166001060152b0150b00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000106208cd,
  0x16600146000e6000a6388cd580ad500ad3880d0170a0150a010ea010aa001660014600106012cb010cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec0000100166000e6000c6,
  0x18ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac000450152b208cd008cc0002018ced098ed188ed008ec00045188ed00001,
  0xc6208cd008cc000004a86d0286c4a84d0284c012ab00cab000a6208cd008cc0002018ccd098cd188cd008cc00025188cd00025012eb188cd008cc000004b06d0306c4b04d0304c000c6008cc00020,
  0xac000250152b014cb00146208cd008cc00001000e6000a6388cd3880d0170a0150a010ea010aa001660014600106208cd008cc0130b010cb00025012eb208cd008cc000004b06d0306c4b04d0304c,
  0x92c00045012cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200c3000a300130b,
  0x50cc0152b0150b001460190c000450152b2092d0092c00045001062092d0092c00045012cb2092d0092c00000028ec028cc0286c4a84d0284c012ab010ab000a62092d0092c0002018d2d0992d1892d,
  0x14cb001460192c00045000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c05050012cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000204d0ed050ec,
  0x10ea010aa001660014600106010cb001062092d0092c00025012eb2092d0092c00000028ec028cc4a86d0286c4a84d0284c012ab010ab00cab000a62092d0092c000204d0ed050ec050cc0152b0150b,
  0x1460192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c050501890d000250152b2092d0092c000010016600146000e6000c6000a63892d580ad500ad3880d0170a0150a,
  0x2092d0092c000a03890d3908d2908d3882d0172a0152a012ea012aa001660014600126012cb2092d0092c00000028ec028cc0286c0284c012ab010ab000a62092d0092c00020050ec050cc0152b0150b,
  0x33000330003300033000330002004870000320002018d0d0990d1890d0090c000a03890d3090d3908d3108d2908d3882d3082d0172a012ea012ca012aa00166001260152b2092d0092c0004500106,
  0x4a86d0286c4a84d0284c012ab010ab000a61212d2112d0112c0003300033000330003300033000200887000033000004b04d0304c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c00033,
  0x504ed104ed010ed100ed000ec0003200000594ed514ed014ed100ed000ec000320002020d0d0a10d0210c0001300033000003210d4b04d0304c012cb000c61212d2112d0112c000004a8ed028ec028cc,
  0x1852d0192d0192c000001852d0192d0192c0305000033000c00190c0002018d0d0990d0190c0002018d0d0990d0190c00033000330003300033000330003300020028900003200c3000000584ed,
  0x2094d0094c0002018d4d0994d1894d0094c00045012eb1894d0094c000000306c012cb00c8b000c61894d0094c0002018d4d0994d1894d0094c06050000001852d0192d0192c000001852d0192d0192c,
  0x150b001460192c000450152b2094d0094c00045001062094d0094c00045012eb0094c000000306c3080d012cb00c6b000c62094d0094c00000028ec4a8cd028cc0286c4a84d0284c012ab010ab000a6,
  0x2018d0d0990d0190c0002018d2d0992d1892d0092c00045012eb1892d0092c000004b06d0306c012cb00c8b000c61892d0092c0002018d2d0992d1892d0092c000204d0ed050ec4d0cd050cc0152b,
  0x2112d0112c0003300033000330003300033000200887000033000004b06d0306c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c000330003300033000330003300033000200487000032,
  0x14ed100ed000ec00032000330002020d0d0a10d0210c0001300033000003210d4b06d0306c012cb000c61212d2112d0112c00000028ec4a8cd028cc4a86d0286c4a84d0284c012ab010ab000a61212d,
  0x584cd504cd104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed
]
private def s4 : State := State.mk 5 19347536635773090395082994 11157179748172076056826218573076352999730957 407852790851526649843 25821255692 606395245 49085340525 296300826683959672880 324597781820940991120749564527360 150994946 4064 [(0, 8, 4), (0, 9, 5)]
private def w4 : List Nat := [
  0x1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c0883038c0d30c0d28c0d0162a0142a0102a0016600146000260001800a2a0a208000a600031000120841008210,
  0x8cc000000286c0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b1008d0008c000005848d5048d1048d0108d,
  0x8cc000000286c0284c000a6208cd008cc0002018ccd098cd188cd008cc000010016600146000e6000c65808d5008d3882d3082d0172a0152a012ea012ca001660014600126188cd008cc00025188cd,
  0x146001260152b0150b014ab00146208cd008cc00025000c6040ec00020040ec00025000c6040ec00020040ec00020040ec0063000106208cd008cc000000306c0304c012cb010cb00cab000c6208cd,
  0x2108d0108c000201248d4148d2108d0108c000000286c0284c012ab010ab000a6210ad010ac00020124ad414ad210ad010ac000005808d2d46d0546c3882d3082d0172a014ea012ea014ca012ca00166,
  0x584ad504ad180ad000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac018300130b001260108c000000286c0284c010ab000a6,
  0x172a0152a012ea012ca001660014600126188cd00025012cb188cd008cc000004a86d0286c4a84d0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad,
  0x8cc000004b06d0306c4b04d0304c012cb010cb00cab000c6208cd008cc000004a86d0286c4a84d0284c000a6208cd008cc0002018ccd098cd188cd008cc00001000e6000c63908d3108d3882d3082d,
  0x388cd308cd2d46d0546c014ea014ca001460152b0150b014ab00146208cd008cc00025000c64c0ed040ec00020040ec00025000c64c0ed040ec00020040ec000204c0ed040ec0063000106208cd,
  0x286c0284c000a60090c0002009d0d1890d0090c06050012ab0146a0126a00e6a00146000e60006608270084700a0ad020ac0c070000001048d0108d0108c000001048d0108d0108c088700001200020,
  0xb00d3080d00c2b000c62090d0090c000450990d0090c0002009d0d0990d1890d0090c0002009d0d1890d0090c0002009d0d0990d1890d0090c00025320ad0306c3082d00c8b000c60990d0090c00000,
  0x66000452090d0090c001402090d0090c00045001062090d0090c0130b010ab00000038ec038cc0386c0384c012eb00eab000e62090d0090c000010162a0142a00e2a0e20800166000e6000260306c,
  0x990d0090c0002009d0d0990d1890d0090c000400090c012ab001260002009d0d0990d1890d0090c000000286c0284c000a60090c0002009d0d1890d0090c060500146a00e6a00c6a00146000e6000c6,
  0x150d1010d0010c02890012ab0126a00e6a00c6a000e6000c600066000252090d0090c001402090d0090c00045001062090d0090c010ab00000030ec030cc0306c0304c00cab000c62090d0090c00025,
  0x451010d0010c000455080d0142b001461010d0010c00020048ec048cc001261010d0010c00000030ec030cc0306c0304c012cb00cab000c61010d0010c000000286c0284c000a61010d0010c00000,
  0x990d0190c000455108d0144b001460990d0190c00020048ec048cc001260190c00000030ec030cc0306c0304c012cb00cab000c60990d0190c000000286c0284c000a60190c0002018d0d0990d0190c,
  0x284c000a6008ec0002009ced188ed008ec06050012ab0146a0126a00e6a00146000e6000660001300013000e6000c6000660001300146000e6000c6000660001300146000e600066000000001300045,
  0x3080d00c2b000c6208ed008ec00045098ed008ec0002009ced098ed188ed008ec0002009ced188ed008ec0002009ced098ed188ed008ec00000320ad0304c3082d00c8b000c6098ed008ec000000286c,
  0x60500146a00e6a00c6a00146000e6000c60006600045208ed008ec00140208ed008ec0004500106208ed008ec0130b010ab00000038cc0386c0384c012eb00eab000e6208ed008ec000000304c0b00d,
  0x306c0304c00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec00040008ec012ab001260002009ced098ed188ed008ec000000286c0284c000a6008ec0002009ced188ed008ec,
  0xa0ad020ac0001300013000e6000c6000660001300146000e6000c6000660001300146000e60006600013000000001300025208ed008ec00140208ed008ec0004500106208ed008ec010ab00000030cc,
  0x450126a00e6a00c6a000e6000c600066098cd188cd008cc0002009ccd188cd008cc00045018cc00140018cc00045018cc00045018cc00000184cd018cd018cc00000184cd018cd018cc030500144b,
  0x146a00e6a00c6a00146000e6000c6000660c0700108c0001300013000130001300013000000001300045098cd008cc00140008cc0004500e6a00c6a00a6a00126000e6000c6000a600066188cd008cc,
  0x25100cd000cc000450152b014ab0148b00146100cd000cc000450130b010ab100cd000cc00000104cd010cd100cd000cc00000104cd010cd100cd00000104cd010cd000cc08830012ab0a0ad020ac,
  0x4a86d0286c4a84d0284c000a6008ec0002009ced188ed008ec0605000126000450130b010ab00106210cd010cc000000306c0304c012cb00cab000c6210cd010cc00000210cd0286c0284c000a600013,
  0x5882d5082d3882d3082d0172a0152a012ea012ca0016600146001260130b0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c050500002009ced098ed188ed008ec00000,
  0x588ed410cd390cd310cd5908d5882d4082d3882d3082d0172a0150b0130a012ea012ca0016600126250ad520ad0152b0148b0142b001460190c000c0000a6588ed510cd390cd310cd5908d2cc6d04c6c,
  0x310cd5908d2cc6d04c6c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126001062090d0090c0130b010ab000004b06d0306c0304c012cb00cab000c62090d0090c000250190c000c0,
  0x8ec0130b010ab000004b06d0306c4b04d0304c012cb00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec000252090d0090c001402090d0090c000c0000a6588ed510cd390cd,
  0x60500a0ad0130b0001300001000e6000c65908d5882d4082d3882d3082d0130a012ea012ca00166001261508d5108d0144b00146210cd010cc00025208ed008ec00140208ed008ec0004500106208ed,
  0x450142b018ec0004500106018ec00000184ed018ed018ec00000184ed018ed018ec0505000126008cc000450146a00e6a00c6a00146000e6000c600066098cd188cd008cc0002009ccd188cd008cc,
  0x146b208ed008ec000010016600146000e6000c6000a6588cd508cd388cd308cd5908d2cc6d04c6c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126012ab208ed008ec00045018ec,
  0x184ed018ed018ec03050208cd008cc00045098cd008cc0004500e6a00c6a00a6a000e6000c6000a600066098cd188cd008cc00045208ed008ec0004500e6a00c6a00a6a000e6000c6000a600066,
  0x10016600146000e6000c6000a6598ed5908d2cc6d04c6c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126012ab00126018ec00045010ab00106018ec00000184ed018ed018ec,
  0x12ca001660014600126012ab00126008ec000000286c0284c000a6012ab010ab00cab0146a00e6a00a6a00146000e600066098ed188ed008ec0002009ced188ed008ec00045018ec000450142b018ec,
  0xa6012ab010ab00e6a00c6a00a6a000e6000c600066098ed188ed008ec000010016600146000e6000c6000a6588ed508ed388ed308ed5908d2cc6d04c6c5882d5082d3882d3082d0172a0152a012ea,
  0x13000450144b0a0ad020ac00e6a00c6a00a6a000e6000c6000a60006600045208cd008cc0004500e6a00c6a00a6a000e6000c6000a6000660146b208cd008cc00045098ed008ec000000286c0284c,
  0x142b00146018ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac030500148b0108c0001300013000e6000c6000a600066000130001300146000e6000c6000660001300000,
  0x146098ad008ac0004500e6a00c6a00a6a00126000e6000c6000a600066188ad008ac000450126a00e6a00c6a000e6000c600066098ad188ad008ac0002009cad188ad008ac00045018ac000455082d,
  0x1300013000130001300013000130000000c701206d0206c00012000003946d3146d2946d2146d1206d0206c00012000130001300013000130001300013000000001300045098ad008ac000455082d,
  0x1300013000e6000c60006600013000e6000c60006600013000e6000660001300000084700a0ad020ac00013000130001300013000130000004470000001048d0108d0108c000001048d0108d0108c,
  0x172a0130a012ea012ca00166001260152b012ab00126120cd010cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc012ab0146a0126a00e6a000e60006600020214cd120cd010cc,
  0xc60006600020214cd120cd010cc0001300013000e6000c6000a60006600013000e6000c600066000130000008470001460a0ad020ac00013000c0590cd410cd390cd310cd5882d4082d3882d3082d,
  0x13000e6000c6000660001300000084700108c00013000130004500126120cd010cc0152b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0152b0126a00e6a00c6a000e6,
  0xc6000660001300000084700108c0001300045120ad210ad00045014ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a60006600013,
  0xe6000c6000a60006600045120ad210ad0150b00045014ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6,
  0x5948d5148d0148d1008d0008c0883038c0d30c0d28c0d0162a0142a0102a0016600146000260001800a2a0a208000a60003100012084100001300013000450152b00126120ad010ac00e6a00c6a00a6a,
  0x8cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b1008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c00000,
  0x98cd188cd008cc000010016600146000e6000c65808d5008d3882d3082d0172a0152a012ea012ca001660014600126188cd008cc00025188cd008cc000000286c0284c000a6008cc0002009ccd188cd,
  0xc6040ec00020040ec00020040ec00025000c6040ec00020040ec0063000106208cd008cc000000306c0304c012cb010cb00cab000c6208cd008cc000000286c0284c000a6208cd008cc0002018ccd,
  0x284c012ab010ab000a6210ad010ac00020124ad414ad210ad010ac000005808d2d44d0544c3882d3082d0172a014ea012ea014ca012ca0016600146001260152b0150b014ab00146208cd008cc00025,
  0x100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac018300130b001260108c000000286c0284c010ab000a62108d0108c000201248d4148d2108d0108c000000286c,
  0x12cb188cd008cc000004a86d0286c4a84d0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac00000584ad504ad104ad010ad,
  0xc6208cd008cc000004a86d0286c4a84d0284c000a6208cd008cc0002018ccd098cd188cd008cc00001000e6000c63908d3108d3882d3082d0172a0152a012ea012ca001660014600126188cd00025,
  0x150b014ab00146208cd008cc00025000c64c0ed040ec00020040ec000204c0ed040ec00025000c64c0ed040ec00020040ec0063000106208cd008cc000004b06d0306c4b04d0304c012cb010cb00cab,
  0x24500188c000001848d0188d0188c000001848d0188d0188c00013000130001300013000130001300000014501206d0206c00012000130002000000388cd308cd2d44d0544c014ea014ca001460152b,
  0xe6000c6000a60004600045010ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000,
  0x2009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c0001300045098ad188ad0150b000450130b00126188ad008ac00e4a00c4a00a4a,
  0x130000004450098ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c600046,
  0x10ab00106208cd008cc0124a00e4a00c4a000e6000c60004600025012cb208cd008cc010ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046,
  0x12ca0016600126012ab208cd008cc0130b0104a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000126188ad008ac00013000450130b,
  0x108d0108c0887000012084100001300013000130004500106208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5882d5082d3882d3082d0172a0152a012ea,
  0xc8b000c60990d0090c000000286c0284c000a60090c0002009d0d1890d0090c06050012ab0146a0126a00e6a00146000e60006608470082700a0ad020ac0c070000001048d0108d0108c000001048d,
  0xe20800166000e6000260304c0b00d3080d00c2b000c62090d0090c000450990d0090c0002009d0d0990d1890d0090c0002009d0d1890d0090c0002009d0d0990d1890d0090c00025320ad0304c3082d,
  0xe6a00c6a00146000e6000c600066000452090d0090c001402090d0090c00045001062090d0090c0130b010ab00000038ec038cc0386c0384c012eb00eab000e62090d0090c000010162a0142a00e2a,
  0xcab000c62090d0090c000250990d0090c0002009d0d0990d1890d0090c000400090c012ab001260002009d0d0990d1890d0090c000000286c0284c000a60090c0002009d0d1890d0090c060500146a,
  0x284c000a61010d0010c000000150d1010d0010c02890012ab0126a00e6a00c6a000e6000c600066000252090d0090c001402090d0090c00045001062090d0090c010ab00000030ec030cc0306c0304c,
  0x190c0002018d0d0990d0190c000451010d0010c000455080d0142b001461010d0010c00020048ec048cc001261010d0010c00000030ec030cc0306c0304c012cb00cab000c61010d0010c000000286c,
  0xe6000660000000013000450990d0190c000455108d0144b001460990d0190c00020048ec048cc001260190c00000030ec030cc0306c0304c012cb00cab000c60990d0190c000000286c0284c000a6,
  0xc6098ed008ec000000286c0284c000a6008ec0002009ced188ed008ec06050012ab0146a0126a00e6a00146000e6000660001300013000e6000c6000660001300146000e6000c6000660001300146,
  0x208ed008ec000000306c0b00d3080d00c2b000c6208ed008ec00045098ed008ec0002009ced098ed188ed008ec0002009ced188ed008ec0002009ced098ed188ed008ec00000320ad0306c3082d00c8b,
  0x8ec0002009ced188ed008ec060500146a00e6a00c6a00146000e6000c60006600045208ed008ec00140208ed008ec0004500106208ed008ec0130b010ab00000038cc0386c0384c012eb00eab000e6,
  0x208ed008ec010ab00000030cc0306c0304c00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec00040008ec012ab001260002009ced098ed188ed008ec000000286c0284c000a6,
  0x184cd018cd018cc030500144b0a0ad020ac0001300013000e6000c6000660001300146000e6000c6000660001300146000e60006600013000000001300025208ed008ec00140208ed008ec0004500106,
  0xc6000a600066188cd008cc000450126a00e6a00c6a000e6000c600066098cd188cd008cc0002009ccd188cd008cc00045018cc00140018cc00045018cc00045018cc00000184cd018cd018cc00000,
  0xcc08830012ab0a0ad020ac0146a00e6a00c6a00146000e6000c6000660c0700108c0001300013000130001300013000000001300045098cd008cc00140008cc0004500e6a00c6a00a6a00126000e6,
  0x210cd0286c0284c000a60001300025100cd000cc000450152b014ab0148b00146100cd000cc000450130b010ab100cd000cc00000104cd010cd100cd000cc00000104cd010cd100cd00000104cd010cd,
  0x9ced098ed188ed008ec000004a86d0286c4a84d0284c000a6008ec0002009ced188ed008ec0605000126000450130b010ab00106210cd010cc000000306c0304c012cb00cab000c6210cd010cc00000,
  0x390cd310cd5908d2cc4d04c4c5882d5082d3882d3082d0172a0152a012ea012ca0016600146001260130b0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c0505000020,
  0x2090d0090c000250190c000c0588ed410cd390cd310cd5908d5882d4082d3882d3082d0172a0150b0130a012ea012ca0016600126250ad520ad0152b0148b0142b001460190c000c0000a6588ed510cd,
  0xc0000a6588ed510cd390cd310cd5908d2cc4d04c4c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126001062090d0090c0130b010ab000000306c4b04d0304c012cb00cab000c6,
  0x208ed008ec0004500106208ed008ec0130b010ab000004b06d0306c4b04d0304c012cb00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec000252090d0090c001402090d0090c,
  0x8cc0002009ccd188cd008cc060500a0ad0130b0001300001000e6000c65908d5882d4082d3882d3082d0130a012ea012ca00166001261508d5108d0144b00146210cd010cc00025208ed008ec00140,
  0x12ab208ed008ec00045018ec000450142b018ec0004500106018ec00000184ed018ed018ec00000184ed018ed018ec0505000126008cc000450146a00e6a00c6a00146000e6000c600066098cd188cd,
  0xa6a000e6000c6000a6000660146b208ed008ec000010016600146000e6000c6000a6588cd508cd388cd308cd5908d2cc4d04c4c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126,
  0x18ec00000184ed018ed018ec00000184ed018ed018ec03050208cd008cc00045098cd008cc0004500e6a00c6a00a6a000e6000c6000a600066098cd188cd008cc00045208ed008ec0004500e6a00c6a,
  0x45018ec000450142b018ec000010016600146000e6000c6000a6598ed5908d2cc4d04c4c5882d5082d3882d3082d0172a0152a012ea012ca001660014600126012ab00126018ec00045010ab00106,
  0x3882d3082d0172a0152a012ea012ca001660014600126012ab00126008ec000000286c0284c000a6012ab010ab00cab0146a00e6a00a6a00146000e600066098ed188ed008ec0002009ced188ed008ec,
  0x98ed008ec000000286c0284c000a6012ab010ab00e6a00c6a00a6a000e6000c600066098ed188ed008ec000010016600146000e6000c6000a6588ed508ed388ed308ed5908d2cc4d04c4c5882d5082d,
  0xe6000c600066000130000000013000450144b0a0ad020ac00e6a00c6a00a6a000e6000c6000a60006600045208cd008cc0004500e6a00c6a00a6a000e6000c6000a6000660146b208cd008cc00045,
  0x8ac00045018ac000455082d0142b00146018ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac030500148b0108c0001300013000e6000c6000a600066000130001300146,
  0x45098ad008ac000455082d00146098ad008ac0004500e6a00c6a00a6a00126000e6000c6000a600066188ad008ac000450126a00e6a00c6a000e6000c600066098ad188ad008ac0002009cad188ad,
  0xc7000012006101204d0204c000003944d3144d2944d2144d1204d0204c00013000003946d3146d2946d2146d1206d0206c0001200013000130001300013000130001300013000130000000013,
  0xe6000c60006600013000e6000660001300000084700a0ad020ac00013000130001300013000130000004470000001048d0108d0108c000001048d0108d0108c000130001300013000130001300013,
  0x152b012ab00126120cd010cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc012ab0146a0126a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013,
  0x1300013000e6000c6000a60006600013000e6000c600066000130000008470001460a0ad020ac00013000c0590cd410cd390cd310cd5882d4082d3882d3082d0172a0130a012ea012ca0016600126,
  0x84700108c00013000130004500126120cd010cc0152b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0152b0126a00e6a00c6a000e6000c60006600020214cd120cd010cc,
  0x1300045120ad210ad00045014ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000,
  0x210ad0150b00045014ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000084700108c,
  0x1848d0188d0188c000001848d0188d0188c0001300013000130001300013000130000001450000120001300013000450152b00126120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045120ad,
  0x4600045010ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c00000,
  0x8ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c0001300045098ad188ad0150b000450130b00126188ad008ac00e4a00c4a00a4a000e6000c6000a6,
  0x98ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad,
  0x8cc0124a00e4a00c4a000e6000c60004600025012cb208cd008cc010ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004450,
  0x12ab208cd008cc0130b0104a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000126188ad008ac00013000450130b010ab00106208cd,
  0x12000130001300013000130004500106208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5882d5082d3882d3082d0172a0152a012ea012ca0016600126,
  0x6600013000e6000660001300000082700a0ad020ac00013000130001300013000130000004270000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000a70,
  0x126120cd010cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc012ab0146a0126a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c6,
  0xe6000c6000a60006600013000e6000c600066000130000008270001460a0ad020ac00013000c0590cd410cd390cd310cd5882d4082d3882d3082d0172a0130a012ea012ca00166001260152b012ab,
  0x13000130004500126120cd010cc0152b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0152b0126a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013,
  0x120ad210ad00045014ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000082700108c,
  0x45014ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000082700108c0001300045,
  0x188c000001848d0188d0188c0001300013000130001300013000130000001250000120001300013000450152b00126120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045120ad210ad0150b,
  0x10ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000022500188c000001848d0188d,
  0x1300013000e6000c6000a60004600013000e6000c6000460001300000022500188c0001300045098ad188ad0150b000450130b00126188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045,
  0x8ac0002009cad188ad008ac000130001300013000130001300000022500001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac00013,
  0xe4a00c4a000e6000c60004600025012cb208cd008cc010ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004250098ad188ad,
  0x8cc0130b0104a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000425000126188ad008ac00013000450130b010ab00106208cd008cc0124a,
  0x1300013000130004500106208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5882d5082d3882d3082d0172a0152a012ea012ca0016600126012ab208cd,
  0x13
]
private def s5 : State := State.mk 5 5316911983197715557779661216784339186 16756866373680096650392293345389597575065357 4954465441510512464422899 25821255692 1680464749 49085307757 591448731863316709459 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w5 : List Nat := [
  0x104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002050c8d30c8d18c8d0988d1888d0088c0002051c8d31c8d09c8d1888d0088c0605000e2a0e208000e6,
  0x5384d3384d2b84d0384c012eb010eb000e6000cc00000014cd100cd000cc00000014cd100cd000cc01890000ac0162a0142a1442800166001460002600000014ad104ad010ad100ad000ac00000014ad,
  0x180cd000cc0000001ccd184cd018cd180cd000cc0000001ccd500cd180cd000cc00000184cd018cd580cd500cd000cc00025000cc00000014cd100cd000cc000450130b00126000cc000002b86d0386c,
  0x903000126000ac00025180cd000cc000003d44d3544d2d44d0544c0152b0150b00146180cd000cc000450130b00126000cc000450130b00106000cc00000184cd018cd180cd000cc00000184cd018cd,
  0x504ed184ed018ed018ec050500130b000cc0162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc,
  0x130004500106208ed008ec000002b86d0386c5384d3384d2b84d0384c012eb010eb012ab00eab000e630ced28ced208ed008ec000250172b0170b00166018ec00000504ed184ed018ed018ec00000,
  0x10cc00020124cd394cd210cd010cc00025180cd000cc30c0d0130b0142a0102a144280014600026000003d44d3544d2d44d0544c0152b0150b00146180cd000cc30c0d0130b0162a0102a0016600026,
  0x10cc0130b0162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb000c6394cd210cd010cc000003ac6d32c6d0286c3ac4d5284d3284d0284c012ab000a6394cd210cd,
  0x162a0102a001660002600025210cd010cc30c0d0130b0142a0102a144280014600026000250152b0150b00106594cd414cd394cd210cd010cc30c0d0130b0162a0102a00166000260004500106210cd,
  0x3ac6d32c6d0286c3ac4d5284d3284d0284c012ab000a6394ad210ad010ac00020124ad394ad210ad010ac00025000ac30c0d0142a0102a14428001460002600000594ad014ad100ad000ac30c0d,
  0x414ad394ad210ad010ac30c0d0162a0102a00166000260004500106210ad010ac0130b0162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb000c6394ad210ad010ac,
  0x28cad20cad0a0ad020ac000002b06d0306c3b44d5304d2b04d0304c016cb000c6020ac0c0700988d1888d0088c00025210ad010ac30c0d0142a0102a144280014600026000250150b0130b00106594ad,
  0x210ad010ac00020214ad120ad390ad010ac00013000130002530c0d0172b0130b0142a0102a144280014600126000260a0ad020ac00025001260172b0130b0142a0122a1442800146000260a0ad00020,
  0x5304d2b04d0304c016cb010cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc09030210ad000002b86d0386c5384d3384d2b84d0384c016eb000e6210ad010ac00040214ad120ad,
  0x26000010012600106180cd000cc30c0d0170b0142a0102a144280014600026000010016600146001060170b0012600106000cc0172b0130b0142a0122a144280014600026000002b06d0306c3b44d,
  0x210cd010cc000003ac6d32c6d0286c3ac4d5284d3284d0284c016ab010ab000a6394cd210cd010cc000250170b001660000100166001460012600106180cd000cc30c0d0172b0170b0130b0122a0102a,
  0x40214ad120ad210ad010ac00025210cd00001001660012600106394cd210cd010cc30c0d0172b0170b0130b0122a0102a00026000002b06d0306c3b44d5304d2b04d0304c016cb010cb000c6394cd,
  0x20ac000002b06d0306c3b44d5304d2b04d0304c010cb000c6020ac0c070001062088d0088c000002b86d0386c5384d3384d2b84d0384c00eab000e630c8d28c8d2088d0088c0002500166210ad010ac,
  0x166001460002600000014cd104cd010cd100cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc08830001260a0ad020ac0130b0002028cad20cad0a0ad,
  0x450162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed000ec09030000450162a0142a14428,
  0x10ab000a6394ed210ed010ec00020124ed394ed210ed010ec00001000c6180ed000ec30c8d28c8d30c0d0142a1442800146000260000100146000c6180ed000ec30c8d28c8d30c0d0162a0016600026,
  0x162a0016600026000450162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d32c6d0286c3ac4d5284d3284d0284c012ab,
  0x2600000594cd014cd100cd000cc30c8d28c8d30c0d0162a001660002600001000c6210ed010ec30c8d28c8d30c0d0142a14428001460002600001000c6594ed394ed210ed010ec30c8d28c8d30c0d,
  0xc6394cd210cd010cc000003ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a6394cd210cd010cc00020124cd394cd210cd010cc00001000c6000cc30c8d28c8d30c0d0142a1442800146,
  0x142a14428001460002600001000c6594cd394cd210cd010cc30c8d28c8d30c0d0162a0016600026000450162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb,
  0x10cc04870000002b86d0386c5384d3384d2b84d0384c010eb000e6210ad010ac00040214ad120ad210ad010ac00020214ad120ad390ad010ac000130001300001000c6210cd010cc30c8d28c8d30c0d,
  0x10c0903000000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc00000104cd010cd,
  0x162a0122a001660002600045001260010c0162a0142a14428001660014600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d,
  0x32c6d0286c3ac4d5284d3284d0284c012ab010ab000a63950d2110d0110c00025001261810d0010c0142a0122a144280014600026000003d44d3544d2d44d0544c0152b0150b00146001261810d0010c,
  0x170a010ea010ca010aa00166001060152b0150b001265950d3950d2110d0110c0162a0122a0016600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c63950d2110d0110c000003ac6d,
  0x32c6d0286c3ac4d5284d3284d0284c012ab010ab000a6394ed210ed010ec00025000ec00000014ed100ed000ec00025001262110d0110c0142a0122a144280014600026000a0580ed3088d2888d3080d,
  0x10cc000003d44d3544d2d44d0544c0150b00146010cc00025210ed010ec000450150b394ed210ed010ec000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d,
  0x1ced180ed000ec00000014ed100ed000ec000250172b0130b00126000ec0002500000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec018300170b,
  0x304c010cb000c6020cc000250000100146180ed000ec000250172b0130b00126180ed000ec00025000002b06d0306c3b44d5304d2b04d0304c016cb010cb000c6180ed000ec0000001ced180ed000ec,
  0x100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830001260a0cd020cc0130b0002028ccd20ccd0a0cd020cc000002b06d0306c3b44d5304d2b04d,
  0x2b06d0306c3b44d5304d2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c09030000450162a0142a1442800166001460002600000014ed104ed010ed,
  0x3950d2110d0110c00001000c61810d0010c30c8d28c8d30c0d0142a1442800146000260000100146000c61810d0010c30c8d28c8d30c0d0162a0016600026000450162a0142a14428001660014600026,
  0x2110d0110c30c8d28c8d30c0d0162a0016600026000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c63950d2110d0110c000003ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a6,
  0x28c8d30c0d0142a14428001460002600000594ed014ed100ed000ec30c8d28c8d30c0d0162a001660002600001000c62110d0110c30c8d28c8d30c0d0142a14428001460002600001000c65950d3950d,
  0x26000002b06d0306c3b44d5304d2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a6394ed210ed010ec00001000c6000ec30c8d,
  0x170b210ad010ac00040214ad120ad210ad010ac000130001300001000c6210ed010ec30c8d28c8d30c0d0142a14428001460002600001000c6594ed394ed210ed010ec30c8d28c8d30c0d0162a00166,
  0x106000e6000c6000a6390ad001660172b0130b00126000cc0002500000014cd104cd010cd100cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830,
  0x2b06d0306c3b44d5304d2b04d0304c016cb010cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc000a0390ad0172a016ea016ca016aa0016600000014cd100cd000cc0000100146,
  0x2088d000010014600106000e6016ea010eb000e6000c6000a6390ad001660000100146180cd000cc00001001460012600106000e6000c6000a6390ad001660172b0130b00126180cd000cc0002500000,
  0x2028ced20ced0a0ed020ec00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6020ec0c0700005202450018ac00000504ad184ad018ad018ac00000504ad184ad018ad018ac03050,
  0x10c0142a1442800166001460002600000430cd030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c090300a0ed0130b00106,
  0x10c30c8d28c8d0142a0122a14428001460002600000450cd050cc3d44d3544d2d44d0544c0152b0150b014ab012ab010ab00146001261810d0010c30c8d28c8d0122a001660002600045001261810d,
  0x2b04d0304c012cb010cb000c63950d2110d0110c00000428cd028cc3ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a63950d2110d0110c000201250d3950d2110d0110c00001001261810d,
  0x1660014600026000000152d1052d0112d1012d0012c000000152d1052d0112d1012d0012c000001052d0112d0012c000000152d1012d0012c018302110d00000430cd030cc2b06d0306c3b44d5304d,
  0x1d2d1812d0012c0000001d2d1812d0012c00001001260012c30c8d28c8d0142a0122a144280014600026000005952d0152d1012d0012c30c8d28c8d0122a001660002600045001260012c0142a14428,
  0x146001261812d0012c30c8d28c8d0122a001660002600045001261812d0012c0142a1442800166001460002600000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c61812d0012c00000,
  0x1265950d3950d2110d0110c30c8d28c8d0122a001660002600001001261812d0012c30c8d28c8d0142a0122a14428001460002600000050cc3d44d3544d2d44d0544c0152b0150b014ab012ab010ab,
  0x3384d2b84d0384c012eb010eb000e6210ed010ec00040214ed120ed210ed010ec00020214ed120ed390ed010ec000130001300001001262110d0110c30c8d28c8d0142a0122a14428001460002600001,
  0x450130b001261810d0010c00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c09030210ed000002b86d0386c5384d,
  0x3950d2110d0110c00000028cc3ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a63950d2110d0110c000251810d0010c00000050cc3d44d3544d2d44d0544c0152b0150b001461810d0010c,
  0x254088d0108b00106000250002500c30210ed010ec00040214ed120ed210ed010ec000252110d0110c000253950d2110d0110c00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6,
  0x110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c000010012600106000c6000a60172a0170a016ca016aa0016600025000254880d0126b00126,
  0x14600126000c6000a60170a001660172b0130b001260010c000402c4cd044cc518ad5080d3080d0150a010ea010ca0014600106000c6000a60172a001660170b0130b001060010c000000150d1050d,
  0x304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed000ec090300005201704016ca016aa00166000000150d1010d0010c000003088d2cc6d04c6c3a02d0152a012ea012ca,
  0x150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c088300130b00126180ed000ec00000030cc2b06d0306c3b44d5304d2b04d,
  0x110c000201250d3950d2110d0110c00001001060010c30c0d0142a0102a144280014600026000005950d0150d1010d0010c30c0d0102a001660002600045001060010c0142a14428001660014600026,
  0x26000004b0cd030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000e6000c63950d2110d0110c000004a8cd028cc32c6d0286c3ac4d5284d3284d0284c012ab010ab000e6000a63950d2110d,
  0x150b00146180ed000ec00001001060110c30c0d0142a0102a1442800146000260000100106000e65950d3950d2110d0110c30c0d0102a001660002600025001062110d0110c0142a144280016600146,
  0x210ed010ec00000028cc32c6d0286c3ac4d5284d3284d0284c012ab010ab000e6000a6394ed210ed010ec00020124ed394ed210ed010ec00025180ed000ec00000050cc3d44d3544d2d44d0544c0152b,
  0x150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c018300130b00106210ed010ec00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000e6000c6394ed,
  0x10c30c8d28c8d0142a0122a144280014600026000005950d0150d1010d0010c30c8d28c8d0122a001660002600045001260010c0142a14428001660014600026000000150d1050d0110d1010d0010c,
  0x1261810d0010c0142a1442800166001460002600000430cd030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c0000100126,
  0xec090300005200025010ec00025000e6394ed210ed010ec00001001261810d0010c30c8d28c8d0142a0122a1442800146000260000100146001261810d0010c30c8d28c8d0122a001660002600025,
  0x1050d0110d0010c000000150d1010d0010c088300130b00126180ed000ec00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed,
  0x5950d0150d1010d0010c30c0d0162a0102a001660002600045001060010c0162a0142a14428001660014600026000000150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c00000,
  0x2110d0110c000004a8cd028cc3ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a63950d2110d0110c000201250d3950d2110d0110c00001001060010c30c0d0142a0102a144280014600026,
  0x5950d3950d2110d0110c30c0d0162a0102a001660002600025001062110d0110c0162a0142a14428001660014600026000004b0cd030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c63950d,
  0x10ec00020124ed394ed210ed010ec00025180ed000ec00000050cc3d44d3544d2d44d0544c0152b0150b00146180ed000ec00001001062110d0110c30c0d0142a0102a1442800146000260000100106,
  0x130b00106210ed010ec00000030cc2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6394ed210ed010ec00000028cc3ac6d32c6d0286c3ac4d5284d3284d0284c012ab010ab000a6394ed210ed,
  0x1660002600045001260010c0162a0142a14428001660014600026000000150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c01830,
  0x12cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c00001001260010c30c8d28c8d0142a0122a144280014600026000005950d0150d1010d0010c30c8d28c8d0162a0122a,
  0x146000260000100146001261810d0010c30c8d28c8d0162a0122a001660002600025001261810d0010c0162a0142a1442800166001460002600000430cd030cc2b06d0306c3b44d5304d2b04d0304c,
  0x520002050ccd30ccd18ccd098cd188cd008cc000520002051ccd31ccd09ccd188cd008cc0005200025210ed010ec00045394ed210ed010ec00001001261810d0010c30c8d28c8d0142a0122a14428,
  0x14ed100ed000ec08830000cc000002b06d0306c3b44d5304d2b04d0304c016cb012cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc090300172b018ac00025098cd188cd008cc,
  0x130b0162a0122a00026000250130b0016600126000ec0170b0162a0142a14428001460002600000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000,
  0x284c016ab012ab010ab000a6394ed210ed010ec00020124ed394ed210ed010ec000010016600126000ec30c8d28c8d0130b0142a0122a14428001460002600000014ed100ed000ec30c8d28c8d0170b,
  0x28c8d0130b0142a0122a144280014600026000010016600126394ed210ed010ec30c8d28c8d0170b0130b0162a0122a0002600001000c6394ed210ed010ec000003ac6d32c6d0286c3ac4d5284d3284d,
  0x3284d0284c016ab012ab000a6394cd210cd010cc00020124cd394cd210cd010cc000003d44d3544d2d44d0544c0152b00146180cd000cc0002500126180cd000cc000010016600126210ed010ec30c8d,
  0x5080d3080d0150a010ea010ca010aa00146001060170b0130b00106210cd010cc000002b06d0306c3b44d5304d2b04d0304c016cb012cb000c6394cd210cd010cc000003ac6d32c6d0286c3ac4d5284d,
  0xcc0000001ccd180cd000cc09030098ad188ad008ac0002050cad30cad18cad098ad188ad008ac0002051cad31cad09cad188ad008ac0002500166210cd010cc00025394cd210cd010cc000a0390cd,
  0x30c0d0142a0102a1442800146000260000100126000cc30c8d28c8d0172b0142a0122a144280014600026000002b06d0306c3b44d5304d2b04d0304c016cb012cb000c6180cd000cc0000001ccd180cd,
  0x210cd010cc00020124cd394cd210cd010cc000250172b00166000010014600126000c6180cd000cc30c8d28c8d30c0d0172b0130b0122a0102a000260000100146001260172b0130b00126180cd000cc,
  0x172b0130b0142a0122a144280014600026000002b06d0306c3b44d5304d2b04d0304c016cb012cb000c6394cd210cd010cc000003ac6d32c6d0286c3ac4d5284d3284d0284c016ab012ab000a6394cd,
  0x1300025210cd000010012600106000c6414cd394cd210cd010cc30c8d28c8d30c0d0172b0130b0122a0102a00026000010012600106210cd010cc30c8d28c8d
]
private def s6 : State := State.mk 5 5316911983159029931551993083193217266 16756866373680096650382846306580849070550797 4954465441509962708609011 25821255692 1680431981 49085340525 591448731863316709459 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w6 : List Nat := [
  0x88c0605000e6a000e6000003b46d2b06d0306c3b44d5304d2b04d0304c000c60007100c2a0c208000c6000003ac6d32c6d0286c3ac4d5284d3284d0284c000a600a2a000a60003100a6a0a648000a6,
  0xac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002051c8d09c8d0988d1888d0088c0002051c8d09c8d1888d,
  0x152a012ea012aa0016600146001260130b012cb00126000cc0000033c6d2b86d0386c5384d3384d2b84d0384c012eb010eb00ecb000e6000cc00000014cd100cd000cc00000014cd100cd000cc01890,
  0x184cd018cd000cc0000001ccd184cd018cd180cd000cc0000001ccd500cd180cd000cc00000184cd018cd000cc00025000cc00000014cd100cd000cc000a0580cd5888d5088d5a02d3a02d0172a,
  0x12ea012aa0016600146001260130b012cb00126000cc000a0580cd500cd580ad5880d5080d0170a0150a010ea010aa0016600146001060130b010cb00106000cc0000001ccd184cd018cd180cd000cc,
  0x180cd000cc0000001ccd180cd000cc09030012cb00126000ac000250146a146480014600066180cd000cc000250166a0016600066180cd000cc000a0580cd500cd5888d5088d5a02d3a02d0172a0152a,
  0xe6208ed008ec000a05088d3a02d0152a012ea012aa00146001260172b018ec00000504ed184ed018ed018ec00000504ed184ed018ed018ec050500130b000cc0000001ccd180cd000cc0000001ccd,
  0x180cd000cc00013000a0388ed288ed580cd500cd5880d5080d0170a0150a010ea010aa001660014600106010cb00106208ed008ec0000033c6d2b86d0386c5384d3384d2b84d0384c012eb010eb00ecb,
  0x3ac4d5284d3284d0284c012ab00cab000a6210cd010cc00020124cd390cd210cd010cc000250146a146480014600066180cd000cc000003d44d3544d2d44d0544c0152b014cb0166a001660014600066,
  0x390cd5880d5080d0170a0150a010ea010aa001660014600106010cb00106210cd010cc0130b0000033c6d2b86d0386c5384d3384d2b84d0384c012eb00ecb000e6210cd010cc0000032c6d3a86d0286c,
  0x32c6d3a86d0286c3ac4d5284d3284d0284c012ab00cab000a6210ad010ac00020124ad390ad210ad010ac00025000ac00000014ad100ad000ac00025210cd010cc000450152b210cd010cc000a0590cd,
  0x10ac000a0590ad390ad5880d5080d0170a0150a010ea010aa001660014600106010cb00106210ad010ac0130b0000033c6d2b86d0386c5384d3384d2b84d0384c012eb00ecb000e6210ad010ac00000,
  0x172b012cb0146a14648001460012600066180ad000ac00025000ac0000001cad180ad000ac0000001cad180ad000ac0000001cad180ad000ac090300988d1888d0088c00025210ad010ac00045210ad,
  0x16eb00ecb000e6210ad010ac0000032c6d3a86d0286c3ac4d5284d3284d0284c016ab00cab000a6210ad010ac00020124ad390ad210ad010ac00025016cb00166000010014600066180ad000ac00001,
  0xecb000e62088d0088c00025210ad00025210ad010ac000a0390ad5080d4880d0150a0130a010ea010aa00146001060170b010cb00106210ad010ac0000033c6d2b86d0386c5384d3384d2b84d0384c,
  0x306c000c6000003b06d2b06d0306c000c607ed0012cb001260a0ad020ac0130b0002038cad28cad20cad0a0ad020ac0c070010cb001062088d0088c0000033c6d2b86d0386c5384d3384d2b84d0384c,
  0x2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d,
  0x10cd100cd000cc00000104cd004cc010cd00000014cd014cc100cd000003b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b44d5304d,
  0x4cc180cd000cc0000001ccd004cc180cd000cc0000001ccd004cc180cd00025000cc00000014cd014cc100cd000cc000c0000cc000c0000cc00000104cd004cc010cd000cc00000014cd104cd004cc,
  0x9ccd01ccc188cd008cc0002009ccd01ccc188cd000010146a146480014600066180cd000cc000010016600126001060152b0150b0166a0016600066180cd000cc000c0000cc000c0000cc0000001ccd,
  0x106000a6208cd008cc012ab010ab000010146a146480014600066188cd008cc000010016600126001060152b0150b0166a0016600066188cd008cc000c0008cc0002009ccd01ccc188cd008cc00020,
  0x2888d3a42d5a02d5880d5080d0170a0150a010aa00166001460012600106012eb010eb208cd008cc000003888d32c6d0286c3284d0284c5a02d3a02d5880d5080d0170a0150a010ea001660014600126,
  0x104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc0487000040394ad214ad120ad210ad010ac00020394ad214ad120ad010ac00013000130001300013000a0,
  0x10ec00025000ec00000014ed100ed000ec000a0580ed590ad390ad3888d2888d5880d5080d0170a0150a010ea010aa00166001460010600000104ed010ed000ec00000014ed104ed010ed100ed000ec,
  0x166001060150b210ed010ec0000033c6d2b86d0386c5384d3384d2b84d0384c012eb010eb00ecb000e6210ed010ec0000032c6d3a86d0286c3ac4d5284d3284d0284c012ab010ab00cab000a6210ed,
  0x20cc0130b0002038ccd28ccd20ccd0a0cd020cc000250170b010cc000003d44d3544d2d44d0544c0150b014cb00146010cc00025210ed010ec000a0590ad390ad3888d2888d5880d0170a010ea010aa,
  0x2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c6000003b06d2b06d0306c000c607ed0012cb001260a0cd,
  0x3b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b44d5304d2b04d0304c000c6000003b06d,
  0x180ed00025000ec00000014ed014ec100ed000ec000c0000ec000c0000ec00000104ed004ec010ed000ec00000014ed104ed004ec010ed100ed000ec00000104ed004ec010ed00000014ed014ec100ed,
  0x14600066180ed000ec000010016600126001060152b0150b0166a0016600066180ed000ec000c0000ec000c0000ec0000001ced004ec180ed000ec0000001ced004ec180ed000ec0000001ced004ec,
  0x188ed008ec000010016600126001060152b0150b0166a0016600066188ed008ec000c0008ec0002009ced01cec188ed008ec0002009ced01cec188ed008ec0002009ced01cec188ed000010146a14648,
  0x106012eb010eb208ed008ec000003888d32c6d0286c3284d0284c5a02d3a02d5880d5080d0170a0150a010ea00166001460012600106000a6208ed008ec012ab010ab000010146a146480014600066,
  0x504ad184ad018ad018ac030502088d000250170b210ad010ac00040394ad214ad120ad210ad010ac00013000130001300013000a02888d3a42d5a02d5880d5080d0170a0150a010aa001660014600126,
  0x172a0152a012ea012aa0016600146001260130b012cb00126180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc09030018ac00000504ad184ad018ad018ac00000,
  0x12ab010ab00cab000a6210cd010cc00020124cd390cd210cd010cc00025180cd000cc000003d44d3544d2d44d0544c0152b0150b014cb00146180cd000cc000a0580cd500cd3888d2888d5a02d3a02d,
  0x10ea010aa0016600146001060130b010cb00106210cd010cc0000033c6d2b86d0386c5384d3384d2b84d0384c012eb010eb00ecb000e6210cd010cc0000032c6d3a86d0286c3ac4d5284d3284d0284c,
  0x106000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec01830210cd010cc000a0590cd390cd598ad518ad5880d5080d0170a0150a,
  0x1000ec00000580ed3888d2888d34c6d04c6c5a02d3a02d0172a012ea012aa00166001260152b0130b012cb00126000ec000a0580ed598ad5880d0170a010ea010aa00166001060150b0130b010cb,
  0x14cd100cd000cc018300172b018ac00025210cd010cc00001180ed000ec001200152b0130b012cb00126180ed000ec0000001ced180ed000ec0000001ced180ed000ec0000001ced180ed000ec,
  0x1ccd180cd000cc00025016cb00166000cc00000014cd100cd000cc00025012cb00126000cc00025000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc,
  0x8ac0000100146180cd000cc000a0500cd4088d3888d2888d4202d3a02d0152a0130a012ea012aa0014600126012cb00126180cd000cc00025000cc0000001ccd180cd000cc0000001ccd180cd000cc,
  0x100ad000ac00000014ad100ad000ac01890012eb0988d0088c0002051c8d09c8d1888d0088c060500126a0001300025098ad188ad008ac0002051cad09cad098ad188ad008ac0002051cad09cad188ad,
  0xa0580ad5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac000004b86d2b86d0386c5384d3384d2b84d0384c00ecb000e6000ac00000014ad100ad000ac00000014ad,
  0x184ad018ad000ac0000001cad184ad018ad180ad000ac0000001cad500ad180ad000ac00000184ad018ad000ac00025000ac00000014ad100ad000ac000003cc6d34c6d2cc6d04c6c012cb00126000ac,
  0xac000250166a0016600066180ad000ac0000001cad180ad000ac000a0580ad500ad5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac00000184ad018ad000ac00000,
  0xac0000001cad500ad180ad000ac00000184ad018ad000ac030902088d0088c000250146a1464800146000660988d1888d0088c0002051c8d09c8d0988d1888d000010146a146480014600066180ad,
  0x1cad180ad000ac000a0580ad500ad38c0d5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac00000184ad018ad00000184ad018ad000ac0000001cad184ad018ad180ad,
  0x32c6d4a86d0286c3ac4d5284d3284d0284c012ab00eab00cab000a6018ac0002018cad518ad098ad018ac000010146a146480014600066180ad000ac00025014eb0166a0016600066180ad000ac00000,
  0x18ac00025098ad018ac000003cc6d34c6d2cc6d04c6c012eb012cb00126098ad018ac00000098ad4b86d2b86d0386c5384d3384d2b84d0384c012eb00ecb000e60002018cad098ad018ac000003ac6d,
  0x150a010ea010aa00166001460010600000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac018300130b010cb001062088d0088c00025098ad,
  0x1000cc0000001ccd180cd000cc0000001ccd180cd000cc09030000ac00000014ad100ad000ac000003cc6d34c6d2cc6d04c6c012cb00126000ac000a0580ad3888d2888d5880d5080d3880d0170a,
  0x12ab010ab00cab000a6210cd010cc00020124cd210cd010cc000010014600066180cd000cc0000001ccd180cd000cc000a0580cd500cd3888d2888d5080d3880d0170a0150a010ea010aa0014600106,
  0x10ea010aa001060150b210cd010cc000a0590cd390cd3888d2888d5080d3880d0170a0150a010ea010aa001460010600001000e6210cd010cc000003ac6d32c6d4a86d0286c3ac4d5284d3284d0284c,
  0x170a0150a010ea010aa001660014600106000a02888d5880d5080d0170a0150a010aa001660014600106010eb000ac0000001cad180ad000ac0000001cad180ad000ac000a03888d2888d3880d0170a,
  0x146a146480014600066180ad000ac000003d44d3544d2d44d0544c0152b0150b014cb0166a001660014600066180ad000ac0000001cad180ad000ac000a0580ad500ad3888d2888d5880d5080d3880d,
  0x148d1048d0108d1008d0008c000001048d0108d0008c000000148d5808d1008d0008c088300166a0146a1464800166001460006600013000002088d3cc6d34c6d2cc6d04c6c012cb0012600025,
  0x1000cc00000014cd100cd000cc00000014cd100cd000cc018900130b012cb00126000ac00025010eb000ac0000001cad180ad000ac0000001cad180ad000ac090300008c000001048d0108d0008c,
  0xcc00000184cd018cd000cc00000184cd018cd000cc0000001ccd184cd018cd180cd000cc0000001ccd180cd000cc0000100166000cc00000014cd100cd000cc01524012ea012aa001660014600126,
  0xa6210ad010ac00020124ad590ad210ad010ac0000001cad180ad000ac0000001cad180ad000ac0000001ccd180cd000cc0000001ccd180cd000cc01504010ea010aa001660014600106010cb00106,
  0x544c0150b014cb00146210ad010ac000005b86d5386d2b86d0386c5384d3384d2b84d0384c010eb00ecb000e6210ad010ac000003ac6d32c6d5a86d5286d0286c3ac4d5284d3284d0284c010ab00cab,
  0x14cd100cd000cc018900130b000ac00025012eb000ac0000001cad180ad000ac0000001cad180ad000ac09030012cb001260008c00025210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d,
  0x1ccd184cd018cd180cd000cc0000001ccd180cd000cc0000100166000cc00000014cd100cd000cc01504010ea010aa001660014600106010cb00106000cc00001000cc00000014cd100cd000cc00000,
  0x10ac0000001cad180ad000ac0000001cad180ad000ac0000001ccd180cd000cc0000001ccd180cd000cc01524012ea012aa00166001460012600000184cd018cd000cc00000184cd018cd000cc00000,
  0x10aa001660014600106010cb00106210ad010ac0130b00001000e6210ad010ac000003ac6d32c6d5a86d5286d0286c3ac4d5284d3284d0284c012ab00cab000a6210ad010ac00020124ad590ad210ad,
  0x108c000201248d5908d2108d0108c000250008c000000148d1008d0008c000250172b210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b014cb00146210ad010ac01504010ea,
  0xac01830010cb001062108d0108c000005b86d5386d2b86d0386c5384d3384d2b84d0384c00ecb000e62108d0108c000003ac6d32c6d5a86d5286d0286c3ac4d5284d3284d0284c00cab000a62108d,
  0x14ad100ad000ac01504010ea010aa0016600146001060130b012cb00126000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad580ad100ad,
  0x1504010ea010aa0016600146001060130b012cb00126000ac00001001660014600106010eb000ac0000001cad180ad000ac0000001cad180ad000ac015040130a010ea010aa00146001060170b000ac,
  0x1008d0008c0883038c0d30c0d0102a0001800060000252108d0108c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c014cb001462108d0108c0000001cad180ad000ac0000001cad180ad000ac,
  0x90300130b001260008c0162a0142a14428001660014600026000001048d0108d0008c000000148d1048d0108d1008d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d,
  0x10eb584ad504ad180ad000ac000004b06d2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6584ad504ad180ad000ac0000001cad584ad504ad180ad000ac0000001cad584ad504ad180ad000ac,
  0x10cb00106000c6594ad414ad210ad010ac000003ac6d32c6d4a86d0286c3ac4d5284d3284d0284c012ab010ab00106000a6594ad414ad210ad010ac00020124ad594ad414ad210ad010ac00025012eb,
  0x5948d0148d1008d0008c0130b0162a0122a0016600026000004b86d2b86d0386c5384d3384d2b84d0384c012eb010eb000e6210ad010ac000004b06d2b06d0306c3b44d5304d2b04d0304c012cb,
  0x1000e6048ac000004b06d2b06d0306c012cb000c6048ac000c6000003ac6d32c6d4a86d0286c000a6048ac00020048ac000202c8ad048ac00630001260008c0130b0142a0122a144280014600026,
  0x10ab00106000a64148d2108d0108c000201248d4148d2108d0108c00001000e6048ac000003b44d5304d2b04d0304c012cb000c6048ac000c6000003ac4d5284d3284d0284c000a6048ac00020048ac,
  0x2b86d0386c5384d3384d2b84d0384c010eb000e62108d0108c000002b06d0306c3b44d5304d2b04d0304c010cb00106000c64148d2108d0108c000003ac6d32c6d0286c3ac4d5284d3284d0284c,
  0x4a86d0286c014ea014ca0146a00146000a6448ad4c0ad040ac00020448ad4c0ad040ac000204c0ad2c0ad040ac006300152b0150b00126001065948d4148d2108d0108c0130b0162a0122a0016600026,
  0x284c014ea014ca0146a00146000a6448ad4c0ad040ac00020448ad4c0ad040ac00001000e6448ad4c0ad040ac000004b06d2b06d0306c000c6448ad4c0ad040ac000c6000003908d3ac6d32c6d5286d,
  0x2c8ad048ac00630001262108d0108c0130b0142a0122a14428001460002600001000e6448ad4c0ad040ac000003b44d5304d2b04d0304c000c6448ad4c0ad040ac000c6000003908d3ac4d5284d3284d,
  0x48ac000c6000003ac4d5284d3284d0284c000a6048ac00020048ac00001000e6048ac000004b06d2b06d0306c012cb000c6048ac000c6000003ac6d32c6d4a86d0286c000a6048ac00020048ac00020,
  0x108d1008d0008c000005848d1048d0108d0008c000005948d0148d1008d0008c08830001260162a0142a0122a1442800166001460002600001000e6048ac000003b44d5304d2b04d0304c012cb000c6,
  0xac0000001cad584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b0008c000005848d1048d0108d0008c000000148d5848d1048d0108d1008d0008c000000148d5848d1048d,
  0x12ab010ab000a6594ad210ad010ac00020124ad594ad210ad010ac00025012eb010eb584ad504ad180ad000ac000004b06d2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6584ad504ad180ad,
  0x5384d3384d2b84d0384c012eb010eb000e6210ad010ac000004b06d2b06d0306c3b44d5304d2b04d0304c012cb010cb000c6594ad210ad010ac000003ac6d32c6d4a86d0286c3ac4d5284d3284d0284c,
  0x3b44d5304d2b04d0304c012cb000c65948d2108d0108c000003ac6d32c6d4a86d0286c3ac4d5284d3284d0284c012ab000a65948d2108d0108c000201248d5948d2108d0108c000004b86d2b86d0386c,
  0x1660014600106000a6448ad048ac00020048ac000202c8ad048ac00630001062108d0108c0130b000004b86d2b86d0386c5384d3384d2b84d0384c012eb000e62108d0108c000004b06d2b06d0306c,
  0x106000e6448ad048ac000005908d3908d4b06d0306c3880d0170a0150a010ea012cb010aa001660014600106000c6448ad048ac000005908d3908d4a86d0286c3880d3080d0170a0150a010ea010ca,
  0x14600106000c6448ad048ac000005908d3908d0284c3880d3080d0170a0150a010ea010ca001660014600106000a6448ad048ac00020048ac000a05908d3080d0170a0150a010ca010aa0016600146,
  0x2000020000a05908d3080d0170a0150a010ca010aa001660014600106000e6448ad048ac000005908d3908d0304c3880d0170a0150a010ea012cb010aa00166
]
private def s7 : State := State.mk 5 19366430713390589013938418 16735088302196839598699880819018533745831693 4874185211301178739976179 25821255692 606690157 49085340525 591448731863316709459 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w7 : List Nat := [
  0xcc01890000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002039c8d31c8d29c8d09c8d1888d0088c0605000e4a000e60004600051,
  0x180cd000cc000450130b00126000cc000450130b00106000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00000184cd018cd000cc00045000cc000450130b00126000cc00000014cd100cd,
  0x130004500106208ed008ec000450152b018ec00000184ed018ed018ec050500130b000cc000000286c3a84d3284d0284c012ab000a6180cd000cc0000001ccd180cd000cc0903000126000ac00045,
  0x210ad010ac00020124ad210ad010ac00045000ac00045210cd010cc0004500106210cd010cc0130b000000286c3a84d3284d0284c012ab000a6210cd010cc00020124cd210cd010cc00045180cd000cc,
  0x184ad018ad180ad000ac0000001cad180ad000ac00000184ad018ad000ac030900988d1888d0088c00045210ad010ac0004500106210ad010ac0130b000000286c3a84d3284d0284c012ab000a6,
  0x450014600025014ea014ca014aa000e6000c6000a63888d3088d2888d001460152b0130b00126180cd000cc000000286c3a84d3284d0284c014ab010ab000a6180cd000cc090300150b00106000ac,
  0x152a0130b014ea014ca014aa000e6000c6000a64888d3888d3088d2888d00146210cd00045000000286c3a84d3284d0284c014ab010ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc,
  0x1062088d0088c00025098ad018ac000450152b00126098ad018ac000000286c3a84d3284d0284c014ab000a6098ad018ac00025180ad000ac000450014600045180ad000ac00025210cd010cc00025,
  0xec090300004500000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc08830001260a0ad020ac0130b000000286c3a84d3284d0284c010ab000a60a0ad020ac0c070,
  0x45000000286c3a84d3284d0284c012ab010ab000a6210ed010ec00020124ed210ed010ec00045180ed000ec00045000000286c3a84d3284d0284c012ab010ab000a6180ed000ec0000001ced180ed,
  0x214ad120ad210ad010ac00020214ad120ad010ac0001300045210cd010cc00045000000286c3a84d3284d0284c012ab010ab000a6210cd010cc00020124cd210cd010cc00045000cc00045210ed010ec,
  0x10ab000a61810d0010c0000001d0d1810d0010c0903000000014ed104ed010ed100ed000ec00000104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc0487000040,
  0x12ab010ab000a6210ed010ec00045000ec000452110d0110c000000286c3a84d3284d0284c012ab010ab000a62110d0110c000451810d0010c00045001260010c000000286c3a84d3284d0284c012ab,
  0x1ced180ed000ec00025000ec000450152b0130b00126000ec0004500000014ed104ed010ed100ed000ec00000104ed010ed000ec018300150b010cc00045210ed010ec000000286c3a84d3284d0284c,
  0x130b000000286c3a84d3284d0284c010ab000a60a0cd020cc00025180ed000ec00045000450152b0130b00126180ed000ec00045000000286c3a84d3284d0284c014ab010ab000a6180ed000ec00000,
  0x3a84d3284d0284c012ab010ab000a61810d0010c0000001d0d1810d0010c090300004500000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830001260a0cd020cc,
  0x10ec000000286c3a84d3284d0284c012ab010ab000a6210ed010ec00045000ec000452110d0110c000000286c3a84d3284d0284c012ab010ab000a62110d0110c000451810d0010c00045000000286c,
  0x14600045000e6000c6000a6001460152b0130b00126000cc0004500000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc018300150b210ad010ac0001300045210ed,
  0x1460152b0130b00126180cd000cc00045000000286c3a84d3284d0284c014ab010ab000a6180cd000cc0000001ccd180cd000cc00025000cc0000100126000e6000c6000a60152a014ea014ca014aa,
  0x28cc0286c3a84d3284d0284c012ab010ab000a60a0ed020ec0c0700005202450018ac00000184ad018ad018ac030502088d00025180cd000cc00045000e6000c6000a60014600025000e6000c6000a6,
  0x201250d2110d0110c000451810d0010c00045001261810d0010c00000428cd028cc0286c3a84d3284d0284c012ab010ab000a61810d0010c0000001d0d1810d0010c090300a0ed0130b0010600000,
  0x12c00045001260012c000000152d1052d0112d1012d0012c000001052d0112d0012c000000152d1012d0012c018302110d00000428cd028cc0286c3a84d3284d0284c012ab010ab000a62110d0110c,
  0x10ec00020214ed120ed010ec00013000452110d0110c000451812d0012c00045001261812d0012c00000028cc0286c3a84d3284d0284c012ab010ab000a61812d0012c0000001d2d1812d0012c00045,
  0xa62110d0110c000451810d0010c000450130b001261810d0010c00000028cc0286c3a84d3284d0284c012ab010ab000a61810d0010c0000001d0d1810d0010c09030210ed00040214ed120ed210ed,
  0x110d0010c000000150d1010d0010c000450004500146000454880d0126b00126000454088d0108b001060004500c30210ed010ec000452110d0110c00000028cc0286c3a84d3284d0284c012ab010ab,
  0x180ed000ec00000184ed018ed000ec0309000052000250010c001400152b0150b00146000450152b0130b001260010c000450150b0130b001060010c000000150d1050d0110d1010d0010c000001050d,
  0x284c012ab010ab000a62110d0110c000201250d2110d0110c000451810d0010c000451810d0010c00000028cc0286c3a84d3284d0284c012ab010ab000a61810d0010c09030180ed00000184ed018ed,
  0x39ccd31ccd29ccd09ccd188cd008cc000520005300053000530012600053000400005300045180ed000ec000450110c000452110d0110c000450130b001062110d0110c00000028cc0286c3a84d3284d,
  0x104ed010ed000ec00000014ed100ed000ec08830000cc000000286c3a84d3284d0284c014ab012ab000a6180cd000cc0000001ccd180cd000cc090300152b018ac00045098cd188cd008cc0005200020,
  0x286c3a84d3284d0284c014ab012ab010ab000a6210ed010ec00020124ed210ed010ec00025000ec000450150b00146000ec000450130b00126000ec00000014ed104ed010ed100ed000ec00000,
  0x3a84d3284d0284c014ab012ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc0004500126180cd000cc00025210ed010ec000000546c014ea014ca014aa001460150b00146210ed010ec,
  0x9cad188ad008ac00025210cd010cc0004500146210cd010cc00120000e6000c6000a6590cd5880d3880d3080d2880d0170a010ea010ca010aa00166001060150b0130b00106210cd010cc000000286c,
  0x450152b00146000450152b00126180cd000cc00045000cc000000286c3a84d3284d0284c014ab012ab000a6180cd000cc0000001ccd180cd000cc09030098ad188ad008ac0002039cad31cad29cad,
  0x5880d3880d3080d2880d0170a010ea010ca010aa00166001060150b0130b00106210cd010cc000000286c3a84d3284d0284c014ab012ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc,
  0x1048d0108d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c088300104a000460001300025210cd010cc00045210cd0014000126000e6000c6000a6590cd,
  0x14cd100cd000cc01890012eb180ad000ac000004a86d0286c3ac4d4284d3284d0284c012ab010ab000a6180ad000ac0000001cad180ad000ac090300130b001260008c000000148d1008d0008c00000,
  0x3444d2c44d0444c010eb00106000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00045000cc00000014cd100cd000cc000004b86d0386c4384d3384d2b84d0384c010eb000e6000cc00000,
  0xac000003c44d3444d2c44d0444c00106000ac00045180cd000cc000010016600146000c6000a6580cd500cd5808d5008d5a02d5202d0172a0152a012ca012aa001660014600126180cd000003c44d,
  0x12eb000ec00000014ed100ed000ec01890000000a0cd3c44d3444d2c44d0444c0010600045012eb0a0cd020cc000004a86d0286c3ac4d4284d3284d0284c012ab010ab000a60a0cd020cc0c070180ad,
  0x2c44d0444c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec0000001ced180ed000ec00025000ec01504014ea014ca014aa00146000ec0152b00000014ed100ed000ec00045,
  0x45012eb010eb210cd010cc00040214cd120cd210cd010cc00020214cd120cd010cc00013000130002500e6a00c6a00a6a0c6480a648000e6000c6000a600066180ed000ec00045000003c44d3444d,
  0x4a86d0286c3ac4d4284d3284d0284c012ab010ab000a6210ad010ac00020124ad210ad010ac000450172b210cd010cc00045000e6000c6000a6390cd0150a00146210cd0152b00040214cd120cd210cd,
  0x104cd010cd010cc00000104cd010cd010cc08870210ad010ac000003c44d3444d2c44d0444c00106210ad010ac000004b86d0386c4384d3384d2b84d0384c012eb010eb000e6210ad010ac00000,
  0x1850d0190d0010c000250010c000450152b00045012eb0010c000000150d1010d0010c0189000045012eb0a0ed020ec000004a86d0286c3ac4d4284d3284d0284c012ab010ab000a60a0ed020ec0c070,
  0xe6000c6000a6510cd390ad0150a001461810d0152b00045000003c44d3444d2c44d0444c001060010c000001850d0190d1810d0010c000001850d0190d1810d0010c0000001d0d1810d0010c00000,
  0x10cc01504014ea014ca014aa00146010cc0152b000450172b210ed010ec00045012eb010eb210ed010ec00040214ed120ed210ed010ec0001300013000251810d0010c01504014ea014ca014aa00146,
  0x3284d0284c010ab000a6180ad000ac0000001cad180ad000ac090300008c000450172b210cd010cc00040214cd120cd210cd00045012eb010eb210cd010cc00040214cd120cd210cd010cc000450172b,
  0x1ccd180cd000cc00025000cc00045000cc00000014cd100cd000cc000000386c4384d3384d2b84d0384c010eb000e6000cc00000014cd100cd000cc01890180ad000ac000000286c3ac4d4284d,
  0x3c44d3444d2c44d0444c00106000ac00025180cd000cc01504014ca014aa00146180cd000cc014eb00045180cd000cc000003c44d3444d2c44d0444c010eb00106000cc00000184cd018cd180cd000cc,
  0x18cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00025000cc0004500000014cd100cd000cc00045012eb000cc00000014cd100cd000cc018900130b00126180ad000ac00000,
  0x98cd188cd008cc0002031ccd29ccd09ccd188cd008cc06050180ad000ac00025180cd000cc01504014ea014ca014aa00146180cd000cc0152b000003c44d3444d2c44d0444c00106000cc00000184cd,
  0x3ac4d4284d3284d0284c010ab000a6210ad010ac00020124ad210ad010ac000130001300045208cd00025208cd008cc000450170b00166008cc00045188cd008cc00025098cd188cd0130b00025010eb,
  0x98cd188cd008cc0002031ccd29ccd09ccd188cd008cc06050210ad010ac000003c44d3444d2c44d0444c00106210ad010ac000000386c4384d3384d2b84d0384c010eb000e6210ad010ac000000286c,
  0x286c3ac4d4284d3284d0284c010ab000a62108d0108c000201248d2108d0108c000130001300045208cd00025208cd008cc00045188cd008cc00045188cd008cc00025098cd188cd0130b00025010eb,
  0x286c3ac4d4284d3284d0284c010ab000a60a0ad020ac0c0702108d0108c000003c44d3444d2c44d0444c001062108d0108c000000386c4384d3384d2b84d0384c010eb000e62108d0108c00000,
  0x1300045208cd00025098cd188cd008cc00045188cd008cc00045098cd188cd0130b000000386c4384d3384d2b84d0384c010eb000e6008cc0002031ccd29ccd09ccd188cd008cc060500a0ad020ac,
  0xcc000450152b0004500000014cd100cd000cc00045012eb000cc00000014cd100cd000cc00000014cd100cd000cc018900130b001260a0ad020ac000000a0ad3c44d3444d2c44d0444c0010600013,
  0x3908d0150a00146180cd0152b00045000003c44d3444d2c44d0444c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00000184cd018cd000cc00025,
  0x14cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830010eb210ad010ac00040214ad120ad210ad010ac000130001300025180cd000cc00045000e6000c6000a6,
  0xe6000cc000000286c3ac4d4284d3284d0284c010ab00eab000a6180cd000cc0000001ccd180cd000cc00025000cc000450130b012eb00126000cc00000014cd100cd000cc00000104cd010cd000cc,
  0x144a001460004600045210ad010ac00040214ad120ad210ad00025180cd000cc000450130b012eb00126180cd000cc000003c44d3444d2c44d0444c00106000cc000000386c4384d3384d2b84d0384c,
  0x580ad100ad000ac088300166a0146a146480016600146000660988d1888d0002051c8d31c8d29c8d09c8d0988d1888d0088c0002051c8d31c8d29c8d09c8d1888d0088c0605000e6a000e60001800071,
  0x5386d0386c5384d3384d2b84d0384c012eb010eb000e6000cc00000014cd100cd000cc01890000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x184cd018cd000cc0000001ccd180cd000cc00000184cd018cd000cc000003dc6d35c6d2dc6d05c6c0172b0170b00166000cc00000014cd100cd000cc000450130b00126000cc0000033c6d2bc6d5b86d,
  0xa6000cc0000001ccd180cd000cc0903000126000ac0000001ccd180cd000cc0000001ccd180cd000cc000450130b00126000cc000450130b00106000cc0000001ccd184cd018cd180cd000cc00000,
  0x35c6d2dc6d05c6c0172b0170b00166018ec00000184ed018ed018ec00000184ed018ed018ec050500130b000cc0000001ccd180cd000cc000005a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab,
  0x210cd010cc0000001ccd180cd000cc0000001ccd180cd000cc000130004500106208ed008ec0000033c6d2bc6d5b86d5386d0386c5384d3384d2b84d0384c012eb010eb000e6208ed008ec000003dc6d,
  0x130b0000033c6d2bc6d5b86d5386d0386c5384d3384d2b84d0384c012eb000e6210cd010cc000005a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab000a6210cd010cc00020124cd590cd390cd,
  0x124ad590ad390ad210ad010ac00025000ac00000014ad100ad000ac000250172b210cd010cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146210cd010cc0004500106210cd010cc,
  0x106210ad010ac0130b0000033c6d2bc6d5b86d5386d0386c5384d3384d2b84d0384c012eb000e6210ad010ac000005a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab000a6210ad010ac00020,
  0x180ad000ac00000184ad018ad000ac030900146a0126a1464800146000660988d1888d0088c00025210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146210ad010ac00045,
  0x1ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc00001000a6000cc090300170b0130b00106000ac0000001cad184ad018ad180ad000ac00000184ad018ad000ac0000001cad,
  0x10cc01504010ea010ca010aa001460010600001000e6210cd010cc00001000a6210cd010cc00020124cd390cd210cd010cc00100000e6000c6000a63088d2888d016ea016ca016aa001660172b00166,
  0x1660000001cad180ad000ac0000001cad180ad000ac00001000e6000c6000a6390cd3088d2888d0172a00166210cd000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146210cd,
  0x16eb012eb000e6098ad018ac000005286d4a86d3a86d0286c3ac4d5284d3284d0284c016ab012ab000a6098ad018ac0000100106000e6000c6000a63088d2888d0170a016ea016ca016aa001660172b,
  0x3d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146098ad018ac000003cc6d34c6d2cc6d04c6c0172b00126098ad018ac0000033c6d2bc6d5386d4b86d0386c5384d3384d2b84d0384c,
  0x166a0146a14648001660014600066000003a86d0286c3ac4d5284d3284d0284c010ab000a60a0ad020ac0c070001062088d0088c0000033c6d2bc6d0386c5384d3384d2b84d0384c000e62088d0088c,
  0x104cd004cc010cd00000104cd004cc010cd00013001460004500146000450014600045001460004500146000130014600045001460004500146000450014600045001460ff50001260a0ad020ac0130b,
  0x18cc00000184cd004cc018cd018cc00000184cd004cc018cd00000184cd004cc018cd000130004500146010cc0004500146010cc00000104cd004cc010cd010cc00000104cd004cc010cd010cc00000,
  0x98cd018cc00025012ab010ab098cd018cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ccd01ccc000130004500146018cc0004500146018cc00000184cd004cc018cd,
  0x546c3d44d3544d2d44d0544c0152b0150b00146214cd014cc00013000130001300000000130004500146018cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ccd01ccc,
  0x130016600066000130004500146010cc00025012eb010eb210cd010cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214cd014cc210cd010cc000003d46d3546d2d46d,
  0x88300130b010cc0166a0146a1464800166001460006600000104cd010cd010cc00000104cd010cd010cc0487000040394ad214ad120ad210ad010ac00020394ad214ad120ad010ac000130014600066,
  0x5a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab010ab000a60010c0000001d0d1810d0010c0903000000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec,
  0xe62110d0110c000005a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab010ab000a62110d0110c0000001d0d1810d0010c0000001d0d1810d0010c00045001260010c0000001d0d1810d0010c,
  0x10aa00146001060170b2110d0110c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b001462110d0110c0000033c6d2bc6d5b86d5386d0386c5384d3384d2b84d0384c012eb010eb,
  0x3384d2b84d0384c012eb010eb000e6210ed010ec000005a86d5286d3a86d0286c3ac4d5284d3284d0284c012ab010ab000a6210ed010ec000250170b000ec00000014ed100ed000ec01504010ea010ca,
  0x594cd010cc0130b0166a0126a0016600066000250170b210ed010ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146210ed010ec0000033c6d2bc6d5b86d5386d0386c5384d,
  0x10600000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec018300170b010cc0130b0146a0126a146480014600066000003d44d3544d2d44d0544c0152b0150b00146,
  0x10ca010aa00146001060000001ced180ed000ec00001000a6000ec0000001ced180ed000ec00000014ed100ed000ec000003cc6d34c6d2cc6d04c6c0172b00126000ec01504010ea010ca010aa00146,
  0x1260a0cd020cc0130b0166a0146a14648001660014600066000003a86d0286c3ac4d5284d3284d0284c010ab000a60a0cd020cc000250000001ced180ed000ec0000001ced180ed000ec01504010ea,
  0x4ec010ed010ec00000104ed004ec010ed00000104ed004ec010ed00013001460004500146000450014600045001460004500146000130014600045001460004500146000450014600045001460ff50,
  0x184ed004ec018ed018ec00000184ed004ec018ed018ec00000184ed004ec018ed00000184ed004ec018ed000130004500146010ec0004500146010ec00000104ed004ec010ed010ec00000104ed,
  0x150b0014609ced01cec098ed018ec00025012ab010ab098ed018ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ced01cec000130004500146018ec0004500146018ec,
  0x3d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214ed014ec00013000130001300000000130004500146018ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b,
  0x166a0126a00166000660001300146000660001300166000660001300025012eb010eb210ed010ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214ed014ec210ed010ec,
  0x14cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc018300170b210ad010ac0130b0146a0126a14648001460006600040594ad394ad214ad120ad210ad010ac0130b,
  0xcc0000001ccd180cd000cc01724016ea016ca016aa0016600000014cd100cd000cc000003cc6d34c6d2cc6d04c6c0172b00126000cc01504010ea010ca010aa001460010600000104cd010cd000cc,
  0x184ad018ad018ac030502088d00001000e6000c6000a6390ad0172a001660000001ccd180cd000cc0000001ccd180cd000cc01504010ea010ca010aa00146001060000001ccd180cd000cc00001000a6,
  0x10ab000a6000ec0000001ced180ed000ec090300a0cd0130b00106000003a86d0286c3ac4d5284d3284d0284c012ab010ab000a60a0cd020cc0c070018ac00000504ad184ad018ad018ac00000504ad,
  0x544c0152b0150b0166a0126a001660014600066180ed000ec000450166a0146a1464800166001460012600066180ed000ec0000001ced180ed000ec000003a86d0286c3ac4d5284d3284d0284c012ab,
  0x286c3ac4d5284d3284d0284c012ab010ab000a6210ed010ec00020124ed390ed210ed010ec000003cc6d34c6d2cc6d04c6c001260146a0126a146480014600066180ed000ec000003d44d3544d2d44d,
  0x10c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c01830210ed0000033c6d2bc6d0386c5384d3384d2b84d0384c012eb010eb000e6210ed010ec000003a86d,
  0x10c0000001d0d1810d0010c000003a86d0286c3ac4d5284d3284d0284c012ab010ab000a60010c0000001d0d1810d0010c000450010c000000150d1010d0010c00045001260010c000001050d0110d,
  0x4c6c001260146a0126a1464800146000661810d0010c000003d44d3544d2d44d0544c0152b0150b0166a0126a0016600146000661810d0010c000450166a0146a14648001660014600126000661810d,
  0x180ed000ec09030210cd00040394cd214cd120cd210cd010cc00020394cd214cd120cd010cc00013001460006600013001660006600045210ed010ec000450150b210ed010ec000003cc6d34c6d2cc6d,
  0x14600066180ed000ec000450130b0166a0146a1464800166001460012600066180ed000ec0000001ced180ed000ec000003a86d0286c3ac4d5284d3284d0284c012ab010ab000a6000ec0000001ced,
  0x3284d0284c012ab010ab000a6210ed010ec000003cc6d34c6d2cc6d04c6c001260130b0146a0126a146480014600066180ed000ec000003d44d3544d2d44d0544c0152b0150b0130b0166a0126a00166,
  0x120cd210cd010cc0130b0166a0126a001660006600045210ed010ec00045210ed010ec0000033c6d2bc6d0386c5384d3384d2b84d0384c012eb010eb000e6210ed010ec000003a86d0286c3ac4d5284d,
  0x3284d0284c016ab012ab000a6000cc0000001ccd180cd000cc090300172b018ac000003cc6d34c6d2cc6d04c6c0172b00126210cd010cc0130b0146a0126a14648001460006600040594cd394cd214cd,
  0x130b00126000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830000cc0000001ccd180cd000cc000003a86d0286c3ac4d5284d,
  0x12eb010eb000e6210ed010ec000003a86d0286c3ac4d5284d3284d0284c016ab012ab010ab000a6210ed010ec00020124ed390ed210ed010ec000450170b00166000ec00000014ed100ed000ec00045,
  0x166a0146a14648001460012600066180cd000cc00000390ed51cad05c6c016ea016ca016aa001660170b00166210ed010ec00025210ed010ec0000033c6d2bc6d0386c5384d3384d2b84d0384c016eb,
  0x3ac4d5284d3284d0284c016ab012ab000a6210cd010cc00020124cd390cd210cd010cc000003d44d3544d2d44d0544c0152b0166a0126a0014600066180cd000cc000003dc6d35c6d2dc6d05c6c00166,
  0xa6390cd5080d3080d2880d0150a010ea010ca010aa00146001060170b0130b00106210cd010cc0000033c6d2bc6d0386c5384d3384d2b84d0384c016eb012eb000e6210cd010cc000003a86d0286c,
  0x126a146480014600066098ad188ad008ac0002051cad31cad29cad09cad098ad188ad008ac0002051cad31cad29cad09cad188ad008ac0004500166210cd010cc00025210cd010cc00120000e6000c6,
  0x1848d0188d0008c000001848d0188d0008c0000001c8d1808d0008c000001848d0188d0008c030900166a0146a0126a1464800166001460006600013000003cc6d34c6d2cc6d04c6c001260172b0146a,
  0x14ed104ed010ed100ed000ec00000014ed580ed100ed000ec01830010eb000cc00000014cd100cd000cc00000014cd100cd000cc0289000000184ad018ad018ac030500130b001060008c00000,
  0x3ac4d5284d3284d0284c012ab010ab00eab000a6000ec0000100146001060170b000ec00000014ed100ed000ec000003cc6d34c6d2cc6d04c6c012eb00126000ec01504010ca010aa001660014600106,
  0x3cc6d34c6d2cc6d04c6c00126000cc0000001ced180ed000ec0000001ced180ed000ec000005b86d5386d4b86d0386c5384d3384d2b84d0384c012eb000e6000ec000005a86d5286d4a86d0286c,
  0x5a86d5286d4a86d0286c3ac4d5284d3284d0284c012ab010ab000a6098cd018cc0002018ccd318cd298cd098cd018cc000003dc6d35c6d2dc6d05c6c0172b0170b00166000cc00000014cd100cd000cc,
  0x3d44d3544d2d44d0544c0152b0150b00146098cd018cc000003cc6d34c6d2cc6d04c6c00126098cd018cc000005b86d5386d4b86d0386c5384d3384d2b84d0384c012eb010eb000e6098cd018cc00000,
  0x10ca010aa001460010600000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed580ed100ed000ec018300170b098cd018cc000003d46d3546d2d46d0546c,
  0x4a86d0286c3ac4d5284d3284d0284c016ab012ab010ab000a6000ec000003dc6d35c6d2dc6d05c6c0172b0016600000014ed100ed000ec000003cc6d34c6d2cc6d04c6c0172b00126000ec01504010ea,
  0x98ad008ac0002031cad29cad09cad188ad008ac000003dc6d35c6d2dc6d05c6c0172b0170b00166018ac0000001ced180ed0000001ced180ed000ec000010014600106010eb000ec000005a86d5286d,
  0x2cc6d04c6c00126000cc01504010ca010aa00166001460010600000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd580cd100cd000cc01830012eb010eb,
  0x5384d3384d2b84d0384c000e6000cc000005a86d5286d4a86d0286c3ac4d5284d3284d0284c012ab010ab00eab000a6000cc0000100146001060170b000cc00000014cd100cd000cc000003cc6d34c6d,
  0x1808d0008c0002031cad29cad09cad098ad188ad008ac0002031cad29cad09cad098ad188ad0000001ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc000005b86d5386d4b86d0386c,
  0xe60988d0188c000005a86d5286d4a86d0286c3ac4d5284d3284d0284c012ab000a60988d0188c0002018c8d3188d2988d0988d0188c0000001c8d1808d0008c0000001c8d1808d0008c0000001c8d,
  0x188c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b001460988d0188c000003cc6d34c6d2cc6d04c6c001260988d0188c000005b86d5386d4b86d0386c5384d3384d2b84d0384c012eb,
  0x100cd000cc00000104cd010cd000cc00000014cd580cd100cd000cc018300170b0130b00106208ad008ac00025208ad008ac0002031cad29cad09cad098ad188ad00025012eb098ad008ac060500988d,
  0x3dc6d35c6d2dc6d05c6c0172b0016600000014cd100cd000cc000003cc6d34c6d2cc6d04c6c0172b00126000cc01504010ea010ca010aa001460010600000104cd010cd000cc00000014cd104cd010cd,
  0x180cd000cc01504010ea010ca010aa0014600106000010014600106010eb000cc000005a86d5286d4a86d0286c3ac4d5284d3284d0284c016ab012ab010ab000a6000cc0000001ccd180cd000cc00000,
  0x60000600001300000208ad3cc6d34c6d2cc6d04c6c0172b001260000001ccd180cd0000001ccd180cd000cc0000001ccd
]
private def s8 : State := State.mk 5 19347536635773090395082994 11157179743628816305608244253996989223644941 703000696030879475699 25821255692 606395245 49085340525 591448731863316709459 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w8 : List Nat := [
  0x148d1008d0008c000001048d0108d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c088300104a0001800c4a000c60005100a4a000a60005100012,
  0x304c010cb000c6000cc00000014cd100cd000cc01890012cb180ad000ac000004a86d0286c3ac4d32c4d4284d0284c012ab010ab000a6180ad000ac0000001cad180ad000ac090300130b001260008c,
  0x172a0152a012aa001660014600126000003c44d3444d2c44d0444c010eb010cb00106000ec00000184ed018ed180ed000ec0000001ced180ed000ec03090012eb000cc000004b06d0306c4304d2b04d,
  0x286c3ac4d32c4d4284d0284c012ab010ab00eab00cab000a6098ed018ec0002018ced298ed098ed018ec00025180ed000ec0000001ced580ed500ed180ed5808d5008d3cc6d34c6d04c6c5a02d5202d,
  0x25098ed018ec00000598ed518ed298ed5808d5008d3cc6d34c6d04c6c5a02d5202d0172a0152a012aa001660014600126000004b06d0306c4304d2b04d0304c010cb00ecb000c6018ec000004a86d,
  0x3c44d3444d2c44d0444c010cb00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc000450164a0016600046100cd000cc00000014cd100cd000cc,
  0x180ad000ac000003c44d3444d2c44d0444c00106000ac00045180cd000cc000010016600146000e6000a6580cd500cd5808d5008d5a02d5202d3a02d0172a0152a012ea012aa001660014600126180cd,
  0x45012cb000ec00000014ed100ed000ec01890000000a0cd3c44d3444d2c44d0444c0010600045012cb0a0cd020cc000004a86d0286c3ac4d32c4d4284d0284c012ab010ab000a60a0cd020cc0c070,
  0xec0000001ced180ed000ec000003d44d3544d2d44d0544c001460152b0150b0144a00046100ed000ec01504014ea014ca014aa0164a001660014600046100ed000ec0152b00000014ed100ed000ec,
  0x120cd010cc00013000130002500e6a00c6a00a6a0a648000e6000c6000a600066180ed000ec00045000003c44d3444d2c44d0444c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed,
  0x210cd010cc00025000e6000c6000a6390cd310cd0150a0164a001660014600046120cd210cd0152b00040214cd120cd210cd00045012cb010cb210cd010cc00040214cd120cd210cd010cc00020214cd,
  0x10cb000c6210ad010ac000004a86d0286c3ac4d32c4d4284d0284c012ab010ab000a6210ad010ac00020124ad210ad010ac000003d44d3544d2d44d0544c001460172b0152b0150b0144a00046120cd,
  0xa0cd020cc000004a86d0286c3ac4d32c4d4284d0284c012ab010ab000a60a0cd020cc0c070210ad010ac000003c44d3444d2c44d0444c00106210ad010ac000004b06d0306c4304d2b04d0304c012cb,
  0x152b0144a00046100ed000ec000450164a0016600046100ed0152b00000014ed100ed000ec00045012cb000ec00000014ed100ed000ec01890000000a0cd3c44d3444d2c44d0444c0010600045012cb,
  0x180ed000ec00045180ed0152b00045000003c44d3444d2c44d0444c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec0000001ced180ed000ec00000184ed018ed000ec00045,
  0xac090300164a00166000461008d0008c000450172b0152b0144a00046120cd210cd010cc00040214cd120cd210cd00045012cb010cb210cd010cc00040214cd120cd210cd010cc000130001300045,
  0x25000cc000000306c5b04d4304d2b04d0304c010cb000c6000cc00000014cd100cd000cc01890180ad000ac000000286c3ac4d32c4d5a84d4284d0284c010ab000a6180ad000ac0000001cad180ad,
  0x3c44d3444d2c44d0444c010cb00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd580cd180cd000cc00000014cd100cd000cc00045000cc00000014cd100cd000cc,
  0x12cb000cc00000014cd100cd000cc018900130b00126180ad000ac000003c44d3444d2c44d0444c00106000ac00025180cd000cc01504014ea014aa00146180cd000cc014cb00025180cd000cc00000,
  0x3c44d3444d2c44d0444c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd580cd180cd000cc00000014cd100cd000cc0004500000014cd100cd000cc00045,
  0x5a84d4284d0284c010ab000a6210ad010ac00020124ad210ad010ac000003dc4d35c4d2dc4d05c4c0170b00166180ad000ac000450172b180cd000cc01504014ea014ca014aa00146180cd000cc0152b,
  0x4284d0284c016ab010ab000a60a0cd020cc0c070210ad010ac000003c44d3444d2c44d0444c00106210ad010ac000000306c5b04d4304d2b04d0304c010cb000c6210ad010ac000000286c3ac4d32c4d,
  0x10cb210cd010cc00040214cd120cd210cd010cc0001300013000450172b0130b001260a0cd020cc000000a0cd3c44d3444d2c44d0444c0170b00106000250a0cd020cc000000286c3ac4d32c4d5a84d,
  0x32c4d4284d0284c010ab000a62108d0108c000201248d2108d0108c0000100126000e6000c6000a6390cd310cd0152a014ea014ca014aa001460150b00146210cd010cc00040214cd120cd210cd00025,
  0x286c3ac4d32c4d4284d0284c010ab000a60a0ad020ac0c0702108d0108c000003c44d3444d2c44d0444c001062108d0108c000000306c4304d2b04d0304c010cb000c62108d0108c000000286c3ac4d,
  0x45188cd008cc0164a001660004600045098cd188cd0130b00025010eb098cd188cd008cc000000306c4304d2b04d0304c010cb000c6008cc0002029ccd09ccd188cd008cc060500a0ad020ac00000,
  0x14cd100cd000cc018900130b001260a0ad020ac000000a0ad3c44d3444d2c44d0444c00106000130004600013001660004600045208cd00025208cd008cc00025098cd188cd008cc0144a00046,
  0x1ccd180cd000cc00000184cd018cd000cc000450152b0144a00046100cd000cc000450164a0016600046100cd0152b0004500000014cd100cd000cc00045012cb000cc00000014cd100cd000cc,
  0x10ac00040214ad120ad210ad010ac000130001300045180cd000cc00045180cd0152b00045000003c44d3444d2c44d0444c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc,
  0x12cb00126000cc00000014cd100cd000cc00000104cd010cd000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830010cb210ad,
  0x25180cd000cc000000306c4304d2b04d0304c000c6000cc000000286c3ac4d32c4d4284d0284c010ab00cab000a6180cd000cc0000001ccd180cd000cc000250144a00046100cd000cc000450130b,
  0x10cd000cc00000014cd100cd000cc018300144a00046120ad210ad010ac00040214ad120ad210ad00025180cd000cc000450130b012cb00126180cd000cc000003c44d3444d2c44d0444c00106000cc,
  0xa6390ad310ad0172a016ea016ca016aa001660170b00166000450172b0152b0130b00126000cc00000014cd100cd000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd,
  0x3c44d3444d2c44d0444c0170b0150b00106000cc00025180cd000cc000000286c3ac4d32c4d5284d4284d0284c016ab014ab010ab000a6180cd000cc0000001ccd180cd000cc0000100126000e6000c6,
  0x1048d0108d0008c000000148d1008d0008c088300164a0144a0016600146000460004500001000e6000c6000a63a02d3202d012ea012ca012aa001260172b0152b0130b00126180cd000cc00000,
  0x8cc06050010cb180ad000ac000000286c3ac4d32c4d5a84d5284d0284c010ab000a6180ad000ac0000001cad180ad000ac090300008c000001048d0108d0008c000000148d1048d0108d1008d0008c,
  0x208cd008cc000000306c5b04d5304d2b04d0304c000c6208cd008cc00045098cd188cd00025098cd188cd008cc000000306c5b04d5304d2b04d0304c000c6008cc0002059ccd51ccd29ccd09ccd188cd,
  0x180cd000cc0000001ccd580cd500cd180cd000cc00000014cd100cd000cc0004500045012cb000cc00000014cd100cd000cc018900130b00126180ad000ac00045208cd0004500106208cd008cc00025,
  0x10ab000a6210ad010ac00020124ad210ad010ac000003d44d3544d2d44d0544c0150b00146180ad000ac000450152b180cd000cc0004500106000cc00000184cd018cd180cd000cc00000184cd018cd,
  0x98cd188cd00025098cd188cd008cc0002059ccd29ccd09ccd188cd008cc06050210ad010ac000000306c5b04d5304d2b04d0304c010cb000c6210ad010ac000000286c3ac4d32c4d5a84d5284d0284c,
  0x3ac4d32c4d5a84d5284d0284c012ab000a60a0cd020cc0c07000000104ad010ad010ac00000104ad010ad010ac08870001260008c00045208cd000450150b00106208cd008cc00045208cd008cc00045,
  0x208ed008ec00045188ed00025012eb098ed188ed008ec000004b06d0306c5b04d5304d2b04d0304c000c6008ec0002059ced51ced29ced09ced188ed008ec06050012cb0a0cd020cc000004a86d0286c,
  0x130b000ec00045012cb180ed000ec000000286c3ac4d32c4d5a84d5284d0284c012ab000a6180ed000ec0000001ced180ed000ec0903000045208ed0004500106208ed008ec0130b010cb00025012eb,
  0x152b1810d0010c00045000001850d0190d1810d0010c000001850d0190d1810d0010c0000001d0d5810d5010d1810d0010c000000150d1010d0010c00045012cb0010c000000150d1010d0010c01890,
  0x5304d2b04d0304c012cb000c6210ed010ec000000286c3ac4d32c4d5a84d5284d0284c012ab000a6210ed010ec00020124ed210ed010ec000003d44d3544d2d44d0544c0152b00146180ed000ec00045,
  0x180ed000ec0000001ced180ed000ec09030012cb210cd010cc00040214cd120cd210cd010cc00020214cd120cd010cc00013000450152b210ed010ec0004500106210ed010ec0130b000000306c5b04d,
  0x152b014cb00146180ed000ec000450130b000ec00025012eb180ed000ec000004b06d0306c5b04d5304d2b04d0304c000c6000ec000004a86d0286c3ac4d32c4d5a84d5284d0284c012ab00cab000a6,
  0x130b010cb000004b86d0386c5b84d5384d2b84d0384c012eb00ecb000e6210ed010ec000004a86d0286c3ac4d32c4d5a84d5284d0284c012ab00cab000a6210ed010ec000003d44d3544d2d44d0544c,
  0x544c0152b00146010ac00040214cd120cd210cd010cc000250152b210ed010ec000010016600146000e6000a6390ed5880d5080d3880d2880d0170a0150a010ea010aa001660014600106210ed010ec,
  0x286c3ac4d32c4d5a84d5284d0284c012ab00cab000a6180cd000cc0000001ccd180cd000cc09030012cb210ad010ac00040214ad120ad210ad010ac00020214ad120ad010ac000003d44d3544d2d44d,
  0xcab000a6210cd010cc000003d44d3544d2d44d0544c0152b014cb00146180cd000cc000450130b000cc00025012eb180cd000cc000004b06d0306c5b04d5304d2b04d0304c000c6000cc000004a86d,
  0x170a0150a010ea010aa001660014600106210cd010cc0130b010cb000004b86d0386c5b84d5384d2b84d0384c012eb00ecb000e6210cd010cc000004a86d0286c3ac4d32c4d5a84d5284d0284c012ab,
  0x286c3ac4d32c4d5a84d5284d0284c012ab010ab000a6180cd000cc0000001ccd180cd000cc09030210ad0130b000250152b210cd010cc000010016600146000e6000a6390cd5880d5080d3880d2880d,
  0x284c012ab010ab000a60a0ed020ec000003d44d3544d2d44d0544c0152b0150b00146010ec00000104ed010ed010ec00000104ed010ed010ec0487000106000cc00045012cb180cd000cc000004a86d,
  0x1300045000010016600146000e6000a6580cd500cd390ad5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb0a0ed020ec000004a86d0286c3ac4d32c4d5a84d5284d,
  0x5b04d5304d2b04d0304c012cb010cb000c6210cd010cc000004a86d0286c3ac4d32c4d5a84d5284d0284c012ab010ab000a6210cd010cc000003d44d3544d2d44d0544c0152b0150b00146180cd000cc,
  0x2108d0108c000000286c3ac4d32c4d5a84d5284d0284c000a62108d0108c000201248d2108d0108c000000148d1008d0008c00040214ad120ad210ad010ac000450152b210cd010cc000004b06d0306c,
  0x130b00126000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac01830001062108d0108c000000306c5b04d5304d2b04d0304c000c6,
  0x45188cd000010016600146000e6000a63908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb098cd188cd008cc0002059ccd51ccd29ccd09ccd188cd008cc06050,
  0x3ac4d32c4d5a84d5284d0284c012ab010ab000a60a0ed020ec0c070000010016600146000e6000a63908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb208cd008cc,
  0x10cb210ed010ec00040214ed120ed210ed010ec0001300045000a0388cd288cd3908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb0a0ed020ec000004a86d0286c,
  0xac0000001cad180ad000ac00000014ad100ad000ac00045208cd00040214ed120ed210ed010ec000a0388cd288cd3908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb,
  0x18ac030502108d0108c000003d44d3544d2d44d0544c0150b00146180ad000ac000450130b00126180ad000ac00045010cb180ad000ac000000286c3ac4d32c4d5a84d5284d0284c010ab000a6180ad,
  0x150b0014600045180cd000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc00000184cd018cd000cc03090018ac00000584ad504ad184ad018ad018ac00000584ad504ad184ad018ad,
  0x14cb010cb000c6098cd018cc000000286c3ac4d32c4d5a84d5284d0284c014ab010ab000a6098cd018cc0002018ccd598cd298cd098cd018cc00045180cd000cc00000180cd3d44d3544d2d44d0544c,
  0xec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec01830000450152b00126098cd018cc0130b000000306c5b04d5304d2b04d0304c,
  0x451890d00025012cb010cb0990d1890d0090c060500152b0130b00126000ec000452090d0130b00045010cb2090d0090c000450990d1890d0130b00025010cb0990d1890d0090c060500150b00106,
  0x126180ed000ec00045180ed000ec000000286c3ac4d32c4d5a84d5284d0284c014ab010ab000a6180ed000ec0000001ced180ed000ec00000014ed100ed000ec000452090d00045012cb2090d0090c,
  0x14ed100ed000ec01830208cd008cc00045098cd188cd008cc0002059ccd29ccd09ccd188cd008cc0605000045098cd018cc000003dc4d35c4d2dc4d05c4c0170b00166180ed000ec000450152b0130b,
  0x180ed000ec00000014ed100ed000ec000450152b012cb00126000ec00045000ec00000104ed010ed000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000,
  0x166180ed000ec00045000ec00025180ed000ec000000306c5b04d5304d2b04d0304c014cb000c6180ed000ec000000286c3ac4d32c4d5a84d5284d0284c014ab00cab000a6180ed000ec0000001ced,
  0x126000ec0004500000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec018300150b00106208cd008cc000003dc4d35c4d2dc4d05c4c016cb,
  0x170b00166180ed000ec0004500025010cb180ed000ec000000286c3ac4d32c4d5a84d5284d0284c014ab010ab000a6180ed000ec0000001ced180ed000ec00000014ed100ed000ec000450152b0130b,
  0x1048d0108d0008c000000148d1008d0008c088300164a0144a0104a00166001460004600045098ad188ad00045098ad188ad008ac0002059cad29cad09cad188ad008ac000003dc4d35c4d2dc4d05c4c,
  0x10ab000a6000ec0189000000104cd010cd010cc00000104cd010cd08870012ab180ad000ac0000001cad180ad000ac090300130b001260008c000000148d1008d0008c000001048d0108d0008c00000,
  0x14600126000003c44d3444d2c44d0444c010cb010ab001060010c000001850d0190d1810d0010c0000001d0d5810d5010d1810d0010c03090012cb000ec000004a86d0286c5a84d5284d4284d0284c,
  0x18d0d5990d5190d0990d0190c0000034c6d2cc6d04c6c2a42d3a02d0172a012ea00166001260152b014cb1810d0010c0000001d0d5810d5010d1810d34c6d2cc6d04c6c3a02d0172a0152a012ea00166,
  0x172a0152a012ea001660014600126000004b86d0386c5b84d5384d4384d0384c012eb010eb00ecb00eab000e60990d0190c000004a86d0286c5a84d5284d4284d0284c010ab00cab000a60190c00020,
  0xec0000001ced580ed500ed180ed000ec00000014ed100ed000ec0000034c6d2cc6d04c6c2a42d3a02d0172a012ea00166001260152b0990d0190c000005990d5190d3990d34c6d2cc6d04c6c3a02d,
  0x152b180ed000ec000010016600146000e6000c6580ed500ed3a02d3202d0172a0152a012ea012ca001660014600126180ed000003c44d3444d2c44d0444c010ab00106000ec00000184ed018ed180ed,
  0x120cd210cd00045012cb010cb210cd010cc00000210cd4a86d0286c5a84d5284d4284d0284c010ab000a600020214cd120cd010cc000003d44d3544d2d44d0544c0152b0150b014ab00146010cc00045,
  0x10ab000a6210ad010ac00020124ad210ad010ac000003d44d3544d2d44d0544c0152b0150b00146180ad000ac000003c44d3444d2c44d0444c00106000ac00040214cd120cd210cd010cc00040214cd,
  0x12ab0010c0189000045012ab0a0ed020ec0c07000000104cd010cd010cc088700152b210ad010ac000003c44d3444d2c44d0444c00106210ad010ac000004a86d0286c5a84d5284d4284d0284c012ab,
  0x190d1810d0010c0000001d0d5810d5010d1810d0010c000001850d0190d0010c000000150d1010d0010c000000150d1010d00001000e6000c63a0ed320ed3a02d3202d0172a012ea012ca0016600126,
  0x2d44d0544c0150b001460000100166000e6000c6000a65810d3a0ed320ed2a0ed3a02d3202d2a02d0172a012ea012ca012aa0016600126000003c44d3444d2c44d0444c0150b001060010c000001850d,
  0x214ed120ed210ed010ec00045012ab010ab210ed010ec000130001300001000e6000c6000a63a0ed320ed2a0ed3a02d3202d2a02d012ea012ca012aa001260172b1810d0010c000001810d3d44d3544d,
  0x40214cd120cd210cd010cc00040214cd120cd210cd00045012ab010ab210cd010cc000003dc4d35c4d2dc4d05c4c0172b0170b00166010cc000003d44d3544d2d44d0544c0150b00146010cc00040,
  0x14ad100ad000ac018302108d0108c000003c44d3444d2c44d0444c001062108d0108c000000286c5a84d5284d4284d0284c010ab000a62108d0108c000201248d2108d0108c000000148d1008d0008c,
  0x16600126012ab0010c0189000045012ab0a0ed020ec0c07000000104cd010cd010cc088700152b0130b00126000ac00000014ad100ad000ac00000104ad010ad000ac00000104ad010ad000ac00000,
  0x1850d0190d1810d0010c0000001d0d5810d5010d1810d0010c000001850d0190d0010c000000150d1010d0010c000000150d1010d00001000e6000c63a0ed320ed3a02d3202d0172a012ea012ca,
  0x3d44d3544d2d44d0544c0150b001460000100166000e6000c6000a65810d3a0ed320ed2a0ed3a02d3202d2a02d0172a012ea012ca012aa0016600126000003c44d3444d2c44d0444c0150b001060010c,
  0x10cc00040214ed120ed210ed010ec00045012ab010ab210ed010ec000130001300001000e6000c6000a63a0ed320ed2a0ed3a02d3202d2a02d012ea012ca012aa001260172b1810d0010c000001810d,
  0x100ad000ac00040214cd120cd210cd010cc00040214cd120cd210cd00045012ab010ab210cd010cc000003dc4d35c4d2dc4d05c4c0172b0170b00166010cc000003d44d3544d2d44d0544c0150b00146,
  0x98cd188cd0130b00025010cb098cd188cd008cc000000286c5a84d5284d4284d0284c014ab010ab000a6008cc0002059ccd09ccd188cd008cc06050180ad000ac0000001cad180ad000ac00000014ad,
  0x18cc050500152b0130b00126180ad000ac000003c44d3444d2c44d0444c0150b00106000ac00045208cd00025208cd008cc000000286c5a84d5284d4284d0284c014ab010ab000a6208cd008cc00045,
  0x12ea012ca012aa0016600126208cd0000100166000e6000c6580ad3a02d3202d0172a012ea012ca0016600126012ab208cd008cc00000584cd504cd184cd018cd018cc00000584cd504cd184cd018cd,
  0x40000003dc4d35c4d2dc4d05c4c0170b00166180ad000ac0000100166000e6000c6000a6388cd308cd288cd580ad3a02d3202d2a02d0172a
]
private def s9 : State := State.mk 5 5316911983197715557779661216784339186 16756866373680096650392293345389597575065357 4954465441510512464422899 25821255692 1680464749 49085307757 591448731863314628691 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w9 : List Nat := [
  0x104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002050c8d30c8d18c8d0988d1888d0088c0002051c8d31c8d09c8d1888d0088c0605000e2a0e208000e6,
  0x2b86d0386c2b84d0384c012eb010eb000e6000cc00000014cd100cd000cc00000014cd100cd000cc01890000ac0162a0142a1442800166001460002600000014ad104ad010ad100ad000ac00000014ad,
  0x180cd000cc0000001ccd184cd018cd180cd000cc0000001ccd500cd180cd000cc00000184cd018cd580cd500cd000cc00025000cc00000014cd100cd000cc000450130b00126000cc000005386d3386d,
  0x903000126000ac00025180cd000cc000003d46d3546d2d46d0546c0152b0150b00146180cd000cc000450130b00126000cc000450130b00106000cc00000184cd018cd180cd000cc00000184cd018cd,
  0x504ed184ed018ed018ec050500130b000cc0162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc,
  0x130004500106208ed008ec000005386d3386d2b86d0386c2b84d0384c012eb010eb012ab00eab000e630ced28ced208ed008ec000250172b0170b00166018ec00000504ed184ed018ed018ec00000,
  0x10cc00020124cd394cd210cd010cc00025180cd000cc30c0d0130b0142a0102a144280014600026000003d46d3546d2d46d0546c0152b0150b00146180cd000cc30c0d0130b0162a0102a0016600026,
  0x10cc0130b0162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb000c6394cd210cd010cc000003ac6d5286d3286d0286c3ac4d32c4d0284c012ab000a6394cd210cd,
  0x162a0102a001660002600025210cd010cc30c0d0130b0142a0102a144280014600026000250152b0150b00106594cd414cd394cd210cd010cc30c0d0130b0162a0102a00166000260004500106210cd,
  0x3ac6d5286d3286d0286c3ac4d32c4d0284c012ab000a6394ad210ad010ac00020124ad394ad210ad010ac00025000ac30c0d0142a0102a14428001460002600000594ad014ad100ad000ac30c0d,
  0x414ad394ad210ad010ac30c0d0162a0102a00166000260004500106210ad010ac0130b0162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb000c6394ad210ad010ac,
  0x28cad20cad0a0ad020ac000003b46d5306d2b06d0306c2b04d0304c016cb000c6020ac0c0700988d1888d0088c00025210ad010ac30c0d0142a0102a144280014600026000250150b0130b00106594ad,
  0x210ad010ac00020214ad120ad390ad010ac00013000130002530c0d0172b0130b0142a0102a144280014600126000260a0ad020ac00025001260172b0130b0142a0122a1442800146000260a0ad00020,
  0x306c2b04d0304c016cb010cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc09030210ad000005386d3386d2b86d0386c2b84d0384c016eb000e6210ad010ac00040214ad120ad,
  0x26000010012600106180cd000cc30c0d0170b0142a0102a144280014600026000010016600146001060170b0012600106000cc0172b0130b0142a0122a144280014600026000003b46d5306d2b06d,
  0x210cd010cc000003ac6d5286d3286d0286c3ac4d32c4d0284c016ab010ab000a6394cd210cd010cc000250170b001660000100166001460012600106180cd000cc30c0d0172b0170b0130b0122a0102a,
  0x40214ad120ad210ad010ac00025210cd00001001660012600106394cd210cd010cc30c0d0172b0170b0130b0122a0102a00026000003b46d5306d2b06d0306c2b04d0304c016cb010cb000c6394cd,
  0x20ac000003b46d5306d2b06d0306c2b04d0304c010cb000c6020ac0c070001062088d0088c000005386d3386d2b86d0386c2b84d0384c00eab000e630c8d28c8d2088d0088c0002500166210ad010ac,
  0x166001460002600000014cd104cd010cd100cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc08830001260a0ad020ac0130b0002028cad20cad0a0ad,
  0x450162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed000ec09030000450162a0142a14428,
  0x10ab000a6394ed210ed010ec00020124ed394ed210ed010ec00001000c6180ed000ec30c8d28c8d30c0d0142a1442800146000260000100146000c6180ed000ec30c8d28c8d30c0d0162a0016600026,
  0x162a0016600026000450162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d5286d3286d0286c3ac4d32c4d0284c012ab,
  0x2600000594cd014cd100cd000cc30c8d28c8d30c0d0162a001660002600001000c6210ed010ec30c8d28c8d30c0d0142a14428001460002600001000c6594ed394ed210ed010ec30c8d28c8d30c0d,
  0xc6394cd210cd010cc000003ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a6394cd210cd010cc00020124cd394cd210cd010cc00001000c6000cc30c8d28c8d30c0d0142a1442800146,
  0x142a14428001460002600001000c6594cd394cd210cd010cc30c8d28c8d30c0d0162a0016600026000450162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb,
  0x10cc04870000005386d3386d2b86d0386c2b84d0384c010eb000e6210ad010ac00040214ad120ad210ad010ac00020214ad120ad390ad010ac000130001300001000c6210cd010cc30c8d28c8d30c0d,
  0x10c0903000000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc00000104cd010cd,
  0x162a0122a001660002600045001260010c0162a0142a14428001660014600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d,
  0x5286d3286d0286c3ac4d32c4d0284c012ab010ab000a63950d2110d0110c00025001261810d0010c0142a0122a144280014600026000003d46d3546d2d46d0546c0152b0150b00146001261810d0010c,
  0x170a010ea010ca010aa00166001060152b0150b001265950d3950d2110d0110c0162a0122a0016600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c63950d2110d0110c000003ac6d,
  0x5286d3286d0286c3ac4d32c4d0284c012ab010ab000a6394ed210ed010ec00025000ec00000014ed100ed000ec00025001262110d0110c0142a0122a144280014600026000a0580ed3088d2888d3080d,
  0x10cc000003d46d3546d2d46d0546c0150b00146010cc00025210ed010ec000450150b394ed210ed010ec000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d,
  0x1ced180ed000ec00000014ed100ed000ec000250172b0130b00126000ec0002500000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec018300170b,
  0x304c010cb000c6020cc000250000100146180ed000ec000250172b0130b00126180ed000ec00025000003b46d5306d2b06d0306c2b04d0304c016cb010cb000c6180ed000ec0000001ced180ed000ec,
  0x100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830001260a0cd020cc0130b0002028ccd20ccd0a0cd020cc000003b46d5306d2b06d0306c2b04d,
  0x3b46d5306d2b06d0306c2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c09030000450162a0142a1442800166001460002600000014ed104ed010ed,
  0x3950d2110d0110c00001000c61810d0010c30c8d28c8d30c0d0142a1442800146000260000100146000c61810d0010c30c8d28c8d30c0d0162a0016600026000450162a0142a14428001660014600026,
  0x2110d0110c30c8d28c8d30c0d0162a0016600026000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c63950d2110d0110c000003ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a6,
  0x28c8d30c0d0142a14428001460002600000594ed014ed100ed000ec30c8d28c8d30c0d0162a001660002600001000c62110d0110c30c8d28c8d30c0d0142a14428001460002600001000c65950d3950d,
  0x26000003b46d5306d2b06d0306c2b04d0304c012cb010cb000c6394ed210ed010ec000003ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a6394ed210ed010ec00001000c6000ec30c8d,
  0x170b210ad010ac00040214ad120ad210ad010ac000130001300001000c6210ed010ec30c8d28c8d30c0d0142a14428001460002600001000c6594ed394ed210ed010ec30c8d28c8d30c0d0162a00166,
  0x106000e6000c6000a6390ad001660172b0130b00126000cc0002500000014cd104cd010cd100cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830,
  0x3b46d5306d2b06d0306c2b04d0304c016cb010cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc000a0390ad0172a016ea016ca016aa0016600000014cd100cd000cc0000100146,
  0x2088d000010014600106000e6016ea010eb000e6000c6000a6390ad001660000100146180cd000cc00001001460012600106000e6000c6000a6390ad001660172b0130b00126180cd000cc0002500000,
  0x2028ced20ced0a0ed020ec00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c6020ec0c0700005202250018ac00000504ad184ad018ad018ac00000504ad184ad018ad018ac03050,
  0x10c0142a1442800166001460002600000430cd030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c090300a0ed0130b00106,
  0x10c30c8d28c8d0142a0122a14428001460002600000450cd050cc3d46d3546d2d46d0546c0152b0150b014ab012ab010ab00146001261810d0010c30c8d28c8d0122a001660002600045001261810d,
  0x2b04d0304c012cb010cb000c63950d2110d0110c00000428cd028cc3ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a63950d2110d0110c000201250d3950d2110d0110c00001001261810d,
  0x1660014600026000000152d1052d0112d1012d0012c000000152d1052d0112d1012d0012c000001052d0112d0012c000000152d1012d0012c018302110d00000430cd030cc3b46d5306d2b06d0306c,
  0x1d2d1812d0012c0000001d2d1812d0012c00001001260012c30c8d28c8d0142a0122a144280014600026000005952d0152d1012d0012c30c8d28c8d0122a001660002600045001260012c0142a14428,
  0x146001261812d0012c30c8d28c8d0122a001660002600045001261812d0012c0142a1442800166001460002600000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c61812d0012c00000,
  0x1265950d3950d2110d0110c30c8d28c8d0122a001660002600001001261812d0012c30c8d28c8d0142a0122a14428001460002600000050cc3d46d3546d2d46d0546c0152b0150b014ab012ab010ab,
  0x386c2b84d0384c012eb010eb000e6210ed010ec00040214ed120ed210ed010ec00020214ed120ed390ed010ec000130001300001001262110d0110c30c8d28c8d0142a0122a14428001460002600001,
  0x450130b001261810d0010c00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c09030210ed000005386d3386d2b86d,
  0x3950d2110d0110c00000028cc3ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a63950d2110d0110c000251810d0010c00000050cc3d46d3546d2d46d0546c0152b0150b001461810d0010c,
  0x254088d0108b00106000250002500a30210ed010ec00040214ed120ed210ed010ec000252110d0110c000253950d2110d0110c00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c6,
  0x110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c000010012600106000c6000a60172a0170a016ca016aa0016600025000254880d0126b00126,
  0x14600126000c6000a60170a001660172b0130b001260010c000402c4cd044cc518ad5080d3080d0150a010ea010ca0014600106000c6000a60172a001660170b0130b001060010c000000150d1050d,
  0x304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed000ec090300005201704016ca016aa00166000000150d1010d0010c000003088d2cc4d04c4c3a02d0152a012ea012ca,
  0x150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c088300130b00126180ed000ec00000030cc3b46d5306d2b06d0306c2b04d,
  0x110c000201250d3950d2110d0110c00001001060010c30c0d0142a0102a144280014600026000005950d0150d1010d0010c30c0d0102a001660002600045001060010c0142a14428001660014600026,
  0x26000004b0cd030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000e6000c63950d2110d0110c000004a8cd028cc3ac6d5286d3286d0286c32c4d0284c012ab010ab000e6000a63950d2110d,
  0x150b00146180ed000ec00001001060110c30c0d0142a0102a1442800146000260000100106000e65950d3950d2110d0110c30c0d0102a001660002600025001062110d0110c0142a144280016600146,
  0x210ed010ec00000028cc3ac6d5286d3286d0286c32c4d0284c012ab010ab000e6000a6394ed210ed010ec00020124ed394ed210ed010ec00025180ed000ec00000050cc3d46d3546d2d46d0546c0152b,
  0x150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c018300130b00106210ed010ec00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000e6000c6394ed,
  0x10c30c8d28c8d0142a0122a144280014600026000005950d0150d1010d0010c30c8d28c8d0122a001660002600045001260010c0142a14428001660014600026000000150d1050d0110d1010d0010c,
  0x1261810d0010c0142a1442800166001460002600000430cd030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c0000100126,
  0xec090300005200025010ec00025000e6394ed210ed010ec00001001261810d0010c30c8d28c8d0142a0122a1442800146000260000100146001261810d0010c30c8d28c8d0122a001660002600025,
  0x1050d0110d0010c000000150d1010d0010c088300130b00126180ed000ec00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c6180ed000ec0000001ced180ed000ec0000001ced180ed,
  0x5950d0150d1010d0010c30c0d0162a0102a001660002600045001060010c0162a0142a14428001660014600026000000150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c00000,
  0x2110d0110c000004a8cd028cc3ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a63950d2110d0110c000201250d3950d2110d0110c00001001060010c30c0d0142a0102a144280014600026,
  0x5950d3950d2110d0110c30c0d0162a0102a001660002600025001062110d0110c0162a0142a14428001660014600026000004b0cd030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c63950d,
  0x10ec00020124ed394ed210ed010ec00025180ed000ec00000050cc3d46d3546d2d46d0546c0152b0150b00146180ed000ec00001001062110d0110c30c0d0142a0102a1442800146000260000100106,
  0x130b00106210ed010ec00000030cc3b46d5306d2b06d0306c2b04d0304c012cb010cb000c6394ed210ed010ec00000028cc3ac6d5286d3286d0286c3ac4d32c4d0284c012ab010ab000a6394ed210ed,
  0x1660002600045001260010c0162a0142a14428001660014600026000000150d1050d0110d1010d0010c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c01830,
  0x12cb010cb000c61810d0010c0000001d0d1810d0010c0000001d0d1810d0010c00001001260010c30c8d28c8d0142a0122a144280014600026000005950d0150d1010d0010c30c8d28c8d0162a0122a,
  0x146000260000100146001261810d0010c30c8d28c8d0162a0122a001660002600025001261810d0010c0162a0142a1442800166001460002600000430cd030cc3b46d5306d2b06d0306c2b04d0304c,
  0x520002050ccd30ccd18ccd098cd188cd008cc000520002051ccd31ccd09ccd188cd008cc0005200025210ed010ec00045394ed210ed010ec00001001261810d0010c30c8d28c8d0142a0122a14428,
  0x14ed100ed000ec08830000cc000003b46d5306d2b06d0306c2b04d0304c016cb012cb000c6180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc090300172b018ac00025098cd188cd008cc,
  0x130b0162a0122a00026000250130b0016600126000ec0170b0162a0142a14428001460002600000014ed104ed010ed100ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000,
  0x284c016ab012ab010ab000a6394ed210ed010ec00020124ed394ed210ed010ec000010016600126000ec30c8d28c8d0130b0142a0122a14428001460002600000014ed100ed000ec30c8d28c8d0170b,
  0x28c8d0130b0142a0122a144280014600026000010016600126394ed210ed010ec30c8d28c8d0170b0130b0162a0122a0002600001000c6394ed210ed010ec000003ac6d5286d3286d0286c3ac4d32c4d,
  0x32c4d0284c016ab012ab000a6394cd210cd010cc00020124cd394cd210cd010cc000003d46d3546d2d46d0546c0152b00146180cd000cc0002500126180cd000cc000010016600126210ed010ec30c8d,
  0x5080d3080d0150a010ea010ca010aa00146001060170b0130b00106210cd010cc000003b46d5306d2b06d0306c2b04d0304c016cb012cb000c6394cd210cd010cc000003ac6d5286d3286d0286c3ac4d,
  0xcc0000001ccd180cd000cc09030098ad188ad008ac0002050cad30cad18cad098ad188ad008ac0002051cad31cad09cad188ad008ac0002500166210cd010cc00025394cd210cd010cc000a0390cd,
  0x30c0d0142a0102a1442800146000260000100126000cc30c8d28c8d0172b0142a0122a144280014600026000003b46d5306d2b06d0306c2b04d0304c016cb012cb000c6180cd000cc0000001ccd180cd,
  0x210cd010cc00020124cd394cd210cd010cc000250172b00166000010014600126000c6180cd000cc30c8d28c8d30c0d0172b0130b0122a0102a000260000100146001260172b0130b00126180cd000cc,
  0x172b0130b0142a0122a144280014600026000003b46d5306d2b06d0306c2b04d0304c016cb012cb000c6394cd210cd010cc000003ac6d5286d3286d0286c3ac4d32c4d0284c016ab012ab000a6394cd,
  0x1300025210cd000010012600106000c6414cd394cd210cd010cc30c8d28c8d30c0d0172b0130b0122a0102a00026000010012600106210cd010cc30c8d28c8d
]
private def s10 : State := State.mk 5 5316911983159029931551993083193217266 16756866373680096650382846306580849070550797 4954465441509962708609011 25821255692 1680431981 49085340525 591448731863314628691 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w10 : List Nat := [
  0x88c0605000e6a000e6000003b46d5306d2b06d0306c3b44d2b04d0304c000c60007100c2a0c208000c6000003ac6d5286d3286d0286c3ac4d32c4d0284c000a600a2a000a60003100a6a0a648000a6,
  0xac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002051c8d09c8d0988d1888d0088c0002051c8d09c8d1888d,
  0x152a012ea012aa0016600146001260130b012cb00126000cc000005386d3386d2b86d0386c33c4d2b84d0384c012eb010eb00ecb000e6000cc00000014cd100cd000cc00000014cd100cd000cc01890,
  0x184cd018cd000cc0000001ccd184cd018cd180cd000cc0000001ccd500cd180cd000cc00000184cd018cd000cc00025000cc00000014cd100cd000cc000a0580cd5888d5088d5a02d3a02d0172a,
  0x12ea012aa0016600146001260130b012cb00126000cc000a0580cd500cd580ad5880d5080d0170a0150a010ea010aa0016600146001060130b010cb00106000cc0000001ccd184cd018cd180cd000cc,
  0x180cd000cc0000001ccd180cd000cc09030012cb00126000ac000250146a146480014600066180cd000cc000250166a0016600066180cd000cc000a0580cd500cd5888d5088d5a02d3a02d0172a0152a,
  0xe6208ed008ec000a05088d3a02d0152a012ea012aa00146001260172b018ec00000504ed184ed018ed018ec00000504ed184ed018ed018ec050500130b000cc0000001ccd180cd000cc0000001ccd,
  0x180cd000cc00013000a0388ed288ed580cd500cd5880d5080d0170a0150a010ea010aa001660014600106010cb00106208ed008ec000005386d3386d2b86d0386c33c4d2b84d0384c012eb010eb00ecb,
  0x286c32c4d3a84d0284c012ab00cab000a6210cd010cc00020124cd390cd210cd010cc000250146a146480014600066180cd000cc000003d46d3546d2d46d0546c0152b014cb0166a001660014600066,
  0x390cd5880d5080d0170a0150a010ea010aa001660014600106010cb00106210cd010cc0130b000005386d3386d2b86d0386c33c4d2b84d0384c012eb00ecb000e6210cd010cc000003ac6d5286d3286d,
  0x3ac6d5286d3286d0286c32c4d3a84d0284c012ab00cab000a6210ad010ac00020124ad390ad210ad010ac00025000ac00000014ad100ad000ac00025210cd010cc000450152b210cd010cc000a0590cd,
  0x10ac000a0590ad390ad5880d5080d0170a0150a010ea010aa001660014600106010cb00106210ad010ac0130b000005386d3386d2b86d0386c33c4d2b84d0384c012eb00ecb000e6210ad010ac00000,
  0x172b012cb0146a14648001460012600066180ad000ac00025000ac0000001cad180ad000ac0000001cad180ad000ac0000001cad180ad000ac090300988d1888d0088c00025210ad010ac00045210ad,
  0x16eb00ecb000e6210ad010ac000003ac6d5286d3286d0286c32c4d3a84d0284c016ab00cab000a6210ad010ac00020124ad390ad210ad010ac00025016cb00166000010014600066180ad000ac00001,
  0xecb000e62088d0088c00025210ad00025210ad010ac000a0390ad5080d4880d0150a0130a010ea010aa00146001060170b010cb00106210ad010ac000005386d3386d2b86d0386c33c4d2b84d0384c,
  0xc6000003b46d5306d2b06d0306c000c607ed0012cb001260a0ad020ac0130b0002038cad28cad20cad0a0ad020ac0c070010cb001062088d0088c000005386d3386d2b86d0386c33c4d2b84d0384c,
  0x3b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c,
  0x10cd100cd000cc00000104cd004cc010cd00000014cd014cc100cd000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c600000,
  0x4cc180cd000cc0000001ccd004cc180cd000cc0000001ccd004cc180cd00025000cc00000014cd014cc100cd000cc000c0000cc000c0000cc00000104cd004cc010cd000cc00000014cd104cd004cc,
  0x9ccd01ccc188cd008cc0002009ccd01ccc188cd000010146a146480014600066180cd000cc000010016600126001060152b0150b0166a0016600066180cd000cc000c0000cc000c0000cc0000001ccd,
  0x106000a6208cd008cc012ab010ab000010146a146480014600066188cd008cc000010016600126001060152b0150b0166a0016600066188cd008cc000c0008cc0002009ccd01ccc188cd008cc00020,
  0x2888d3a42d5a02d5880d5080d0170a0150a010aa00166001460012600106012eb010eb208cd008cc000003888d3286d0286c32c4d0284c5a02d3a02d5880d5080d0170a0150a010ea001660014600126,
  0x104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc0487000040394ad214ad120ad210ad010ac00020394ad214ad120ad010ac00013000130001300013000a0,
  0x10ec00025000ec00000014ed100ed000ec000a0580ed590ad390ad3888d2888d5880d5080d0170a0150a010ea010aa00166001460010600000104ed010ed000ec00000014ed104ed010ed100ed000ec,
  0x166001060150b210ed010ec000005386d3386d2b86d0386c33c4d2b84d0384c012eb010eb00ecb000e6210ed010ec000003ac6d5286d3286d0286c32c4d3a84d0284c012ab010ab00cab000a6210ed,
  0x20cc0130b0002038ccd28ccd20ccd0a0cd020cc000250170b010cc000003d46d3546d2d46d0546c0150b014cb00146010cc00025210ed010ec000a0590ad390ad3888d2888d5880d0170a010ea010aa,
  0x5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c6000003b46d5306d2b06d0306c000c607ed0012cb001260a0cd,
  0x3b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b04d2b04d0304c000c6000003b46d,
  0x180ed00025000ec00000014ed014ec100ed000ec000c0000ec000c0000ec00000104ed004ec010ed000ec00000014ed104ed004ec010ed100ed000ec00000104ed004ec010ed00000014ed014ec100ed,
  0x14600066180ed000ec000010016600126001060152b0150b0166a0016600066180ed000ec000c0000ec000c0000ec0000001ced004ec180ed000ec0000001ced004ec180ed000ec0000001ced004ec,
  0x188ed008ec000010016600126001060152b0150b0166a0016600066188ed008ec000c0008ec0002009ced01cec188ed008ec0002009ced01cec188ed008ec0002009ced01cec188ed000010146a14648,
  0x106012eb010eb208ed008ec000003888d3286d0286c32c4d0284c5a02d3a02d5880d5080d0170a0150a010ea00166001460012600106000a6208ed008ec012ab010ab000010146a146480014600066,
  0x504ad184ad018ad018ac030502088d000250170b210ad010ac00040394ad214ad120ad210ad010ac00013000130001300013000a02888d3a42d5a02d5880d5080d0170a0150a010aa001660014600126,
  0x172a0152a012ea012aa0016600146001260130b012cb00126180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc09030018ac00000504ad184ad018ad018ac00000,
  0x12ab010ab00cab000a6210cd010cc00020124cd390cd210cd010cc00025180cd000cc000003d46d3546d2d46d0546c0152b0150b014cb00146180cd000cc000a0580cd500cd3888d2888d5a02d3a02d,
  0x10ea010aa0016600146001060130b010cb00106210cd010cc000005386d3386d2b86d0386c33c4d2b84d0384c012eb010eb00ecb000e6210cd010cc000003ac6d5286d3286d0286c32c4d3a84d0284c,
  0x106000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec01830210cd010cc000a0590cd390cd598ad518ad5880d5080d0170a0150a,
  0x1000ec00000580ed3888d2888d34c4d04c4c5a02d3a02d0172a012ea012aa00166001260152b0130b012cb00126000ec000a0580ed598ad5880d0170a010ea010aa00166001060150b0130b010cb,
  0x14cd100cd000cc018300172b018ac00025210cd010cc00001180ed000ec001200152b0130b012cb00126180ed000ec0000001ced180ed000ec0000001ced180ed000ec0000001ced180ed000ec,
  0x1ccd180cd000cc00025016cb00166000cc00000014cd100cd000cc00025012cb00126000cc00025000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc,
  0x8ac0000100146180cd000cc000a0500cd4088d3888d2888d4202d3a02d0152a0130a012ea012aa0014600126012cb00126180cd000cc00025000cc0000001ccd180cd000cc0000001ccd180cd000cc,
  0x100ad000ac00000014ad100ad000ac01890012eb0988d0088c0002051c8d09c8d1888d0088c060500126a0001300025098ad188ad008ac0002051cad09cad098ad188ad008ac0002051cad09cad188ad,
  0xa0580ad5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac000005386d3386d2b86d0386c4b84d2b84d0384c00ecb000e6000ac00000014ad100ad000ac00000014ad,
  0x184ad018ad000ac0000001cad184ad018ad180ad000ac0000001cad500ad180ad000ac00000184ad018ad000ac00025000ac00000014ad100ad000ac000003cc4d34c4d2cc4d04c4c012cb00126000ac,
  0xac000250166a0016600066180ad000ac0000001cad180ad000ac000a0580ad500ad5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac00000184ad018ad000ac00000,
  0xac0000001cad500ad180ad000ac00000184ad018ad000ac030902088d0088c000250146a1464800146000660988d1888d0088c0002051c8d09c8d0988d1888d000010146a146480014600066180ad,
  0x1cad180ad000ac000a0580ad500ad38c0d5880d5080d0170a0150a010aa0016600146001060130b010eb010cb00106000ac00000184ad018ad00000184ad018ad000ac0000001cad184ad018ad180ad,
  0x5286d3286d0286c3ac4d32c4d4a84d0284c012ab00eab00cab000a6018ac0002018cad518ad098ad018ac000010146a146480014600066180ad000ac00025014eb0166a0016600066180ad000ac00000,
  0x18ac00025098ad018ac000003cc4d34c4d2cc4d04c4c012eb012cb00126098ad018ac00000098ad5386d3386d2b86d0386c4b84d2b84d0384c012eb00ecb000e60002018cad098ad018ac000003ac6d,
  0x150a010ea010aa00166001460010600000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac018300130b010cb001062088d0088c00025098ad,
  0x1000cc0000001ccd180cd000cc0000001ccd180cd000cc09030000ac00000014ad100ad000ac000003cc4d34c4d2cc4d04c4c012cb00126000ac000a0580ad3888d2888d5880d5080d3880d0170a,
  0x12ab010ab00cab000a6210cd010cc00020124cd210cd010cc000010014600066180cd000cc0000001ccd180cd000cc000a0580cd500cd3888d2888d5080d3880d0170a0150a010ea010aa0014600106,
  0x10ea010aa001060150b210cd010cc000a0590cd390cd3888d2888d5080d3880d0170a0150a010ea010aa001460010600001000e6210cd010cc000003ac6d5286d3286d0286c3ac4d32c4d4a84d0284c,
  0x170a0150a010ea010aa001660014600106000a02888d5880d5080d0170a0150a010aa001660014600106010eb000ac0000001cad180ad000ac0000001cad180ad000ac000a03888d2888d3880d0170a,
  0x146a146480014600066180ad000ac000003d46d3546d2d46d0546c0152b0150b014cb0166a001660014600066180ad000ac0000001cad180ad000ac000a0580ad500ad3888d2888d5880d5080d3880d,
  0x148d1048d0108d1008d0008c000001048d0108d0008c000000148d5808d1008d0008c088300166a0146a1464800166001460006600013000002088d3cc4d34c4d2cc4d04c4c012cb0012600025,
  0x1000cc00000014cd100cd000cc00000014cd100cd000cc018900130b012cb00126000ac00025010eb000ac0000001cad180ad000ac0000001cad180ad000ac090300008c000001048d0108d0008c,
  0xcc00000184cd018cd000cc00000184cd018cd000cc0000001ccd184cd018cd180cd000cc0000001ccd180cd000cc0000100166000cc00000014cd100cd000cc01524012ea012aa001660014600126,
  0xa6210ad010ac00020124ad590ad210ad010ac0000001cad180ad000ac0000001cad180ad000ac0000001ccd180cd000cc0000001ccd180cd000cc01504010ea010aa001660014600106010cb00106,
  0x544c0150b014cb00146210ad010ac000005386d3386d2b86d0386c5b84d5384d2b84d0384c010eb00ecb000e6210ad010ac000003ac6d5286d3286d0286c3ac4d32c4d5a84d5284d0284c010ab00cab,
  0x14cd100cd000cc018900130b000ac00025012eb000ac0000001cad180ad000ac0000001cad180ad000ac09030012cb001260008c00025210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d,
  0x1ccd184cd018cd180cd000cc0000001ccd180cd000cc0000100166000cc00000014cd100cd000cc01504010ea010aa001660014600106010cb00106000cc00001000cc00000014cd100cd000cc00000,
  0x10ac0000001cad180ad000ac0000001cad180ad000ac0000001ccd180cd000cc0000001ccd180cd000cc01524012ea012aa00166001460012600000184cd018cd000cc00000184cd018cd000cc00000,
  0x10aa001660014600106010cb00106210ad010ac0130b00001000e6210ad010ac000003ac6d5286d3286d0286c3ac4d32c4d5a84d5284d0284c012ab00cab000a6210ad010ac00020124ad590ad210ad,
  0x108c000201248d5908d2108d0108c000250008c000000148d1008d0008c000250172b210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b014cb00146210ad010ac01504010ea,
  0xac01830010cb001062108d0108c000005386d3386d2b86d0386c5b84d5384d2b84d0384c00ecb000e62108d0108c000003ac6d5286d3286d0286c3ac4d32c4d5a84d5284d0284c00cab000a62108d,
  0x14ad100ad000ac01504010ea010aa0016600146001060130b012cb00126000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad580ad100ad,
  0x1504010ea010aa0016600146001060130b012cb00126000ac00001001660014600106010eb000ac0000001cad180ad000ac0000001cad180ad000ac015040130a010ea010aa00146001060170b000ac,
  0x1008d0008c0883038c0d30c0d0102a0001800060000252108d0108c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c014cb001462108d0108c0000001cad180ad000ac0000001cad180ad000ac,
  0x90300130b001260008c0162a0142a14428001660014600026000001048d0108d0008c000000148d1048d0108d1008d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d,
  0x10eb584ad504ad180ad000ac000003b46d5306d2b06d0306c4b04d2b04d0304c012cb010cb000c6584ad504ad180ad000ac0000001cad584ad504ad180ad000ac0000001cad584ad504ad180ad000ac,
  0x10cb00106000c6594ad414ad210ad010ac000003ac6d5286d3286d0286c3ac4d32c4d4a84d0284c012ab010ab00106000a6594ad414ad210ad010ac00020124ad594ad414ad210ad010ac00025012eb,
  0x5948d0148d1008d0008c0130b0162a0122a0016600026000005386d3386d2b86d0386c4b84d2b84d0384c012eb010eb000e6210ad010ac000003b46d5306d2b06d0306c4b04d2b04d0304c012cb,
  0x2c8ad048ac00001000e6048ac000003b46d5306d2b06d0306c012cb000c6048ac000c6000003ac6d5286d3286d0286c000a6048ac00020048ac00630001260008c0130b0142a0122a144280014600026,
  0x10ab00106000a64148d2108d0108c000201248d4148d2108d0108c00001000e6048ac000004b04d2b04d0304c012cb000c6048ac000c6000003ac4d32c4d4a84d0284c000a6048ac00020048ac00020,
  0x5386d3386d2b86d0386c2b84d0384c010eb000e62108d0108c000003b46d5306d2b06d0306c2b04d0304c010cb00106000c64148d2108d0108c000003ac6d5286d3286d0286c3ac4d32c4d0284c,
  0x3908d3ac6d5286d3286d0286c014ea014ca0146a00146000a6448ad4c0ad040ac00020448ad4c0ad040ac006300152b0150b00126001065948d4148d2108d0108c0130b0162a0122a0016600026,
  0x284c014ea014ca0146a00146000a6448ad4c0ad040ac00020448ad4c0ad040ac000204c0ad2c0ad040ac00001000e6448ad4c0ad040ac000003b46d5306d2b06d0306c000c6448ad4c0ad040ac000c6,
  0x20048ac00630001262108d0108c0130b0142a0122a14428001460002600001000e6448ad4c0ad040ac000004b04d2b04d0304c000c6448ad4c0ad040ac000c6000003908d3ac4d32c4d5284d4a84d,
  0xc6000003ac4d32c4d4a84d0284c000a6048ac00020048ac000202c8ad048ac00001000e6048ac000003b46d5306d2b06d0306c012cb000c6048ac000c6000003ac6d5286d3286d0286c000a6048ac,
  0x108d1008d0008c000005848d1048d0108d0008c000005948d0148d1008d0008c08830001260162a0142a0122a1442800166001460002600001000e6048ac000004b04d2b04d0304c012cb000c6048ac,
  0xac0000001cad584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b0008c000005848d1048d0108d0008c000000148d5848d1048d0108d1008d0008c000000148d5848d1048d,
  0x12ab010ab000a6594ad210ad010ac00020124ad594ad210ad010ac00025012eb010eb584ad504ad180ad000ac000003b46d5306d2b06d0306c4b04d2b04d0304c012cb010cb000c6584ad504ad180ad,
  0x386c4b84d2b84d0384c012eb010eb000e6210ad010ac000003b46d5306d2b06d0306c4b04d2b04d0304c012cb010cb000c6594ad210ad010ac000003ac6d5286d3286d0286c3ac4d32c4d4a84d0284c,
  0x306c4b04d2b04d0304c012cb000c65948d2108d0108c000003ac6d5286d3286d0286c3ac4d32c4d4a84d0284c012ab000a65948d2108d0108c000201248d5948d2108d0108c000005386d3386d2b86d,
  0x150a010ea010ca001660014600106000a6448ad048ac00020048ac00630001062108d0108c0130b000005386d3386d2b86d0386c4b84d2b84d0384c012eb000e62108d0108c000003b46d5306d2b06d,
  0x150a010ca010aa001660014600106000e6448ad048ac000005908d3908d0306c3880d0170a0150a010ea012cb010aa001660014600106000c6448ad048ac000005908d3908d0286c3880d3080d0170a,
  0x1660014600106000c6448ad048ac000005908d3908d4a84d0284c3880d3080d0170a0150a010ea010ca001660014600106000a6448ad048ac00020048ac000202c8ad048ac000a05908d3080d0170a,
  0x2000020000a05908d3080d0170a0150a010ca010aa001660014600106000e6448ad048ac000005908d3908d4b04d0304c3880d0170a0150a010ea012cb010aa
]
private def s11 : State := State.mk 5 19366430713390589013938418 16735088302196839598699880819018533745831693 4874185211301178739976179 25821255692 606690157 49085340525 591448731863314628691 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w11 : List Nat := [
  0xcc01890000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac088300988d1888d0002039c8d31c8d29c8d09c8d1888d0088c0605000e4a000e60004600051,
  0x180cd000cc000450130b00126000cc000450130b00106000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00000184cd018cd000cc00045000cc000450130b00126000cc00000014cd100cd,
  0x130004500106208ed008ec000450152b018ec00000184ed018ed018ec050500130b000cc000003a86d3286d0286c0284c012ab000a6180cd000cc0000001ccd180cd000cc0903000126000ac00045,
  0x210ad010ac00020124ad210ad010ac00045000ac00045210cd010cc0004500106210cd010cc0130b000003a86d3286d0286c0284c012ab000a6210cd010cc00020124cd210cd010cc00045180cd000cc,
  0x184ad018ad180ad000ac0000001cad180ad000ac00000184ad018ad000ac030900988d1888d0088c00045210ad010ac0004500106210ad010ac0130b000003a86d3286d0286c0284c012ab000a6,
  0x450014600025014ea014ca014aa000e6000c6000a63888d3088d2888d001460152b0130b00126180cd000cc000003a86d3286d0286c0284c014ab010ab000a6180cd000cc090300150b00106000ac,
  0x152a0130b014ea014ca014aa000e6000c6000a64888d3888d3088d2888d00146210cd00045000003a86d3286d0286c0284c014ab010ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc,
  0x1062088d0088c00025098ad018ac000450152b00126098ad018ac000003a86d3286d0286c0284c014ab000a6098ad018ac00025180ad000ac000450014600045180ad000ac00025210cd010cc00025,
  0xec090300004500000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc08830001260a0ad020ac0130b000003a86d3286d0286c0284c010ab000a60a0ad020ac0c070,
  0x45000003a86d3286d0286c0284c012ab010ab000a6210ed010ec00020124ed210ed010ec00045180ed000ec00045000003a86d3286d0286c0284c012ab010ab000a6180ed000ec0000001ced180ed,
  0x214ad120ad210ad010ac00020214ad120ad010ac0001300045210cd010cc00045000003a86d3286d0286c0284c012ab010ab000a6210cd010cc00020124cd210cd010cc00045000cc00045210ed010ec,
  0x10ab000a61810d0010c0000001d0d1810d0010c0903000000014ed104ed010ed100ed000ec00000104ed010ed000ec088300130b010cc00000104cd010cd010cc00000104cd010cd010cc0487000040,
  0x12ab010ab000a6210ed010ec00045000ec000452110d0110c000003a86d3286d0286c0284c012ab010ab000a62110d0110c000451810d0010c00045001260010c000003a86d3286d0286c0284c012ab,
  0x1ced180ed000ec00025000ec000450152b0130b00126000ec0004500000014ed104ed010ed100ed000ec00000104ed010ed000ec018300150b010cc00045210ed010ec000003a86d3286d0286c0284c,
  0x130b000003a86d3286d0286c0284c010ab000a60a0cd020cc00025180ed000ec00045000450152b0130b00126180ed000ec00045000003a86d3286d0286c0284c014ab010ab000a6180ed000ec00000,
  0x3286d0286c0284c012ab010ab000a61810d0010c0000001d0d1810d0010c090300004500000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830001260a0cd020cc,
  0x10ec000003a86d3286d0286c0284c012ab010ab000a6210ed010ec00045000ec000452110d0110c000003a86d3286d0286c0284c012ab010ab000a62110d0110c000451810d0010c00045000003a86d,
  0x14600045000e6000c6000a6001460152b0130b00126000cc0004500000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc018300150b210ad010ac0001300045210ed,
  0x1460152b0130b00126180cd000cc00045000003a86d3286d0286c0284c014ab010ab000a6180cd000cc0000001ccd180cd000cc00025000cc0000100126000e6000c6000a60152a014ea014ca014aa,
  0x28cc3a86d3286d0286c0284c012ab010ab000a60a0ed020ec0c0700005202250018ac00000184ad018ad018ac030502088d00025180cd000cc00045000e6000c6000a60014600025000e6000c6000a6,
  0x201250d2110d0110c000451810d0010c00045001261810d0010c00000428cd028cc3a86d3286d0286c0284c012ab010ab000a61810d0010c0000001d0d1810d0010c090300a0ed0130b0010600000,
  0x12c00045001260012c000000152d1052d0112d1012d0012c000001052d0112d0012c000000152d1012d0012c018302110d00000428cd028cc3a86d3286d0286c0284c012ab010ab000a62110d0110c,
  0x10ec00020214ed120ed010ec00013000452110d0110c000451812d0012c00045001261812d0012c00000028cc3a86d3286d0286c0284c012ab010ab000a61812d0012c0000001d2d1812d0012c00045,
  0xa62110d0110c000451810d0010c000450130b001261810d0010c00000028cc3a86d3286d0286c0284c012ab010ab000a61810d0010c0000001d0d1810d0010c09030210ed00040214ed120ed210ed,
  0x110d0010c000000150d1010d0010c000450004500146000454880d0126b00126000454088d0108b001060004500a30210ed010ec000452110d0110c00000028cc3a86d3286d0286c0284c012ab010ab,
  0x180ed000ec00000184ed018ed000ec0309000052000250010c001400152b0150b00146000450152b0130b001260010c000450150b0130b001060010c000000150d1050d0110d1010d0010c000001050d,
  0x284c012ab010ab000a62110d0110c000201250d2110d0110c000451810d0010c000451810d0010c00000028cc3a86d3286d0286c0284c012ab010ab000a61810d0010c09030180ed00000184ed018ed,
  0x39ccd31ccd29ccd09ccd188cd008cc000520005300053000530012600053000400005300045180ed000ec000450110c000452110d0110c000450130b001062110d0110c00000028cc3a86d3286d0286c,
  0x104ed010ed000ec00000014ed100ed000ec08830000cc000003a86d3286d0286c0284c014ab012ab000a6180cd000cc0000001ccd180cd000cc090300152b018ac00045098cd188cd008cc0005200020,
  0x3a86d3286d0286c0284c014ab012ab010ab000a6210ed010ec00020124ed210ed010ec00025000ec000450150b00146000ec000450130b00126000ec00000014ed104ed010ed100ed000ec00000,
  0x3286d0286c0284c014ab012ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc0004500126180cd000cc00025210ed010ec000000544c014ea014ca014aa001460150b00146210ed010ec,
  0x9cad188ad008ac00025210cd010cc0004500146210cd010cc00120000e6000c6000a6590cd5880d3880d3080d2880d0170a010ea010ca010aa00166001060150b0130b00106210cd010cc000003a86d,
  0x450152b00146000450152b00126180cd000cc00045000cc000003a86d3286d0286c0284c014ab012ab000a6180cd000cc0000001ccd180cd000cc09030098ad188ad008ac0002039cad31cad29cad,
  0x5880d3880d3080d2880d0170a010ea010ca010aa00166001060150b0130b00106210cd010cc000003a86d3286d0286c0284c014ab012ab000a6210cd010cc00020124cd210cd010cc00025180cd000cc,
  0x1048d0108d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c088300104a000460001300025210cd010cc00045210cd0014000126000e6000c6000a6590cd,
  0x14cd100cd000cc01890012eb180ad000ac000003ac6d4286d3286d0286c4a84d0284c012ab010ab000a6180ad000ac0000001cad180ad000ac090300130b001260008c000000148d1008d0008c00000,
  0x3446d2c46d0446c010eb00106000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00045000cc00000014cd100cd000cc000004386d3386d2b86d0386c4b84d0384c010eb000e6000cc00000,
  0xac000003c46d3446d2c46d0446c00106000ac00045180cd000cc000010016600146000c6000a6580cd500cd5808d5008d5a02d5202d0172a0152a012ca012aa001660014600126180cd000003c46d,
  0x12eb000ec00000014ed100ed000ec01890000000a0cd3c46d3446d2c46d0446c0010600045012eb0a0cd020cc000003ac6d4286d3286d0286c4a84d0284c012ab010ab000a60a0cd020cc0c070180ad,
  0x2c46d0446c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec0000001ced180ed000ec00025000ec01504014ea014ca014aa00146000ec0152b00000014ed100ed000ec00045,
  0x45012eb010eb210cd010cc00040214cd120cd210cd010cc00020214cd120cd010cc00013000130002500e6a00c6a00a6a0c6480a648000e6000c6000a600066180ed000ec00045000003c46d3446d,
  0x3ac6d4286d3286d0286c4a84d0284c012ab010ab000a6210ad010ac00020124ad210ad010ac000450172b210cd010cc00045000e6000c6000a6390cd0150a00146210cd0152b00040214cd120cd210cd,
  0x104cd010cd010cc00000104cd010cd010cc08870210ad010ac000003c46d3446d2c46d0446c00106210ad010ac000004386d3386d2b86d0386c4b84d0384c012eb010eb000e6210ad010ac00000,
  0x1850d0190d0010c000250010c000450152b00045012eb0010c000000150d1010d0010c0189000045012eb0a0ed020ec000003ac6d4286d3286d0286c4a84d0284c012ab010ab000a60a0ed020ec0c070,
  0xe6000c6000a6510cd390ad0150a001461810d0152b00045000003c46d3446d2c46d0446c001060010c000001850d0190d1810d0010c000001850d0190d1810d0010c0000001d0d1810d0010c00000,
  0x10cc01504014ea014ca014aa00146010cc0152b000450172b210ed010ec00045012eb010eb210ed010ec00040214ed120ed210ed010ec0001300013000251810d0010c01504014ea014ca014aa00146,
  0x286c0284c010ab000a6180ad000ac0000001cad180ad000ac090300008c000450172b210cd010cc00040214cd120cd210cd00045012eb010eb210cd010cc00040214cd120cd210cd010cc000450172b,
  0x1ccd180cd000cc00025000cc00045000cc00000014cd100cd000cc000004386d3386d2b86d0386c0384c010eb000e6000cc00000014cd100cd000cc01890180ad000ac000003ac6d4286d3286d,
  0x3c46d3446d2c46d0446c00106000ac00025180cd000cc01504014ca014aa00146180cd000cc014eb00045180cd000cc000003c46d3446d2c46d0446c010eb00106000cc00000184cd018cd180cd000cc,
  0x18cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00025000cc0004500000014cd100cd000cc00045012eb000cc00000014cd100cd000cc018900130b00126180ad000ac00000,
  0x98cd188cd008cc0002031ccd29ccd09ccd188cd008cc06050180ad000ac00025180cd000cc01504014ea014ca014aa00146180cd000cc0152b000003c46d3446d2c46d0446c00106000cc00000184cd,
  0x4286d3286d0286c0284c010ab000a6210ad010ac00020124ad210ad010ac000130001300045208cd00025208cd008cc000450170b00166008cc00045188cd008cc00025098cd188cd0130b00025010eb,
  0x98cd188cd008cc0002031ccd29ccd09ccd188cd008cc06050210ad010ac000003c46d3446d2c46d0446c00106210ad010ac000004386d3386d2b86d0386c0384c010eb000e6210ad010ac000003ac6d,
  0x3ac6d4286d3286d0286c0284c010ab000a62108d0108c000201248d2108d0108c000130001300045208cd00025208cd008cc00045188cd008cc00045188cd008cc00025098cd188cd0130b00025010eb,
  0x3ac6d4286d3286d0286c0284c010ab000a60a0ad020ac0c0702108d0108c000003c46d3446d2c46d0446c001062108d0108c000004386d3386d2b86d0386c0384c010eb000e62108d0108c00000,
  0x1300045208cd00025098cd188cd008cc00045188cd008cc00045098cd188cd0130b000004386d3386d2b86d0386c0384c010eb000e6008cc0002031ccd29ccd09ccd188cd008cc060500a0ad020ac,
  0xcc000450152b0004500000014cd100cd000cc00045012eb000cc00000014cd100cd000cc00000014cd100cd000cc018900130b001260a0ad020ac000000a0ad3c46d3446d2c46d0446c0010600013,
  0x3908d0150a00146180cd0152b00045000003c46d3446d2c46d0446c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc00000184cd018cd000cc00025,
  0x14cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830010eb210ad010ac00040214ad120ad210ad010ac000130001300025180cd000cc00045000e6000c6000a6,
  0xe6000cc000003ac6d4286d3286d0286c0284c010ab00eab000a6180cd000cc0000001ccd180cd000cc00025000cc000450130b012eb00126000cc00000014cd100cd000cc00000104cd010cd000cc,
  0x144a001460004600045210ad010ac00040214ad120ad210ad00025180cd000cc000450130b012eb00126180cd000cc000003c46d3446d2c46d0446c00106000cc000004386d3386d2b86d0386c0384c,
  0x580ad100ad000ac088300166a0146a146480016600146000660988d1888d0002051c8d31c8d29c8d09c8d0988d1888d0088c0002051c8d31c8d29c8d09c8d1888d0088c0605000e6a000e60001800071,
  0x386c33c4d2bc4d5b84d5384d0384c012eb010eb000e6000cc00000014cd100cd000cc01890000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x184cd018cd000cc0000001ccd180cd000cc00000184cd018cd000cc000003dc4d35c4d2dc4d05c4c0172b0170b00166000cc00000014cd100cd000cc000450130b00126000cc000005386d3386d2b86d,
  0xa6000cc0000001ccd180cd000cc0903000126000ac0000001ccd180cd000cc0000001ccd180cd000cc000450130b00126000cc000450130b00106000cc0000001ccd184cd018cd180cd000cc00000,
  0x35c4d2dc4d05c4c0172b0170b00166018ec00000184ed018ed018ec00000184ed018ed018ec050500130b000cc0000001ccd180cd000cc000003ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab,
  0x210cd010cc0000001ccd180cd000cc0000001ccd180cd000cc000130004500106208ed008ec000005386d3386d2b86d0386c33c4d2bc4d5b84d5384d0384c012eb010eb000e6208ed008ec000003dc4d,
  0x130b000005386d3386d2b86d0386c33c4d2bc4d5b84d5384d0384c012eb000e6210cd010cc000003ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab000a6210cd010cc00020124cd590cd390cd,
  0x124ad590ad390ad210ad010ac00025000ac00000014ad100ad000ac000250172b210cd010cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146210cd010cc0004500106210cd010cc,
  0x106210ad010ac0130b000005386d3386d2b86d0386c33c4d2bc4d5b84d5384d0384c012eb000e6210ad010ac000003ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab000a6210ad010ac00020,
  0x180ad000ac00000184ad018ad000ac030900146a0126a1464800146000660988d1888d0088c00025210ad010ac000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146210ad010ac00045,
  0x1ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc00001000a6000cc090300170b0130b00106000ac0000001cad184ad018ad180ad000ac00000184ad018ad000ac0000001cad,
  0x10cc01504010ea010ca010aa001460010600001000e6210cd010cc00001000a6210cd010cc00020124cd390cd210cd010cc00100000e6000c6000a63088d2888d016ea016ca016aa001660172b00166,
  0x1660000001cad180ad000ac0000001cad180ad000ac00001000e6000c6000a6390cd3088d2888d0172a00166210cd000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146210cd,
  0x16eb012eb000e6098ad018ac000003ac6d5286d3286d0286c5284d4a84d3a84d0284c016ab012ab000a6098ad018ac0000100106000e6000c6000a63088d2888d0170a016ea016ca016aa001660172b,
  0x3d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b00146098ad018ac000003cc4d34c4d2cc4d04c4c0172b00126098ad018ac000005386d3386d2b86d0386c33c4d2bc4d5384d4b84d0384c,
  0x166a0146a14648001660014600066000003ac6d5286d3286d0286c3a84d0284c010ab000a60a0ad020ac0c070001062088d0088c000005386d3386d2b86d0386c33c4d2bc4d0384c000e62088d0088c,
  0x104cd004cc010cd00000104cd004cc010cd00013001460004500146000450014600045001460004500146000130014600045001460004500146000450014600045001460ff50001260a0ad020ac0130b,
  0x18cc00000184cd004cc018cd018cc00000184cd004cc018cd00000184cd004cc018cd000130004500146010cc0004500146010cc00000104cd004cc010cd010cc00000104cd004cc010cd010cc00000,
  0x98cd018cc00025012ab010ab098cd018cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ccd01ccc000130004500146018cc0004500146018cc00000184cd004cc018cd,
  0x546c3d44d3544d2d44d0544c0152b0150b00146214cd014cc00013000130001300000000130004500146018cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ccd01ccc,
  0x130016600066000130004500146010cc00025012eb010eb210cd010cc000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214cd014cc210cd010cc000003d46d3546d2d46d,
  0x88300130b010cc0166a0146a1464800166001460006600000104cd010cd010cc00000104cd010cd010cc0487000040394ad214ad120ad210ad010ac00020394ad214ad120ad010ac000130014600066,
  0x3ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab010ab000a60010c0000001d0d1810d0010c0903000000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec,
  0xe62110d0110c000003ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab010ab000a62110d0110c0000001d0d1810d0010c0000001d0d1810d0010c00045001260010c0000001d0d1810d0010c,
  0x10aa00146001060170b2110d0110c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b001462110d0110c000005386d3386d2b86d0386c33c4d2bc4d5b84d5384d0384c012eb010eb,
  0x5b84d5384d0384c012eb010eb000e6210ed010ec000003ac6d5286d3286d0286c5a84d5284d3a84d0284c012ab010ab000a6210ed010ec000250170b000ec00000014ed100ed000ec01504010ea010ca,
  0x594cd010cc0130b0166a0126a0016600066000250170b210ed010ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146210ed010ec000005386d3386d2b86d0386c33c4d2bc4d,
  0x10600000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec018300170b010cc0130b0146a0126a146480014600066000003d46d3546d2d46d0546c0152b0150b00146,
  0x10ca010aa00146001060000001ced180ed000ec00001000a6000ec0000001ced180ed000ec00000014ed100ed000ec000003cc4d34c4d2cc4d04c4c0172b00126000ec01504010ea010ca010aa00146,
  0x1260a0cd020cc0130b0166a0146a14648001660014600066000003ac6d5286d3286d0286c3a84d0284c010ab000a60a0cd020cc000250000001ced180ed000ec0000001ced180ed000ec01504010ea,
  0x4ec010ed010ec00000104ed004ec010ed00000104ed004ec010ed00013001460004500146000450014600045001460004500146000130014600045001460004500146000450014600045001460ff50,
  0x184ed004ec018ed018ec00000184ed004ec018ed018ec00000184ed004ec018ed00000184ed004ec018ed000130004500146010ec0004500146010ec00000104ed004ec010ed010ec00000104ed,
  0x150b0014609ced01cec098ed018ec00025012ab010ab098ed018ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b0014609ced01cec000130004500146018ec0004500146018ec,
  0x3d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214ed014ec00013000130001300000000130004500146018ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b,
  0x166a0126a00166000660001300146000660001300166000660001300025012eb010eb210ed010ec000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b0150b00146214ed014ec210ed010ec,
  0x14cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc018300170b210ad010ac0130b0146a0126a14648001460006600040594ad394ad214ad120ad210ad010ac0130b,
  0xcc0000001ccd180cd000cc01724016ea016ca016aa0016600000014cd100cd000cc000003cc4d34c4d2cc4d04c4c0172b00126000cc01504010ea010ca010aa001460010600000104cd010cd000cc,
  0x184ad018ad018ac030502088d00001000e6000c6000a6390ad0172a001660000001ccd180cd000cc0000001ccd180cd000cc01504010ea010ca010aa00146001060000001ccd180cd000cc00001000a6,
  0x10ab000a6000ec0000001ced180ed000ec090300a0cd0130b00106000003ac6d5286d3286d0286c3a84d0284c012ab010ab000a60a0cd020cc0c070018ac00000504ad184ad018ad018ac00000504ad,
  0x546c0152b0150b0166a0126a001660014600066180ed000ec000450166a0146a1464800166001460012600066180ed000ec0000001ced180ed000ec000003ac6d5286d3286d0286c3a84d0284c012ab,
  0x5286d3286d0286c3a84d0284c012ab010ab000a6210ed010ec00020124ed390ed210ed010ec000003cc4d34c4d2cc4d04c4c001260146a0126a146480014600066180ed000ec000003d46d3546d2d46d,
  0x10c000000150d1050d0110d1010d0010c000001050d0110d0010c000000150d1010d0010c01830210ed000005386d3386d2b86d0386c33c4d2bc4d0384c012eb010eb000e6210ed010ec000003ac6d,
  0x10c0000001d0d1810d0010c000003ac6d5286d3286d0286c3a84d0284c012ab010ab000a60010c0000001d0d1810d0010c000450010c000000150d1010d0010c00045001260010c000001050d0110d,
  0x4c4c001260146a0126a1464800146000661810d0010c000003d46d3546d2d46d0546c0152b0150b0166a0126a0016600146000661810d0010c000450166a0146a14648001660014600126000661810d,
  0x180ed000ec09030210cd00040394cd214cd120cd210cd010cc00020394cd214cd120cd010cc00013001460006600013001660006600045210ed010ec000450150b210ed010ec000003cc4d34c4d2cc4d,
  0x14600066180ed000ec000450130b0166a0146a1464800166001460012600066180ed000ec0000001ced180ed000ec000003ac6d5286d3286d0286c3a84d0284c012ab010ab000a6000ec0000001ced,
  0x3a84d0284c012ab010ab000a6210ed010ec000003cc4d34c4d2cc4d04c4c001260130b0146a0126a146480014600066180ed000ec000003d46d3546d2d46d0546c0152b0150b0130b0166a0126a00166,
  0x120cd210cd010cc0130b0166a0126a001660006600045210ed010ec00045210ed010ec000005386d3386d2b86d0386c33c4d2bc4d0384c012eb010eb000e6210ed010ec000003ac6d5286d3286d0286c,
  0x3a84d0284c016ab012ab000a6000cc0000001ccd180cd000cc090300172b018ac000003cc4d34c4d2cc4d04c4c0172b00126210cd010cc0130b0146a0126a14648001460006600040594cd394cd214cd,
  0x130b00126000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec08830000cc0000001ccd180cd000cc000003ac6d5286d3286d0286c,
  0x12eb010eb000e6210ed010ec000003ac6d5286d3286d0286c3a84d0284c016ab012ab010ab000a6210ed010ec00020124ed390ed210ed010ec000450170b00166000ec00000014ed100ed000ec00045,
  0x166a0146a14648001460012600066180cd000cc00000390ed51cad05c4c016ea016ca016aa001660170b00166210ed010ec00025210ed010ec000005386d3386d2b86d0386c33c4d2bc4d0384c016eb,
  0x3286d0286c3a84d0284c016ab012ab000a6210cd010cc00020124cd390cd210cd010cc000003d46d3546d2d46d0546c0152b0166a0126a0014600066180cd000cc000003dc4d35c4d2dc4d05c4c00166,
  0xa6390cd5080d3080d2880d0150a010ea010ca010aa00146001060170b0130b00106210cd010cc000005386d3386d2b86d0386c33c4d2bc4d0384c016eb012eb000e6210cd010cc000003ac6d5286d,
  0x126a146480014600066098ad188ad008ac0002051cad31cad29cad09cad098ad188ad008ac0002051cad31cad29cad09cad188ad008ac0004500166210cd010cc00025210cd010cc00120000e6000c6,
  0x1848d0188d0008c000001848d0188d0008c0000001c8d1808d0008c000001848d0188d0008c030900166a0146a0126a1464800166001460006600013000003cc4d34c4d2cc4d04c4c001260172b0146a,
  0x14ed104ed010ed100ed000ec00000014ed580ed100ed000ec01830010eb000cc00000014cd100cd000cc00000014cd100cd000cc0289000000184ad018ad018ac030500130b001060008c00000,
  0x5a84d5284d4a84d0284c012ab010ab00eab000a6000ec0000100146001060170b000ec00000014ed100ed000ec000003cc4d34c4d2cc4d04c4c012eb00126000ec01504010ca010aa001660014600106,
  0x3cc4d34c4d2cc4d04c4c00126000cc0000001ced180ed000ec0000001ced180ed000ec000005386d3386d2b86d0386c5b84d5384d4b84d0384c012eb000e6000ec000003ac6d5286d3286d0286c,
  0x3ac6d5286d3286d0286c5a84d5284d4a84d0284c012ab010ab000a6098cd018cc0002018ccd318cd298cd098cd018cc000003dc4d35c4d2dc4d05c4c0172b0170b00166000cc00000014cd100cd000cc,
  0x3d44d3544d2d44d0544c0152b0150b00146098cd018cc000003cc4d34c4d2cc4d04c4c00126098cd018cc000005386d3386d2b86d0386c5b84d5384d4b84d0384c012eb010eb000e6098cd018cc00000,
  0x10ca010aa001460010600000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed580ed100ed000ec018300170b098cd018cc000003d46d3546d2d46d0546c,
  0x3286d0286c5a84d5284d4a84d0284c016ab012ab010ab000a6000ec000003dc4d35c4d2dc4d05c4c0172b0016600000014ed100ed000ec000003cc4d34c4d2cc4d04c4c0172b00126000ec01504010ea,
  0x98ad008ac0002031cad29cad09cad188ad008ac000003dc4d35c4d2dc4d05c4c0172b0170b00166018ac0000001ced180ed0000001ced180ed000ec000010014600106010eb000ec000003ac6d5286d,
  0x2cc4d04c4c00126000cc01504010ca010aa00166001460010600000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd580cd100cd000cc01830012eb010eb,
  0x5b84d5384d4b84d0384c000e6000cc000003ac6d5286d3286d0286c5a84d5284d4a84d0284c012ab010ab00eab000a6000cc0000100146001060170b000cc00000014cd100cd000cc000003cc4d34c4d,
  0x1808d0008c0002031cad29cad09cad098ad188ad008ac0002031cad29cad09cad098ad188ad0000001ccd180cd000cc0000001ccd180cd000cc0000001ccd180cd000cc000005386d3386d2b86d0386c,
  0xe60988d0188c000003ac6d5286d3286d0286c5a84d5284d4a84d0284c012ab000a60988d0188c0002018c8d3188d2988d0988d0188c0000001c8d1808d0008c0000001c8d1808d0008c0000001c8d,
  0x188c000003d46d3546d2d46d0546c3d44d3544d2d44d0544c0152b001460988d0188c000003cc4d34c4d2cc4d04c4c001260988d0188c000005386d3386d2b86d0386c5b84d5384d4b84d0384c012eb,
  0x100cd000cc00000104cd010cd000cc00000014cd580cd100cd000cc018300170b0130b00106208ad008ac00025208ad008ac0002031cad29cad09cad098ad188ad00025012eb098ad008ac060500988d,
  0x3dc4d35c4d2dc4d05c4c0172b0016600000014cd100cd000cc000003cc4d34c4d2cc4d04c4c0172b00126000cc01504010ea010ca010aa001460010600000104cd010cd000cc00000014cd104cd010cd,
  0x180cd000cc01504010ea010ca010aa0014600106000010014600106010eb000cc000003ac6d5286d3286d0286c5a84d5284d4a84d0284c016ab012ab010ab000a6000cc0000001ccd180cd000cc00000,
  0x60000600001300000208ad3cc4d34c4d2cc4d04c4c0172b001260000001ccd180cd0000001ccd180cd000cc0000001ccd
]
private def s12 : State := State.mk 5 19347536635773090395082994 11157179743628816305608244253996989223644941 703000696030879475699 25821255692 606395245 49085340525 591448731863314628691 324597781820940991120818300781324 150995524 4064 [(0, 8, 4), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w12 : List Nat := [
  0x148d1008d0008c000001048d0108d0008c000000148d1048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c088300104a0001800c4a000c60005100a4a000a60005100012,
  0x304c010cb000c6000cc00000014cd100cd000cc01890012cb180ad000ac000003ac6d32c6d4286d0286c4a84d0284c012ab010ab000a6180ad000ac0000001cad180ad000ac090300130b001260008c,
  0x172a0152a012aa001660014600126000003c46d3446d2c46d0446c010eb010cb00106000ec00000184ed018ed180ed000ec0000001ced180ed000ec03090012eb000cc000004306d2b06d0306c4b04d,
  0x32c6d4286d0286c4a84d0284c012ab010ab00eab00cab000a6098ed018ec0002018ced298ed098ed018ec00025180ed000ec0000001ced580ed500ed180ed5808d5008d3cc4d34c4d04c4c5a02d5202d,
  0x25098ed018ec00000598ed518ed298ed5808d5008d3cc4d34c4d04c4c5a02d5202d0172a0152a012aa001660014600126000004306d2b06d0306c4b04d0304c010cb00ecb000c6018ec000003ac6d,
  0x3c46d3446d2c46d0446c010cb00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc000450164a0016600046100cd000cc00000014cd100cd000cc,
  0x180ad000ac000003c46d3446d2c46d0446c00106000ac00045180cd000cc000010016600146000e6000a6580cd500cd5808d5008d5a02d5202d3a02d0172a0152a012ea012aa001660014600126180cd,
  0x45012cb000ec00000014ed100ed000ec01890000000a0cd3c46d3446d2c46d0446c0010600045012cb0a0cd020cc000003ac6d32c6d4286d0286c4a84d0284c012ab010ab000a60a0cd020cc0c070,
  0xec0000001ced180ed000ec000003d46d3546d2d46d0546c001460152b0150b0144a00046100ed000ec01504014ea014ca014aa0164a001660014600046100ed000ec0152b00000014ed100ed000ec,
  0x120cd010cc00013000130002500e6a00c6a00a6a0a648000e6000c6000a600066180ed000ec00045000003c46d3446d2c46d0446c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed,
  0x210cd010cc00025000e6000c6000a6390cd310cd0150a0164a001660014600046120cd210cd0152b00040214cd120cd210cd00045012cb010cb210cd010cc00040214cd120cd210cd010cc00020214cd,
  0x10cb000c6210ad010ac000003ac6d32c6d4286d0286c4a84d0284c012ab010ab000a6210ad010ac00020124ad210ad010ac000003d46d3546d2d46d0546c001460172b0152b0150b0144a00046120cd,
  0xa0cd020cc000003ac6d32c6d4286d0286c4a84d0284c012ab010ab000a60a0cd020cc0c070210ad010ac000003c46d3446d2c46d0446c00106210ad010ac000004306d2b06d0306c4b04d0304c012cb,
  0x152b0144a00046100ed000ec000450164a0016600046100ed0152b00000014ed100ed000ec00045012cb000ec00000014ed100ed000ec01890000000a0cd3c46d3446d2c46d0446c0010600045012cb,
  0x180ed000ec00045180ed0152b00045000003c46d3446d2c46d0446c00106000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec0000001ced180ed000ec00000184ed018ed000ec00045,
  0xac090300164a00166000461008d0008c000450172b0152b0144a00046120cd210cd010cc00040214cd120cd210cd00045012cb010cb210cd010cc00040214cd120cd210cd010cc000130001300045,
  0x25000cc000005b06d4306d2b06d0306c0304c010cb000c6000cc00000014cd100cd000cc01890180ad000ac000003ac6d32c6d5a86d4286d0286c0284c010ab000a6180ad000ac0000001cad180ad,
  0x3c46d3446d2c46d0446c010cb00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd580cd180cd000cc00000014cd100cd000cc00045000cc00000014cd100cd000cc,
  0x12cb000cc00000014cd100cd000cc018900130b00126180ad000ac000003c46d3446d2c46d0446c00106000ac00025180cd000cc01504014ea014aa00146180cd000cc014cb00025180cd000cc00000,
  0x3c46d3446d2c46d0446c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd580cd180cd000cc00000014cd100cd000cc0004500000014cd100cd000cc00045,
  0x4286d0286c0284c010ab000a6210ad010ac00020124ad210ad010ac000003dc6d35c6d2dc6d05c6c0170b00166180ad000ac000450172b180cd000cc01504014ea014ca014aa00146180cd000cc0152b,
  0x286c0284c016ab010ab000a60a0cd020cc0c070210ad010ac000003c46d3446d2c46d0446c00106210ad010ac000005b06d4306d2b06d0306c0304c010cb000c6210ad010ac000003ac6d32c6d5a86d,
  0x10cb210cd010cc00040214cd120cd210cd010cc0001300013000450172b0130b001260a0cd020cc000000a0cd3c46d3446d2c46d0446c0170b00106000250a0cd020cc000003ac6d32c6d5a86d4286d,
  0x4286d0286c0284c010ab000a62108d0108c000201248d2108d0108c0000100126000e6000c6000a6390cd310cd0152a014ea014ca014aa001460150b00146210cd010cc00040214cd120cd210cd00025,
  0x3ac6d32c6d4286d0286c0284c010ab000a60a0ad020ac0c0702108d0108c000003c46d3446d2c46d0446c001062108d0108c000004306d2b06d0306c0304c010cb000c62108d0108c000003ac6d32c6d,
  0x45188cd008cc0164a001660004600045098cd188cd0130b00025010eb098cd188cd008cc000004306d2b06d0306c0304c010cb000c6008cc0002029ccd09ccd188cd008cc060500a0ad020ac00000,
  0x14cd100cd000cc018900130b001260a0ad020ac000000a0ad3c46d3446d2c46d0446c00106000130004600013001660004600045208cd00025208cd008cc00025098cd188cd008cc0144a00046,
  0x1ccd180cd000cc00000184cd018cd000cc000450152b0144a00046100cd000cc000450164a0016600046100cd0152b0004500000014cd100cd000cc00045012cb000cc00000014cd100cd000cc,
  0x10ac00040214ad120ad210ad010ac000130001300045180cd000cc00045180cd0152b00045000003c46d3446d2c46d0446c00106000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc,
  0x12cb00126000cc00000014cd100cd000cc00000104cd010cd000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830010cb210ad,
  0x25180cd000cc000004306d2b06d0306c0304c000c6000cc000003ac6d32c6d4286d0286c0284c010ab00cab000a6180cd000cc0000001ccd180cd000cc000250144a00046100cd000cc000450130b,
  0x10cd000cc00000014cd100cd000cc018300144a00046120ad210ad010ac00040214ad120ad210ad00025180cd000cc000450130b012cb00126180cd000cc000003c46d3446d2c46d0446c00106000cc,
  0xa6390ad310ad0172a016ea016ca016aa001660170b00166000450172b0152b0130b00126000cc00000014cd100cd000cc00000104cd010cd000cc00000014cd104cd010cd100cd000cc00000104cd,
  0x3c46d3446d2c46d0446c0170b0150b00106000cc00025180cd000cc000003ac6d32c6d5286d4286d0286c0284c016ab014ab010ab000a6180cd000cc0000001ccd180cd000cc0000100126000e6000c6,
  0x1048d0108d0008c000000148d1008d0008c088300164a0144a0016600146000460004500001000e6000c6000a63a02d3202d012ea012ca012aa001260172b0152b0130b00126180cd000cc00000,
  0x8cc06050010cb180ad000ac000003ac6d32c6d5a86d5286d0286c0284c010ab000a6180ad000ac0000001cad180ad000ac090300008c000001048d0108d0008c000000148d1048d0108d1008d0008c,
  0x208cd008cc000005b06d5306d2b06d0306c0304c000c6208cd008cc00045098cd188cd00025098cd188cd008cc000005b06d5306d2b06d0306c0304c000c6008cc0002059ccd51ccd29ccd09ccd188cd,
  0x180cd000cc0000001ccd580cd500cd180cd000cc00000014cd100cd000cc0004500045012cb000cc00000014cd100cd000cc018900130b00126180ad000ac00045208cd0004500106208cd008cc00025,
  0x10ab000a6210ad010ac00020124ad210ad010ac000003d46d3546d2d46d0546c0150b00146180ad000ac000450152b180cd000cc0004500106000cc00000184cd018cd180cd000cc00000184cd018cd,
  0x98cd188cd00025098cd188cd008cc0002059ccd29ccd09ccd188cd008cc06050210ad010ac000005b06d5306d2b06d0306c0304c010cb000c6210ad010ac000003ac6d32c6d5a86d5286d0286c0284c,
  0x5a86d5286d0286c4a84d0284c012ab000a60a0cd020cc0c07000000104ad010ad010ac00000104ad010ad010ac08870001260008c00045208cd000450150b00106208cd008cc00045208cd008cc00045,
  0x208ed008ec00045188ed00025012eb098ed188ed008ec000005b06d5306d2b06d0306c4b04d0304c000c6008ec0002059ced51ced29ced09ced188ed008ec06050012cb0a0cd020cc000003ac6d32c6d,
  0x130b000ec00045012cb180ed000ec000003ac6d32c6d5a86d5286d0286c0284c012ab000a6180ed000ec0000001ced180ed000ec0903000045208ed0004500106208ed008ec0130b010cb00025012eb,
  0x152b1810d0010c00045000001850d0190d1810d0010c000001850d0190d1810d0010c0000001d0d5810d5010d1810d0010c000000150d1010d0010c00045012cb0010c000000150d1010d0010c01890,
  0x2b06d0306c0304c012cb000c6210ed010ec000003ac6d32c6d5a86d5286d0286c0284c012ab000a6210ed010ec00020124ed210ed010ec000003d46d3546d2d46d0546c0152b00146180ed000ec00045,
  0x180ed000ec0000001ced180ed000ec09030012cb210cd010cc00040214cd120cd210cd010cc00020214cd120cd010cc00013000450152b210ed010ec0004500106210ed010ec0130b000005b06d5306d,
  0x152b014cb00146180ed000ec000450130b000ec00025012eb180ed000ec000005b06d5306d2b06d0306c4b04d0304c000c6000ec000003ac6d32c6d5a86d5286d0286c4a84d0284c012ab00cab000a6,
  0x130b010cb000005b86d5386d2b86d0386c4b84d0384c012eb00ecb000e6210ed010ec000003ac6d32c6d5a86d5286d0286c4a84d0284c012ab00cab000a6210ed010ec000003d46d3546d2d46d0546c,
  0x546c0152b00146010ac00040214cd120cd210cd010cc000250152b210ed010ec000010016600146000e6000a6390ed5880d5080d3880d2880d0170a0150a010ea010aa001660014600106210ed010ec,
  0x32c6d5a86d5286d0286c4a84d0284c012ab00cab000a6180cd000cc0000001ccd180cd000cc09030012cb210ad010ac00040214ad120ad210ad010ac00020214ad120ad010ac000003d46d3546d2d46d,
  0xcab000a6210cd010cc000003d46d3546d2d46d0546c0152b014cb00146180cd000cc000450130b000cc00025012eb180cd000cc000005b06d5306d2b06d0306c4b04d0304c000c6000cc000003ac6d,
  0x170a0150a010ea010aa001660014600106210cd010cc0130b010cb000005b86d5386d2b86d0386c4b84d0384c012eb00ecb000e6210cd010cc000003ac6d32c6d5a86d5286d0286c4a84d0284c012ab,
  0x32c6d5a86d5286d0286c4a84d0284c012ab010ab000a6180cd000cc0000001ccd180cd000cc09030210ad0130b000250152b210cd010cc000010016600146000e6000a6390cd5880d5080d3880d2880d,
  0x284c012ab010ab000a60a0ed020ec000003d46d3546d2d46d0546c0152b0150b00146010ec00000104ed010ed010ec00000104ed010ed010ec0487000106000cc00045012cb180cd000cc000003ac6d,
  0x1300045000010016600146000e6000a6580cd500cd390ad5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb0a0ed020ec000003ac6d32c6d5a86d5286d0286c4a84d,
  0x2b06d0306c4b04d0304c012cb010cb000c6210cd010cc000003ac6d32c6d5a86d5286d0286c4a84d0284c012ab010ab000a6210cd010cc000003d46d3546d2d46d0546c0152b0150b00146180cd000cc,
  0x2108d0108c000003ac6d32c6d5a86d5286d0286c0284c000a62108d0108c000201248d2108d0108c000000148d1008d0008c00040214ad120ad210ad010ac000450152b210cd010cc000005b06d5306d,
  0x130b00126000ac00000104ad010ad000ac00000014ad104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac01830001062108d0108c000005b06d5306d2b06d0306c0304c000c6,
  0x45188cd000010016600146000e6000a63908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb098cd188cd008cc0002059ccd51ccd29ccd09ccd188cd008cc06050,
  0x5a86d5286d0286c4a84d0284c012ab010ab000a60a0ed020ec0c070000010016600146000e6000a63908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb208cd008cc,
  0x10cb210ed010ec00040214ed120ed210ed010ec0001300045000a0388cd288cd3908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb010cb0a0ed020ec000003ac6d32c6d,
  0xac0000001cad180ad000ac00000014ad100ad000ac00045208cd00040214ed120ed210ed010ec000a0388cd288cd3908d5880d5080d3880d2880d0170a0150a010ea010aa001660014600106012cb,
  0x18ac030502108d0108c000003d46d3546d2d46d0546c0150b00146180ad000ac000450130b00126180ad000ac00045010cb180ad000ac000003ac6d32c6d5a86d5286d0286c0284c010ab000a6180ad,
  0x150b0014600045180cd000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc00000184cd018cd000cc03090018ac00000584ad504ad184ad018ad018ac00000584ad504ad184ad018ad,
  0x14cb010cb000c6098cd018cc000003ac6d32c6d5a86d5286d0286c0284c014ab010ab000a6098cd018cc0002018ccd598cd298cd098cd018cc00045180cd000cc00000180cd3d46d3546d2d46d0546c,
  0xec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec01830000450152b00126098cd018cc0130b000005b06d5306d2b06d0306c0304c,
  0x451890d00025012cb010cb0990d1890d0090c060500152b0130b00126000ec000452090d0130b00045010cb2090d0090c000450990d1890d0130b00025010cb0990d1890d0090c060500150b00106,
  0x126180ed000ec00045180ed000ec000003ac6d32c6d5a86d5286d0286c0284c014ab010ab000a6180ed000ec0000001ced180ed000ec00000014ed100ed000ec000452090d00045012cb2090d0090c,
  0x14ed100ed000ec01830208cd008cc00045098cd188cd008cc0002059ccd29ccd09ccd188cd008cc0605000045098cd018cc000003dc6d35c6d2dc6d05c6c0170b00166180ed000ec000450152b0130b,
  0x180ed000ec00000014ed100ed000ec000450152b012cb00126000ec00045000ec00000104ed010ed000ec00000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000,
  0x166180ed000ec00045000ec00025180ed000ec000005b06d5306d2b06d0306c0304c014cb000c6180ed000ec000003ac6d32c6d5a86d5286d0286c0284c014ab00cab000a6180ed000ec0000001ced,
  0x126000ec0004500000104ed010ed000ec00000014ed104ed010ed100ed000ec00000104ed010ed000ec00000014ed100ed000ec018300150b00106208cd008cc000003dc6d35c6d2dc6d05c6c016cb,
  0x170b00166180ed000ec0004500025010cb180ed000ec000003ac6d32c6d5a86d5286d0286c0284c014ab010ab000a6180ed000ec0000001ced180ed000ec00000014ed100ed000ec000450152b0130b,
  0x1048d0108d0008c000000148d1008d0008c088300164a0144a0104a00166001460004600045098ad188ad00045098ad188ad008ac0002059cad29cad09cad188ad008ac000003dc6d35c6d2dc6d05c6c,
  0x10ab000a6000ec0189000000104cd010cd010cc00000104cd010cd08870012ab180ad000ac0000001cad180ad000ac090300130b001260008c000000148d1008d0008c000001048d0108d0008c00000,
  0x14600126000003c46d3446d2c46d0446c010cb010ab001060010c000001850d0190d1810d0010c0000001d0d5810d5010d1810d0010c03090012cb000ec000005a86d5286d4286d0286c4a84d0284c,
  0x18d0d5990d5190d0990d0190c0000034c4d2cc4d04c4c2a42d3a02d0172a012ea00166001260152b014cb1810d0010c0000001d0d5810d5010d1810d34c4d2cc4d04c4c3a02d0172a0152a012ea00166,
  0x172a0152a012ea001660014600126000005b86d5386d4386d0386c4b84d0384c012eb010eb00ecb00eab000e60990d0190c000005a86d5286d4286d0286c4a84d0284c010ab00cab000a60190c00020,
  0xec0000001ced580ed500ed180ed000ec00000014ed100ed000ec0000034c4d2cc4d04c4c2a42d3a02d0172a012ea00166001260152b0990d0190c000005990d5190d3990d34c4d2cc4d04c4c3a02d,
  0x152b180ed000ec000010016600146000e6000c6580ed500ed3a02d3202d0172a0152a012ea012ca001660014600126180ed000003c46d3446d2c46d0446c010ab00106000ec00000184ed018ed180ed,
  0x120cd210cd00045012cb010cb210cd010cc00000210cd5a86d5286d4286d0286c4a84d0284c010ab000a600020214cd120cd010cc000003d46d3546d2d46d0546c0152b0150b014ab00146010cc00045,
  0x10ab000a6210ad010ac00020124ad210ad010ac000003d46d3546d2d46d0546c0152b0150b00146180ad000ac000003c46d3446d2c46d0446c00106000ac00040214cd120cd210cd010cc00040214cd,
  0x12ab0010c0189000045012ab0a0ed020ec0c07000000104cd010cd010cc088700152b210ad010ac000003c46d3446d2c46d0446c00106210ad010ac000005a86d5286d4286d0286c4a84d0284c012ab,
  0x190d1810d0010c0000001d0d5810d5010d1810d0010c000001850d0190d0010c000000150d1010d0010c000000150d1010d00001000e6000c63a0ed320ed3a02d3202d0172a012ea012ca0016600126,
  0x2d46d0546c0150b001460000100166000e6000c6000a65810d3a0ed320ed2a0ed3a02d3202d2a02d0172a012ea012ca012aa0016600126000003c46d3446d2c46d0446c0150b001060010c000001850d,
  0x214ed120ed210ed010ec00045012ab010ab210ed010ec000130001300001000e6000c6000a63a0ed320ed2a0ed3a02d3202d2a02d012ea012ca012aa001260172b1810d0010c000001810d3d46d3546d,
  0x40214cd120cd210cd010cc00040214cd120cd210cd00045012ab010ab210cd010cc000003dc6d35c6d2dc6d05c6c0172b0170b00166010cc000003d46d3546d2d46d0546c0150b00146010cc00040,
  0x14ad100ad000ac018302108d0108c000003c46d3446d2c46d0446c001062108d0108c000005a86d5286d4286d0286c0284c010ab000a62108d0108c000201248d2108d0108c000000148d1008d0008c,
  0x16600126012ab0010c0189000045012ab0a0ed020ec0c07000000104cd010cd010cc088700152b0130b00126000ac00000014ad100ad000ac00000104ad010ad000ac00000104ad010ad000ac00000,
  0x1850d0190d1810d0010c0000001d0d5810d5010d1810d0010c000001850d0190d0010c000000150d1010d0010c000000150d1010d00001000e6000c63a0ed320ed3a02d3202d0172a012ea012ca,
  0x3d46d3546d2d46d0546c0150b001460000100166000e6000c6000a65810d3a0ed320ed2a0ed3a02d3202d2a02d0172a012ea012ca012aa0016600126000003c46d3446d2c46d0446c0150b001060010c,
  0x10cc00040214ed120ed210ed010ec00045012ab010ab210ed010ec000130001300001000e6000c6000a63a0ed320ed2a0ed3a02d3202d2a02d012ea012ca012aa001260172b1810d0010c000001810d,
  0x100ad000ac00040214cd120cd210cd010cc00040214cd120cd210cd00045012ab010ab210cd010cc000003dc6d35c6d2dc6d05c6c0172b0170b00166010cc000003d46d3546d2d46d0546c0150b00146,
  0x98cd188cd0130b00025010cb098cd188cd008cc000005a86d5286d4286d0286c0284c014ab010ab000a6008cc0002059ccd09ccd188cd008cc06050180ad000ac0000001cad180ad000ac00000014ad,
  0x18cc050500152b0130b00126180ad000ac000003c46d3446d2c46d0446c0150b00106000ac00045208cd00025208cd008cc000005a86d5286d4286d0286c0284c014ab010ab000a6208cd008cc00045,
  0x12ea012ca012aa0016600126208cd0000100166000e6000c6580ad3a02d3202d0172a012ea012ca0016600126012ab208cd008cc00000584cd504cd184cd018cd018cc00000584cd504cd184cd018cd,
  0x40000003dc6d35c6d2dc6d05c6c0170b00166180ad000ac0000100166000e6000c6000a6388cd308cd288cd580ad3a02d3202d2a02d0172a
]
private def s13 : State := State.mk 5 19347536635773090395082994 11157179743628816305608244253996989223644941 703000696030879475699 25821255692 606395245 49085340525 591448731863312498768 324597781820940991120749564527360 150994946 4064 [(0, 8, 4), (0, 9, 6)]
private def w13 : List Nat := [
  0xe6a00146000e6000660427004470120ad210ad010ac00020214ad120ad010ac00013000130001300013000000c070000001048d0108d0108c000001048d0108d0108c0487000012000180441004210,
  0x5202d0148b001461010d0010c00020048ec048cc001260010c000001050d0110d1010d0010c000001050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c08830012ab0146a0126a,
  0x50ec1508d5108d0144b001462110d0110c00045001062110d0110c0130b010ab00000038ec038cc0386c0384c012eb00eab000e62110d0110c000c02110d0110c000451010d0010c00025050ec510ad,
  0x1050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c018300146a00e6a00c6a0122b00146000e6000c600066000452110d0110c000010164a00e4a00c4a0e64800166000e600046,
  0x251010d0010c000c05d0ed450ed3d0ed350ed5a02d4202d3a02d3202d0172a0150b0130a012ea012ca0016600126012ab0128b00126050ec510ad5202d0148b001461010d0010c001200010c00000,
  0x10c02890012ab0126a00e6a00c6a000e6000c600066000250010c0000001d0d1810d0010c001200010c000450010c0000001d0d1810d0010c000000286c0284c000a60010c0000001d0d1810d0010c,
  0x451010d0010c000455080d0142b001461010d0010c00020048ec048cc001260010c00000030ec030cc0306c0304c012cb00cab000c61010d0010c000000286c0284c000a60010c000000150d1010d,
  0x455108d0144b001460990d0190c00020048ec048cc001260990d0190c00000030ec030cc0306c0304c012cb00cab000c60990d0190c000000286c0284c000a60990d0190c0002018d0d0990d0190c,
  0xec00000104ed010ed000ec08830012ab0146a0126a00e6a00146000e6000660001300013000e6000c6000660001300146000e6000c6000660001300146000e6000660000000013000450990d0190c,
  0xc8b00c4b000c60010c000002c8cd4a86d0286c0284c000a60010c0000001d0d1810d0010c09030048cc00126000ec00000104ed010ed100ed000ec00000104ed010ed100ed000ec00000104ed010ed,
  0x3c8cd4b8cd4b86d0386c0384c012eb00eab000e62110d0110c000c02110d0110c000c6000250010c0000001d0d1810d0010c000450130b0010c0000001d0d1810d0010c00000310ad0304c2302d012cb,
  0x461508d5108d0152b0144b001462110d0110c000005910d5110d3910d5908d2c46d0446c3444d2c44d0444c5880d0170a0150a010ea001660014600106448cd001062110d0110c0130b010ab00000,
  0x38cc0386c0384c012eb00eab000e6210ed010ec000c0210ed010ec00045100ed000ec00045510ad5202d0148b00146100ed000ec000252110d0110c000010164a00e4a00c4a0e64800166000e6,
  0x146a00e6a00c6a0122b00146000e6000c60006600045210ed010ec000250164a00e4a00c4a0e64800166000e6000c6000461508d5108d0144b00146210ed010ec0004500106210ed010ec0130b010ab,
  0xa6000ec0000001ced180ed000ec00025100ed000ec00025510ad5202d0148b00146100ed000ec00120000ec00000104ed010ed100ed000ec00000104ed010ed000ec00000104ed010ed000ec01830,
  0x13000e6000c6000660001300146000e6000c6000660001300146000e600066000000001300025000ec0000001ced180ed000ec00120000ec00045000ec0000001ced180ed000ec000000286c0284c,
  0x130b000ec00045012ab00e6a00c6a000e6000c600066180ed000ec0000001ced180ed000ec0903000126000cc00000104cd010cd100cd000cc00000104cd010cd000cc08830120ad210ad010ac00013,
  0x130b000004a86d0286c0284c012ab000a6210ed010ec00045000ec0002500166000e6000c6000a6580ed590ad390ad310ad290ad0174a014ea014ca014aa00166001465108d0152b00146000ec00045,
  0xc60006604270044700108c0001300045210cd010cc0004500106210cd010cc000000286c0284c000a6210cd010cc00045100cd000cc00020000cc0014600045210ed010ec0004500106210ed010ec,
  0x1010d0010c00045001060010c000001050d0110d1010d0010c000001050d0110d1010d0010c000001050d0110d0010c01830120ed210ed0130b0001300013000000c0700146a00e6a00c6a00146000e6,
  0x45001260010c00045001060010c0000001d0d1810d0010c00025290ed0286c2282d2a02d00a8b00a4b000a60010c0000001d0d1810d0010c000451010d0010c00025510ed050cc5202d0148b00146,
  0x12ab120ed210ed010ec0146a00e6a00c6a00146000e6000c6000660001300013000e6000c6000a6000660001300146000e6000c600066000000c0700108b00013000450010c0000001d0d1810d0010c,
  0x1050d0110d0010c08830120ed210ed0130b0001300013000000c07000e6a00c6a00a6a000e6000c6000a6000660001300045120ed210ed010ec00e6a00c6a00a6a000e6000c6000a60006600045,
  0x14ca010ca014aa010aa001660014600106510ed5202d0148b0144b001460012c00045001260012c0000001d2d1812d0012c0000001d2d1812d0012c09030001060010c000001050d0110d1010d0010c,
  0x10ea010ca010aa0016600146001065010d5108d0144b001462112d0112c00000028cc028ac4286d0286c0284c012ab010ab000a62112d0112c000450012c000a05812d5880d0174a0170a014ea010ea,
  0x110c000451010d0010c00001000e6000c6000a65810d0174a014ea014ca014aa0016600146510ed5202d0148b001461010d0010c000452112d0112c000a0590ed390ed310ed290ed5880d0174a0170a,
  0x13000e6000c6000a600066000130001300146000e6000c600066000000001300013000452110d0110c000455108d0144b001462110d0110c00000028cc028ac0286c0284c012ab010ab000a62110d,
  0x104ed010ed100ed000ec00000104ed010ed000ec01830120cd210cd0130b00020514cd394cd314cd214cd120cd010cc0001300013000000c0700146a00e6a00c6a00146000e6000c60006600013,
  0xec00000290cd0284c2282d2a02d00a8b00a4b000a6000ec0000001ced180ed000ec00045100ed000ec00045510cd5202d0148b00146100ed000ec0004500106000ec00000104ed010ed100ed000ec,
  0x120cd010cc0001300013000e6000c6000a6000660001300146000e6000c600066000000c0700108b0001300045000ec0000001ced180ed000ec0004500126000ec0004500106000ec0000001ced180ed,
  0x146000e6000c60006600000000130001300045120cd210cd010cc00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0146a00e6a00c6a00146000e6000c60006600020214cd,
  0xe6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c600066000000c0700148b0108c0001300013000e6000c6000a6000660001300013,
  0x130000000c700a06d2086d0086c00012000003a46d3246d2a46d0a46d2086d0086c00012000130001300013000130001300000000130001300045120ad210ad00045012ab120ad210ad010ac0126a,
  0x13000e6000c60006600013000e6000660001300000084700a0ad020ac00013000130001300013000130000004470000001048d0108d0108c000001048d0108d0108c0001300013000130001300013,
  0x1460152b014ab00146120cd010cc0126a00e6a00c6a000e6000c60006600025012cb120cd210cd010cc014ab0146a0126a00e6a000e60006600020214cd120cd010cc0001300013000e6000c600066,
  0x10cc0001300013000e6000c6000a60006600013000e6000c600066000130000008470001260a0ad020ac00013000c0590cd410cd390cd310cd5886d4086d3886d3086d0174a0150a014ea014ca00166,
  0x84700108c00013000130004500146120cd010cc0152b00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0152b0146a00e6a00c6a000e6000c60006600020214cd120cd,
  0x6600045120ad210ad0130b00045012ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c60006600013,
  0x6600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000084700108c00013000450152b00146120ad010ac00e6a00c6a00a6a000e6000c6000a6,
  0xc60004604250044500188c000001848d0188d0188c000001848d0188d0188c05050000120001804410000130001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c6,
  0x1260010c00045001060010c000000150d1010d0010c00025288ed0286c0a80d2880d00a6b00a2b000a60010c000000150d1010d0010c01890098ed188ed0130b060500144a00e4a00c4a00146000e6,
  0x25508ed050cc5080d0142b001461810d0010c00045001260010c000001850d0190d1810d0010c000001850d0190d1810d0010c000001850d0190d0010c000450010c000000150d1010d0010c00045,
  0x45098ed188ed008ec00e4a00c4a00a4a000e6000c6000a60004600045010ab098ed188ed008ec0144a00e4a00c4a00146000e6000c600046060500122b00013000130000000013000451810d0010c,
  0xa61810d0010c0000001d0d1810d0010c09030098ed188ed0130b0605000e4a00c4a00a4a000e6000c6000a6000460001300013000e6000c6000a6000460001300146000e6000c6000460000000013,
  0x1000e6000c6000a65812d0174a014ea014ca014aa0016600146508ed5080d0142b001461812d0012c000001852d0192d1812d0012c03090001260010c00000028cc028ac0286c0284c012ab010ab,
  0x1000e6000c6000a65992d3992d3192d2992d0174a00166001465010d5188d0146b001460992d0192c00000028cc4a8ad028ac4a86d0286c0284c012ab010ab000a60992d0192c000451812d0012c,
  0x2110d0110c00045001062110d0110c00000028cc028ac0286c0284c012ab010ab000a62110d0110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d0010c000450992d0192c,
  0x144a00e4a00c4a00146000e6000c6000460001300013000e6000c6000a600046000130001300146000e6000c600046000000001300013000130000000013000452110d0110c000455188d0146b00146,
  0x4500106000ec00000014ed100ed000ec00000288cd0284c0a80d2880d00a6b00a2b000a6000ec00000014ed100ed000ec01890098cd188cd0130b0002051ccd39ccd31ccd09ccd188cd008cc06050,
  0x508cd5080d0142b00146180ed000ec0004500126000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec00000184ed018ed000ec00045000ec00000014ed100ed000ec0004500126000ec,
  0xc4a00a4a000e6000c6000a60004600045010ab098cd188cd008cc0144a00e4a00c4a00146000e6000c6000460002009ccd188cd008cc060500122b0001300013000000001300045180ed000ec00045,
  0x1300013000e6000c6000a600046000130001300146000e6000c60004600000000130001300013000e6000c6000a6000460001300146000e6000c600046000000001300045098cd188cd008cc00e4a,
  0x3202d00c8b000c61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c09030010ab0144a0104a00e4a00146000e6000460425004450098ad188ad008ac0002009cad188ad008ac06050,
  0x284c000a62110d0110c000201250d2110d0110c000451810d0010c001401810d0010c00040040ec040cc001060010c00000038ec038cc0386c0384c010eb00eab000e61810d0010c000250306c2302d,
  0xe64800166000e600066050ec1d08d5188d0146b001462110d0110c00040040ec040cc001062110d0110c00000038ec038cc0386c0384c010eb00eab000e62110d0110c000c02110d0110c000000286c,
  0x1050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c000000150d1010d0010c018300108b0144a00e4a00c4a00146000e6000c600046000452110d0110c000010166a00e6a00c6a,
  0x30cc0306c0304c00cab000c61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c000250010c000000150d1010d0010c00045012ab001260010c000454202d001060010c000000150d,
  0xc61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c09030010ab0104a00e4a00c4a000e6000c600046000251810d0010c001401810d0010c000454202d001060010c00000030ec,
  0x110c000000286c0284c000a62110d0110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d0010c00040040ec040cc001060010c00000030ec030cc0306c0304c010cb00cab,
  0xc6000460001300146000e6000460000000013000452110d0110c000455188d0146b001462110d0110c00040040ec040cc001062110d0110c00000030ec030cc0306c0304c010cb00cab000c62110d,
  0x104ed010ed000ec00000104ed010ed000ec00000104ed010ed000ec00000014ed100ed000ec08830010ab0144a0104a00e4a00146000e6000460001300013000e6000c6000460001300146000e6,
  0x2302d012cb00c8b000c61810d0010c000004a86d0286c4a84d0284c000a60010c0000001d0d1810d0010c090300130b012ab00126000ec00000014ed100ed000ec00000014ed104ed010ed100ed000ec,
  0x110c000201250d2110d0110c000251810d0010c001401810d0010c000454c0cd040cc001060010c000004b8cd038cc4b86d0386c4b84d0384c012eb010eb00eab000e61810d0010c000004b04d0304c,
  0x1462110d0110c000454c0cd040cc001062110d0110c000004b8cd038cc4b86d0386c4b84d0384c012eb010eb00eab000e62110d0110c000c02110d0110c000004a86d0286c4a84d0284c000a62110d,
  0x210ed010ec00045000ec00000014ed100ed000ec000252110d0110c000e0000c6580ed44ccd5a02d3202d0172a012ea012ca0166a00e6a00c6a0e6480016600126000e6000c6000661d08d0152b0146b,
  0x661d08d5188d0146b00146210ed010ec00045040cc00106210ed010ec00000038cc0386c0384c010eb00eab000e6210ed010ec000c0210ed010ec000000286c0284c000a6210ed010ec00020124ed,
  0x104ed010ed000ec00000104ed010ed000ec00000014ed100ed000ec018300108b0144a00e4a00c4a00146000e6000c60004600045210ed010ec000250166a00e6a00c6a0e64800166000e6000c6,
  0xc6180ed000ec000000286c0284c000a6000ec0000001ced180ed000ec00025000ec00000014ed100ed000ec00045012ab00126000ec000454202d00106000ec00000014ed104ed010ed100ed000ec,
  0x8ac0001300013000e6000c6000460001300146000e6000c6000460001300146000e600046000000001300025180ed000ec00140180ed000ec000454202d00106000ec00000030cc0306c0304c00cab,
  0x10ec00020124ed210ed010ec00045180ed000ec00020000ec0150b0148b0014600045010ab180ed000ec0903000106000cc00000184cd018cd180cd000cc00000184cd018cd000cc03090098ad188ad,
  0x100166000e6000c6000a6590ed390ed310ed290ed588ad388ad308ad288ad0174a014ea014ca014aa00166001465188d0150b00146210ed010ec00045000004286d0286c0284c010ab000a6210ed,
  0x8ac060500142b0188c00013000130001300013000000001300045098cd018cc0004500126098cd018cc000000286c0284c000a6098cd018cc00045180cd000cc00080000cc0014600045210ed010ec,
  0x13000130001300013000e6000c6000a60004600013000e6000c600046000000001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad,
  0x1848d0188d0188c000001848d0188d0188c00013000130001300013000130001300000014500a06d2086d0086c000120000038c6d30c6d28c6d20c6d0a06d0086c000120001300013000130001300013,
  0x130b00045010ab098ad188ad008ac0144a00e4a00c4a000e6000c6000460002009cad188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000024500188c00000,
  0x4450098ad188ad008ac0002009cad188ad008ac0001300013000130001300013000000245000013000450150b00146188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045098ad188ad,
  0x106208cd008cc0144a00e4a00c4a000e6000c60004600025014cb208cd008cc010ab0144a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e60004600013,
  0x16600146014ab208cd008cc0150b0104a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000146188ad008ac00013000450150b010ab,
  0x460001300000024500188c00013000130004500106208cd008cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad388ad308ad5886d4886d3886d3086d0174a0152a014ea014ca,
  0x1204410000130001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6,
  0x8830012ab0146a0126a00e6a00146000e6000660447004270120ad210ad010ac00020214ad120ad010ac00013000130001300013000000c070000001048d0108d0108c000001048d0108d0108c04870,
  0x10c00025050ec510ad5202d0148b001461010d0010c00020048ec048cc001260010c000001050d0110d1010d0010c000001050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c,
  0xe64800166000e600046050ec1508d5108d0144b001462110d0110c00045001062110d0110c0130b010ab00000038ec038cc0386c0384c012eb00eab000e62110d0110c000c02110d0110c000451010d,
  0x10c001200010c000001050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c018300146a00e6a00c6a0122b00146000e6000c600066000452110d0110c000010164a00e4a00c4a,
  0x1d0d1810d0010c000251010d0010c000c05d0ed450ed3d0ed350ed5a02d4202d3a02d3202d0172a0150b0130a012ea012ca0016600126012ab0128b00126050ec510ad5202d0148b001461010d,
  0x10c000000150d1010d0010c02890012ab0126a00e6a00c6a000e6000c600066000250010c0000001d0d1810d0010c001200010c000450010c0000001d0d1810d0010c000000286c0284c000a60010c,
  0x2018d0d0990d0190c000451010d0010c000455080d0142b001461010d0010c00020048ec048cc001260010c00000030ec030cc0306c0304c012cb00cab000c61010d0010c000000286c0284c000a6,
  0x13000450990d0190c000455108d0144b001460990d0190c00020048ec048cc001260990d0190c00000030ec030cc0306c0304c012cb00cab000c60990d0190c000000286c0284c000a60990d0190c,
  0xec00000104ed010ed000ec00000104ed010ed000ec08830012ab0146a0126a00e6a00146000e6000660001300013000e6000c6000660001300146000e6000c6000660001300146000e60006600000,
  0x310ad0306c2302d012cb00c8b00c4b000c60010c000002c8cd0286c4a84d0284c000a60010c0000001d0d1810d0010c09030048cc00126000ec00000104ed010ed100ed000ec00000104ed010ed100ed,
  0x110c0130b010ab000003c8cd4b8cd0386c4b84d0384c012eb00eab000e62110d0110c000c02110d0110c000c6000250010c0000001d0d1810d0010c000450130b0010c0000001d0d1810d0010c00000,
  0xc4a0e64800166000e6000461508d5108d0152b0144b001462110d0110c000005910d5110d3910d5908d3446d2c46d0446c2c44d0444c5880d0170a0150a010ea001660014600106448cd001062110d,
  0x210ed010ec0130b010ab00000038cc0386c0384c012eb00eab000e6210ed010ec000c0210ed010ec00045100ed000ec00045510ad5202d0148b00146100ed000ec000252110d0110c000010164a00e4a,
  0x104ed010ed000ec018300146a00e6a00c6a0122b00146000e6000c60006600045210ed010ec000250164a00e4a00c4a0e64800166000e6000c6000461508d5108d0144b00146210ed010ec0004500106,
  0xec000000286c0284c000a6000ec0000001ced180ed000ec00025100ed000ec00025510ad5202d0148b00146100ed000ec00120000ec00000104ed010ed100ed000ec00000104ed010ed000ec00000,
  0x120ad210ad010ac0001300013000e6000c6000660001300146000e6000c6000660001300146000e600066000000001300025000ec0000001ced180ed000ec00120000ec00045000ec0000001ced180ed,
  0x152b00146000ec000450130b000ec00045012ab00e6a00c6a000e6000c600066180ed000ec0000001ced180ed000ec0903000126000cc00000104cd010cd100cd000cc00000104cd010cd000cc08830,
  0x4500106210ed010ec0130b000000286c4a84d0284c012ab000a6210ed010ec00045000ec0002500166000e6000c6000a6580ed590ad390ad310ad290ad0174a014ea014ca014aa00166001465108d,
  0xe6a00c6a00146000e6000c60006604470042700108c0001300045210cd010cc0004500106210cd010cc000000286c0284c000a6210cd010cc00045100cd000cc00020000cc0014600045210ed010ec,
  0x50cc5202d0148b001461010d0010c00045001060010c000001050d0110d1010d0010c000001050d0110d1010d0010c000001050d0110d0010c01830120ed210ed0130b0001300013000000c0700146a,
  0x1d0d1810d0010c00045001260010c00045001060010c0000001d0d1810d0010c00025290ed0284c2282d2a02d00a8b00a4b000a60010c0000001d0d1810d0010c000451010d0010c00025510ed,
  0xc6000a60006600045012ab120ed210ed010ec0146a00e6a00c6a00146000e6000c6000660001300013000e6000c6000a6000660001300146000e6000c600066000000c0700108b00013000450010c,
  0x1050d0110d1010d0010c000001050d0110d0010c08830120ed210ed0130b0001300013000000c07000e6a00c6a00a6a000e6000c6000a6000660001300045120ed210ed010ec00e6a00c6a00a6a000e6,
  0x174a0170a014ea010ea014ca010ca014aa010aa001660014600106510ed5202d0148b0144b001460012c00045001260012c0000001d2d1812d0012c0000001d2d1812d0012c09030001060010c00000,
  0x290ed5880d0174a0170a010ea010ca010aa0016600146001065010d5108d0144b001462112d0112c00000028cc028ac0286c4284d0284c012ab010ab000a62112d0112c000450012c000a05812d5880d,
  0x12ab010ab000a62110d0110c000451010d0010c00001000e6000c6000a65810d0174a014ea014ca014aa0016600146510ed5202d0148b001461010d0010c000452112d0112c000a0590ed390ed310ed,
  0xe6000c6000660001300013000e6000c6000a600066000130001300146000e6000c600066000000001300013000452110d0110c000455108d0144b001462110d0110c00000028cc028ac0286c0284c,
  0x104ed010ed100ed000ec00000104ed010ed100ed000ec00000104ed010ed000ec01830120cd210cd0130b00020514cd394cd314cd214cd120cd010cc0001300013000000c0700146a00e6a00c6a00146,
  0xec0000001ced180ed000ec00000290cd0286c2282d2a02d00a8b00a4b000a6000ec0000001ced180ed000ec00045100ed000ec00045510cd5202d0148b00146100ed000ec0004500106000ec00000,
  0xc60006600020214cd120cd010cc0001300013000e6000c6000a6000660001300146000e6000c600066000000c0700108b0001300045000ec0000001ced180ed000ec0004500126000ec0004500106,
  0xa600066000130001300146000e6000c60006600000000130001300045120cd210cd010cc00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0146a00e6a00c6a00146000e6,
  0x120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c600066000000c0700148b0108c0001300013000e6000c6,
  0xe4a00c4a00146000e6000c60004604450042500188c000001848d0188d0188c000001848d0188d0188c0505000012000130001300013000130001300000000130001300045120ad210ad00045012ab,
  0x150d1010d0010c00045001260010c00045001060010c000000150d1010d0010c00025288ed0284c0a80d2880d00a6b00a2b000a60010c000000150d1010d0010c01890098ed188ed0130b060500144a,
  0x13000451810d0010c00025508ed050cc5080d0142b001461810d0010c00045001260010c000001850d0190d1810d0010c000001850d0190d1810d0010c000001850d0190d0010c000450010c00000,
  0xc600046000000001300045098ed188ed008ec00e4a00c4a00a4a000e6000c6000a60004600045010ab098ed188ed008ec0144a00e4a00c4a00146000e6000c600046060500122b000130001300000,
  0x286c0284c012ab010ab000a61810d0010c0000001d0d1810d0010c09030098ed188ed0130b0605000e4a00c4a00a4a000e6000c6000a6000460001300013000e6000c6000a6000460001300146000e6,
  0x192c000451812d0012c00001000e6000c6000a65812d0174a014ea014ca014aa0016600146508ed5080d0142b001461812d0012c000001852d0192d1812d0012c03090001260010c00000028cc028ac,
  0x10c000450992d0192c00001000e6000c6000a65992d3992d3192d2992d0174a00166001465010d5188d0146b001460992d0192c00000028cc4a8ad028ac0286c4a84d0284c012ab010ab000a60992d,
  0x455188d0146b001462110d0110c00045001062110d0110c00000028cc028ac0286c0284c012ab010ab000a62110d0110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d,
  0x9ccd188cd008cc060500144a00e4a00c4a00146000e6000c6000460001300013000e6000c6000a600046000130001300146000e6000c600046000000001300013000130000000013000452110d0110c,
  0xec0004500126000ec0004500106000ec00000014ed100ed000ec00000288cd0286c0a80d2880d00a6b00a2b000a6000ec00000014ed100ed000ec01890098cd188cd0130b0002051ccd39ccd31ccd,
  0x45180ed000ec00045508cd5080d0142b00146180ed000ec0004500126000ec00000184ed018ed180ed000ec00000184ed018ed180ed000ec00000184ed018ed000ec00045000ec00000014ed100ed,
  0x98cd188cd008cc00e4a00c4a00a4a000e6000c6000a60004600045010ab098cd188cd008cc0144a00e4a00c4a00146000e6000c6000460002009ccd188cd008cc060500122b00013000130000000013,
  0x9cad188ad008ac060500001300013000e6000c6000a600046000130001300146000e6000c60004600000000130001300013000e6000c6000a6000460001300146000e6000c600046000000001300045,
  0x10c000250304c2302d3202d00c8b000c61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c09030010ab0144a0104a00e4a00146000e6000460445004250098ad188ad008ac00020,
  0x2110d0110c000000286c0284c000a62110d0110c000201250d2110d0110c000451810d0010c001401810d0010c00040040ec040cc001060010c00000038ec038cc0386c0384c010eb00eab000e61810d,
  0x10166a00e6a00c6a0e64800166000e600066050ec1d08d5188d0146b001462110d0110c00040040ec040cc001062110d0110c00000038ec038cc0386c0384c010eb00eab000e62110d0110c000c0,
  0x1060010c000000150d1050d0110d1010d0010c000001050d0110d0010c000001050d0110d0010c000000150d1010d0010c018300108b0144a00e4a00c4a00146000e6000c600046000452110d0110c,
  0x1060010c00000030ec030cc0306c0304c00cab000c61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c000250010c000000150d1010d0010c00045012ab001260010c000454202d,
  0x306c0304c010cb00cab000c61810d0010c000000286c0284c000a60010c0000001d0d1810d0010c09030010ab0104a00e4a00c4a000e6000c600046000251810d0010c001401810d0010c000454202d,
  0x10cb00cab000c62110d0110c000000286c0284c000a62110d0110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d0010c00040040ec040cc001060010c00000030ec030cc,
  0x460001300146000e6000c6000460001300146000e6000460000000013000452110d0110c000455188d0146b001462110d0110c00040040ec040cc001062110d0110c00000030ec030cc0306c0304c,
  0x104ed010ed100ed000ec00000104ed010ed000ec00000104ed010ed000ec00000104ed010ed000ec00000014ed100ed000ec08830010ab0144a0104a00e4a00146000e6000460001300013000e6000c6,
  0x10c000004b06d0306c2302d012cb00c8b000c61810d0010c000004a86d0286c4a84d0284c000a60010c0000001d0d1810d0010c090300130b012ab00126000ec00000014ed100ed000ec00000014ed,
  0x4a84d0284c000a62110d0110c000201250d2110d0110c000251810d0010c001401810d0010c000454c0cd040cc001060010c000004b8cd038cc4b86d0386c4b84d0384c012eb010eb00eab000e61810d,
  0x661d08d0152b0146b001462110d0110c000454c0cd040cc001062110d0110c000004b8cd038cc4b86d0386c4b84d0384c012eb010eb00eab000e62110d0110c000c02110d0110c000004a86d0286c,
  0x210ed010ec00020124ed210ed010ec00045000ec00000014ed100ed000ec000252110d0110c000e0000c6580ed44ccd5a02d3202d0172a012ea012ca0166a00e6a00c6a0e6480016600126000e6000c6,
  0xe64800166000e6000c6000661d08d5188d0146b00146210ed010ec00045040cc00106210ed010ec00000038cc0386c0384c010eb00eab000e6210ed010ec000c0210ed010ec000000286c0284c000a6,
  0x104ed010ed100ed000ec00000104ed010ed000ec00000104ed010ed000ec00000014ed100ed000ec018300108b0144a00e4a00c4a00146000e6000c60004600045210ed010ec000250166a00e6a00c6a,
  0x30cc0306c0304c00cab000c6180ed000ec000000286c0284c000a6000ec0000001ced180ed000ec00025000ec00000014ed100ed000ec00045012ab00126000ec000454202d00106000ec00000014ed,
  0xcc03090098ad188ad008ac0001300013000e6000c6000460001300146000e6000c6000460001300146000e600046000000001300025180ed000ec00140180ed000ec000454202d00106000ec00000,
  0x284c010ab000a6210ed010ec00020124ed210ed010ec00045180ed000ec00020000ec0150b0148b0014600045010ab180ed000ec0903000106000cc00000184cd018cd180cd000cc00000184cd018cd,
  0x14600045210ed010ec0000100166000e6000c6000a6590ed390ed310ed290ed588ad388ad308ad288ad0174a014ea014ca014aa00166001465188d0150b00146210ed010ec00045000000286c4284d,
  0x460002009cad188ad008ac060500142b0188c00013000130001300013000000001300045098cd018cc0004500126098cd018cc000000286c0284c000a6098cd018cc00045180cd000cc00080000cc,
  0x130001300013000130000000013000130001300013000e6000c6000a60004600013000e6000c600046000000001300045098ad188ad00045010ab098ad188ad008ac0104a00e4a00c4a000e6000c6,
  0x3a44d3244d2a44d0a44d2084d0084c0000038c4d30c4d28c4d20c4d0a04d0084c00013000003a46d3246d2a46d0a46d2086d0086c000120000038c6d30c6d28c6d20c6d0a06d0086c000120001300013,
  0x84700a0ad020ac00013000130001300013000130000004470000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000c7000012006100a04d2084d0084c00000,
  0xe6000c60006600025012cb120cd210cd010cc014ab0146a0126a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c60006600013000e6000660001300000,
  0xc600066000130000008470001260a0ad020ac00013000c0590cd410cd390cd310cd5884d4084d3884d3084d0174a0150a014ea014ca00166001460152b014ab00146120cd010cc0126a00e6a00c6a,
  0x152b00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0152b0146a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013000e6000c6000a60006600013000e6,
  0x10ac0146a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000084700108c00013000130004500146120cd010cc,
  0xa6000660001300013000e6000c6000660001300000084700108c00013000450152b00146120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045120ad210ad0130b00045012ab120ad210ad,
  0x1300013000130001300013000000145000012000130001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6,
  0xc4a000e6000c6000460002009cad188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000024500188c000001848d0188d0188c000001848d0188d0188c00013,
  0x8ac0001300013000130001300013000000245000013000450150b00146188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045098ad188ad0130b00045010ab098ad188ad008ac0144a00e4a,
  0x4600025014cb208cd008cc010ab0144a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004450098ad188ad008ac0002009cad188ad,
  0xc4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000146188ad008ac00013000450150b010ab00106208cd008cc0144a00e4a00c4a000e6000c6,
  0x106208cd008cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad388ad308ad5884d4884d3884d3084d0174a0152a014ea014ca0016600146014ab208cd008cc0150b0104a00e4a,
  0x10ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c000130001300045,
  0x20ac00013000130001300013000130000004270000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000a700001200013000130001300045098ad188ad00045,
  0x6600025012cb120cd210cd010cc014ab0146a0126a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c60006600013000e6000660001300000082700a0ad,
  0x130000008270001260a0ad020ac00013000c0590cd410cd390cd310cd5884d4084d3884d3084d0174a0150a014ea014ca00166001460152b014ab00146120cd010cc0126a00e6a00c6a000e6000c6,
  0xc6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0152b0146a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013000e6000c6000a60006600013000e6000c600066,
  0xe6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000082700108c00013000130004500146120cd010cc0152b00e6a,
  0x1300013000e6000c6000660001300000082700108c00013000450152b00146120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045120ad210ad0130b00045012ab120ad210ad010ac0146a,
  0x130001300013000000125000012000130001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a600066,
  0xc6000460002009cad188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000022500188c000001848d0188d0188c000001848d0188d0188c000130001300013,
  0x13000130001300013000000225000013000450150b00146188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045098ad188ad0130b00045010ab098ad188ad008ac0144a00e4a00c4a000e6,
  0x14cb208cd008cc010ab0144a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004250098ad188ad008ac0002009cad188ad008ac00013,
  0xc6000460001300013000e6000c6000a60004600013000e6000c60004600013000000425000146188ad008ac00013000450150b010ab00106208cd008cc0144a00e4a00c4a000e6000c60004600025,
  0x8cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad388ad308ad5884d4884d3884d3084d0174a0152a014ea014ca0016600146014ab208cd008cc0150b0104a00e4a00c4a000e6,
  0x188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000022500188c00013000130004500106208cd,
  0x13000130001300045098ad188ad00045010ab098ad
]
private def s14 : State := State.mk 5 19356983674581838899597554 16735088303495706094958730441602270902726413 9747225852404363445594099 25821255692 606428013 49085307757 149879795598894317619 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 4), (0, 2, 0), (0, 3, 1)]
private def w14 : List Nat := [
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x18ac00045018ac00000184ad018ad018ac00000184ad018ad018ac050501888d0088c00025208ad008ac0004500126208ad008ac0130b000000286c0284c010ab000a6208ad008ac00025018ac00045,
  0x18ad018ac00000184ad018ad018ac03050001262088d0088c000000286c0284c000a62088d0088c00025208ad008ac0002500126208ad008ac000000286c0284c000a6208ad008ac00025018ac00045,
  0x8c0883038c2d0122a00026000452088d0088c00025188ad008ac0004500106188ad008ac0130b0002018cad098ad188ad008ac0002009cad188ad008ac00025018ac000450130b018ac00000184ad,
  0x98cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d,
  0x208cd008cc00045188cd008cc000010016600146000c6000a6588cd508cd5808d5008d5880d5080d0170a0150a010ca010aa001660014600106188cd008cc000000386c0384c000e6008cc0002018ccd,
  0x180ad000ac00045208cd008cc00025048ec00020048ec00025048ec00020048ec00020048ec0063000126208cd008cc000000386c0384c000e6208cd008cc000000286c0284c012ab010ab00eab000a6,
  0x16600146000e6000c6000a6588cd5808d5880d3880d0170a010ea010ca010aa00166001060150b00106188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x384c014eb012eb010eb000e6208cd008cc000000286c0284c014ab012ab010ab000a6208cd008cc00025188cd008cc00100000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc00001,
  0x13000000386c0384c012eb010eb000e6210ad010ac00020124ad494ad314ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450152b00126208cd008cc000000386c,
  0xe6000c6000a6588ad5880d3880d0170a010ea010ca010aa00166001060150b00106188ad008ac0130b00025188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c,
  0x150b00146020ec0002020ced0a0ed00025012eb020ec0002020ced0a0ed020ec0c070018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050188ad000010016600146,
  0x10ec000000286c0284c014ab012ab010ab000a6120ed210ed010ec00020214ed120ed490ed310ed290ed010ec00025020ec000010016600106000e6000c6000a63a0ed014ea014ca014aa001460152b,
  0x6300152b00126018cc000130001300045120ed210ed0152b0130b00126000a0390ed310ed290ed598cd5880d3880d0170a010ea010ca010aa00166001060150b0130b00106010ec00025120ed210ed,
  0x12ab000a6208cd008cc00025018cc00025048ec000450130b0104b00106048ec00025000e6048ec00020048ec00025048ec000450130b0104b00106048ec00025000e6048ec00020048ec00020048ec,
  0x8ac000000286c0284c014ab012ab000a6208ad008ac00025188ad008ac00025208cd008cc000450152b00126208cd008cc000000386c0384c014eb012eb000e6208cd008cc000000286c0284c014ab,
  0x450152b00126018cc00045018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc03050208ad000450152b00126208ad008ac000000386c0384c014eb012eb000e6208ad,
  0x140000e6000c6000a6588cd5880d3880d0170a010ea010ca010aa00166001060150b00106188cd008cc0130b00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc00025018cc,
  0x104ad010ad000ac00000014ad100ad000ac018300130b001060108c000000386c0384c012eb000e62108d0108c000201248d4948d3148d2948d2108d0108c00025208ad008ac00025188cd008cc,
  0x10aa001660010600000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050012eb010eb020cc0002020ccd0a0cd020cc0c0700150b100ad000ac00000104ad010ad100ad000ac,
  0x284c014ab012ab010ab00eab000a6208ed008ec00001018ec000003d46d0546c014ca014aa001460152b014eb00146000250152b00126018ec00000598ed3108d2908d3c46d0446c5880d0170a010ca,
  0x14ca014aa001460152b00146020cc0002020ccd0a0cd00001208ed008ec00025208ed00100000c6000a6588ed5882d0172a012ca012aa00166001260152b00126208ed008ec000004286d0286c4284d,
  0x120cd210cd0152b0012600025010eb120cd210cd010cc000004286d0286c4284d0284c014ab012ab010ab000a6120cd210cd010cc000250170b020cc000010016600106000e6000c6000a63a0cd014ea,
  0x1660014600106188cd000004386d0386c4384d0384c000e6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac000130001300045,
  0xeab000a6208ed008ec00001018ec0002500126018ec0002500000184ed018ed018ec00000184ed018ed018ec05050188cd008cc000a0588cd508cd3108d2908d5880d5080d0170a0150a010ca010aa,
  0x4286d0286c4284d0284c012ab010ab00eab000a6208cd008cc00001208ed008ec0002500126208ed008ec000004386d0386c4384d0384c000e6208ed008ec000004286d0286c4284d0284c012ab010ab,
  0x150b180ad000ac00045208cd008cc00025448ed048ec00020048ec00025448ed048ec00020048ec00020448ed048ec0063000126208cd008cc000004386d0386c4384d0384c000e6208cd008cc00000,
  0x1460152b00146008cc000a0588cd3908d3108d2908d5880d3880d0170a010ea010ca010aa0016600106188cd00025010eb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x386c4384d0384c014eb012eb010eb000e6208cd008cc000004286d0286c4284d0284c014ab012ab010ab000a6208cd008cc00025188cd008cc000010016600106000e6000c6000a6014ea014ca014aa,
  0x3ac6d32c6d0286c0284c000a600a8a000a600091000a6000710142a00146000260001300025208cd008cc01524014ea014ca014aa00146208cd008cc000450152b00126208cd008cc000004386d,
  0x18c8d0988d1888d0088c0002039c8d09c8d1888d0088c0605000e4a000e6000002b06d0306c3b44d2b44d0304c000c6000003ac6d32c6d0286c3ac4d32c4d0284c000a600a4a000a60005100c8a000c6,
  0x164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050010cb001061888d0088c0002038c8d18c8d0988d1888d0088c0002009c8d38c8d,
  0x144a0124a14428001460004601504010ea014cb010aa001660014600106018ac0130b0164a0124a0016600046000a05888d3888d5880d3880d0170a0150a010ea010aa0016600146001060130b018ac,
  0x12600106208ad008ac0130b0164a0144a14428001660014600046000200a4ad38cad208ad008ac000003ac6d32c6d0286c3a84d0284c010ab00cab000a638cad008ac000010014600106018ac0130b,
  0x130b0144a0124a1442800146000460000100166001260010658cad48cad38cad208ad008ac0130b0164a0124a0016600046000a05888d3888d5880d3880d0170a0150a010ea012cb010aa0016600146,
  0x1262088d0088c000200a48d38c8d2088d0088c000003ac6d32c6d0286c3a84d0284c00cab000a638c8d0088c000251888d0088c0002038c8d18c8d0988d1888d0088c000010014600106208ad008ac,
  0x3888d5882d3882d0172a0152a012ea012aa0016600146001260130b018ac0164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050012cb,
  0x8ac0002039cad09cad188ad008ac000010014600126018ac0130b0144a0104a144280014600046015240150b012ea014cb012aa001660014600126018ac0130b0164a0104a0016600046000a05888d,
  0x5882d3882d0172a0152a012ea010cb012aa00166001460012600106188ad008ac0130b0164a0144a144280016600146000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad,
  0x18ac0305038c8d2088d0088c000010014600126188ad008ac0130b0144a0104a1442800146000460002058cad40cad38cad18cad098ad188ad008ac0130b0164a0104a0016600046000a05888d3888d,
  0x58c8d0164a0104a0016600046000003cc4d34c4d2cc4d04c4c0152b0130b012cb00126018ac58c8d48c8d0164a0124a001660004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad,
  0x48c8d0164a0124a00166000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad008ac0002039cad09cad188ad008ac0000100126018ac48c8d0124a0104a0004600025018ac,
  0x1048d0108d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a000252088d0088c0000100126188ad008ac48c8d0124a0104a00046000010012600106188ad008ac58c8d,
  0x444c0130b010cb00106180ad000ac00025012eb504ad180ad000ac0000001cad504ad180ad000ac090300164a0144a144280016600146000461008d0008c000005148d0148d1008d0008c000005048d,
  0x2b86d0386c5b84d5384d4384d0384c012eb010eb00ecb000e6210ad010ac00020124ad290ad210ad010ac000003dc4d35c4d2dc4d05c4c0172b0170b016cb00166180ad000ac000003c44d3444d2c44d,
  0x384c010eb00ecb000e62108d0108c000201248d2908d2108d0108c000250144a0124a1442800146000461008d0008c00013000003c44d3444d2c44d0444c0130b010cb010ab00106294ad010ac00000,
  0x10ad000ac00000504ad104ad010ad000ac00000514ad014ad100ad000ac018300130b012cb001262108d0108c000003c44d3444d2c44d0444c010cb010ab001062948d0108c000002b86d0386c4384d,
  0x14600126012eb504ad180ad000ac0000001cad504ad180ad000ac000002948d3cc4d34c4d2cc4d04c4c0172b0144a144280014600046100ad000ac00000514ad014ad100ad000ac00000504ad104ad,
  0x3908d2908d34c4d04c4c3882d0152a012ea012aa00146001260172b180ad000ac000003c44d3444d2c44d0444c010cb00106180ad000ac000002908d3cc4d34c4d04c4c5882d0172a0152a012aa00166,
  0x25012eb1888d0088c0002058c8d18c8d0988d1888d0088c0002009c8d58c8d18c8d0988d1888d0088c0002059c8d09c8d1888d0088c060500164a0144a0124a144280016600146000460001300000,
  0x3cc4d34c4d2cc4d5a84d5284d4a84d0284c012cb012ab00cab00126000a658c8d48c8d0088c000a05888d3888d5880d3880d0170a0150a010ea010aa0016600146001060130b010cb001061888d0088c,
  0x1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d3888d1888d0088c0605000e8a0e808000e60004000040000252088d0088c000200a48d58c8d48c8d2088d0088c000003ac6d32c6d0286c,
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c000002b86d0386c0384c000e61888d0088c0002018c8d0988d,
  0x1460012600086208ad008ac0130b000200a4ad208ad008ac000002b06d0306c0304c010cb000c6008ac000003ac6d32c6d0286c0284c010ab000a6008ac00025018ac000450150b00146018ac00045,
  0x1888d0088c00025001260130b0128a0014600086208ad008ac000a05888d3888d0170a010ea010ca010aa0016600126001060152b0150b0130b0168a0128a0016600086208ad008ac000450168a00166,
  0x18ac030500168a001660014600126000862088d0088c000200a48d2088d0088c000002b06d0306c0304c000c60088c000003ac6d32c6d0286c0284c000a60088c000251888d0088c0002018c8d0988d,
  0x9cad588ad388ad188ad008ac000250172b018ac000250152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad518ad018ad,
  0x188ad008ac0002018cad098ad188ad008ac0004500106188ad008ac0130b000002b86d0386c0384c012eb000e6188ad008ac0002018cad098ad188ad008ac0002009cad18cad098ad188ad008ac00020,
  0x18ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad018ad018ac00025000250002500025000250004004cac01450001260152b0168a0128a00166000862088d0088c000250172b,
  0x5048d1008d0008c000000148d5848d5008d1008d0008c01890001260168a0128a00166001460008600025001260128a00146000862088d0088c00001018ac00025000250130b018ac00000184ad018ad,
  0x500ad000ac030900130b1008d0008c00025012eb5848d5048d1008d0008c000002b06d0306c4b04d0304c012cb000c65848d5048d1008d0008c000003ac6d32c6d0286c4a84d0284c012ab000a65848d,
  0x584ad504ad184ad018ad180ad000ac00000584ad504ad184ad018ad180ad000ac0000001cad584ad504ad184ad018ad180ad000ac0000059cad51cad01cad180ad000ac00000584ad184ad018ad,
  0x1808d0008c000005848d1848d0188d5008d0008c000002b86d0386c4b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac,
  0x100ad000ac028900130b1808d0008c000005848d5048d1848d0188d1808d0008c000005848d5048d1848d0188d1808d0008c0000001c8d5848d5048d1848d0188d1808d0008c0000059c8d51c8d01c8d,
  0x504ad100ad000ac000002b06d0306c4b04d0304c012cb010cb000c6584ad504ad100ad000ac000003ac6d32c6d0286c4a84d0284c012ab010ab000a6584ad504ad100ad000ac00000014ad584ad500ad,
  0xe6a000e60008000080000002b86d0386c4b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac00025012eb010eb584ad,
  0x18ad018ac00000184ad018ad018ac00000184ad018ad018ac050500166a0146a001660014600106000661888d0088c0002009c8d1888d0088c0002018c8d0988d0088c0002009c8d1888d0088c06050,
  0x386c0384c010eb000e6208ad008ac000005a86d5286d3a86d0286c0284c010ab000a6208ad008ac000250170b018ac000003d46d3546d2d46d0546c0150b00146018ac000450130b018ac00000184ad,
  0x18c8d0988d1888d0088c000003dc6d35c6d2dc6d05c6c0170b00166208ad008ac000003d46d3546d2d46d0546c0150b00146208ad008ac0002500126208ad008ac0130b0000033c6d2bc6d5b86d5386d,
  0x18ac00000184ad018ad018ac03050001262088d0088c0000033c6d2bc6d0386c0384c000e62088d0088c000003a86d0286c0284c000a62088d0088c000250146a0106a00146000661888d0088c00020,
  0x66188ad008ac0130b0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac000450152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad,
  0x18ad018ac00000184ad018ad018ac00000184ad018ad018ac030502088d0088c000250130b0146a0106a0014600066188ad008ac0002018cad098ad188ad008ac000250166a0146a001660014600106,
  0x3546d2d46d0546c001460150b0166a0146a001660010600066188ad008ac0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac00045018ac00045018ac00000184ad,
  0x2018c8d0988d0088c0002009c8d1888d0088c060500166a0146a0106a001660014600066000452088d0088c000003d46d3546d2d46d0546c001460150b0146a0106a00066188ad008ac000003d46d,
  0x2088d0088c0130b000252088d0088c000005a86d5286d4286d0286c0284c010ab000a62088d0088c0002009c8d1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d1888d0088c000250088c,
  0x172b018ac000003d46d3546d2d46d0546c0152b0150b00146018ac000003c46d3446d2c46d0446c00106018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac0305000126,
  0x5888d0172a0152a012ca012aa001660014600126012eb008ac0002018cad098ad008ac0002009cad188ad008ac000010016600146000e6000c6000a63888d3882d0152a012ea012ca012aa0014600126,
  0x170b001662088d0088c000003d46d3546d2d46d0546c0150b001462088d0088c0002009cad188ad008ac0002009cad18cad098ad188ad008ac0002009cad188ad008ac000010016600146000c6000a6,
  0x6000060000003dc6d35c6d2dc6d05c6c
]
private def s15 : State := State.mk 5 19347538941616099608908018 16735088303495706094958730441602270902726413 9747225852404363445594099 25821255692 606428013 49085307757 149879795598894317619 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 4), (0, 2, 0), (0, 3, 1)]
private def w15 : List Nat := [
  0xc070012cb010cb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c0883038c2d30c2d0122a0001800031,
  0x128b001260004500106000000304c00c8b000c600045014501890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050084300002020ccd0a0cd020cc,
  0x12eb001260192c000005992d5192d5808d5008d3c46d3446d0446c5880d5080d0170a0150a010aa001660014600106010eb001060192c000001852d0192d0192c000001852d0192d0192c0004500045,
  0x584ad0162a00166000260990d1890d0090c000010016600146000e6000a65890d5090d5808d5008d5880d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c000250192c00020048ec,
  0x304c00c8b000c600045014502090d0090c00020048ec001262090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab000a62090d0090c00025,
  0x1890d0090c06050000250192c00020048ec001260192c00045001060192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c00045000250128b0012600045001060004500000,
  0x5880d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c000003a0cd0384c3880d00e8b000e61890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d,
  0x2090d0090c000e600000028ec0286c0284c012ab010ab00cab000a62090d0090c00025584ad0162a00166000260990d1890d0090c00001001660014600126000e6000a65890d5090d4c4ed5808d5008d,
  0x251890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050584ad0162a0016600026000452090d0090c00045000e6048ec001262090d0090c000e0,
  0xa62090d0090c0002018d0d0990d1890d0090c000251890d0090c00001001660014600126000e6000a64c4ed044ec5808d5008d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c,
  0x58ec0172b0170b016cb001662090d0090c000250146b2090d0090c00025048ec001262090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab,
  0xecb020cc000130016600026000000386c0384c012eb010eb00ecb000e6210ed010ec00020124ed494ed294ed210ed010ec00000458ed5008d35c6d05c6c3880d016ea010ea016aa010aa0016600106,
  0x490cd290cd010cc00025584ad0162a00166000260a0cd020cc0002020ccd0a0cd000010170a0150a0166a0146a001660014600066000a65808d5008d5880d5080d010aa001660014600106012eb010eb,
  0x5080d3880d0170a0150a010ea010aa00166001460010600045120cd210cd010cc00000120cd210cd0306c0304c000c6000000286c0284c012ab010ab00cab000a6120cd210cd010cc00020214cd120cd,
  0x584ad0162a001660002600045000e6048ec00020048ec00025048ec584ad0162a001660002600045000e6048ec00020048ec00020048ec00630120cd210cd00126000a0390cd290cd5808d5008d5880d,
  0x3080d0170a010ea010ca010aa00166001060150b00106188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050180ad000ac0162a00166000260001300025048ec,
  0x14ab012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc000010016600106000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc0000100166000e6000c6000a65808d3880d,
  0x20124ad494ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450152b00126208cd008cc000000306c0304c014cb012cb010cb000c6208cd008cc000000286c0284c,
  0xcc090300152b00146020ac0002020cad0a0ad00025012cb020ac0002020cad0a0ad020ac0c0701008d0008c0162a0016600026000130016600026000000306c0304c012cb010cb000c6210ad010ac,
  0x106000e6000c6000a63a0ad320ad014ea014ca014aa001460150b0130b180cd000cc0000100106000e6000a63a0ad0150a014ea014aa00146014cb012cb584cd180cd000cc0000001ccd584cd180cd,
  0xa0ad020ac00001000e6000c6000a63a0ad320ad0130b014ea014ca014aa0014600106010cc0150b000000306c0304c014cb012cb000c6210cd010cc00020124cd494cd294cd210cd010cc0000100166,
  0x170a010ea010ca010aa00166001060150b0130b00106120ad010ac00025120ad210ad010ac000000286c0284c014ab012ab000a6120ad210ad010ac00020214ad120ad490ad290ad010ac0002020cad,
  0x100ad000ac018300130b001060108c000000306c0304c012cb000c62108d0108c000201248d4948d2948d2108d0108c000130001300045120ad210ad0152b00126000a0390ad310ad290ad3880d3080d,
  0x152b00146020cc0002020ccd0a0cd00025012cb010cb020cc0002020ccd0a0cd020cc0c0700150b100ad000ac0162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x12600025010cb120cd210cd010cc000004286d0286c4284d0284c014ab012ab010ab000a6120cd210cd010cc0002020ccd0a0cd020cc00001000e6000c6000a63a0cd320cd014ea014ca014aa00146,
  0x4306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec0605000c30012cb010cb180ad000ac0000001cad180ad000ac000130001300045120cd210cd0152b,
  0x20048cc012eb001260190c000005990d5190d2908d3c46d3446d0446c5880d5080d0170a0150a010aa001660014600106000001850d0190d0190c000001850d0190d0190c05050010eb188ed008ec,
  0x2090d0090c00020048cc012eb001262090d0090c000004306d0306c4304d0304c00ecb000c62090d0090c00000028cc4286d0286c4284d0284c012ab010ab00eab00cab000a62090d0090c000250190c,
  0x284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed3908d2908d5880d5080d3880d0170a0150a010ea010aa001660014600106188ed00025,
  0x3050208ed008ec00020048cc00126208ed008ec000004386d0386c4384d0384c012eb010eb00ecb000e6208ed008ec000004306d0306c4304d0304c000c6208ed008ec00000028cc4286d0286c4284d,
  0x4304d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c00020048cc001260190c00045000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c,
  0x8ec060500000100146504ad0150b0142a000260990d1890d0090c000a05890d5090d3908d2908d5880d3880d0170a0150a010ea010aa00166001061890d00025010eb1890d0090c000004306d0306c,
  0x3880d0170a0150a010ea010aa001660014600106188ed000004384d0384c010eb00e8b000e6188ed008ec000004306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed,
  0xc6208ed008ec00000428cd028cc4286d0286c4284d0284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed4c4cd3908d2908d5880d5080d,
  0x25000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c03050208ed008ec00045000e6448cd048cc00126208ed008ec000e0208ed008ec000e6000004306d0306c4304d0304c,
  0x388ed4384d0384c010eb00e8b000e61890d0090c000004306d0306c4304d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c00025000e6448cd048cc001260190c,
  0x188ed008ec06050584ad0162a00166000260000100146504ad0150b0142a000260990d1890d0090c000a05890d5090d4c4cd3908d2908d5880d3880d0170a0150a010ea010aa00166001061890d00000,
  0x4c4cd044cc3908d2908d5080d3880d0170a0150a010ea010aa001660014600106188ed00025010eb188ed008ec000004306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced,
  0x208ed008ec000004306d0306c4304d0304c000c6208ed008ec00000428cd028cc4286d0286c4284d0284c012ab010ab00cab000a6208ed008ec0002018ced098ed188ed008ec00025188ed008ec000a0,
  0x100cd000cc000010016600106458cd058cc0172b0170b016cb00166208ed008ec000250146b208ed008ec00025448cd048cc00126208ed008ec000004386d0386c4384d0384c012eb010eb00ecb000e6,
  0x188cd008cc0002009ccd188cd008cc060500150b180ad000ac0162a0016600026000250150b100cd000cc584ad0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd,
  0x8cc00001000e6000c6000a6014ea014ca014aa001460152b00146008cc000a03908d3108d2908d3880d3080d0170a010ea010ca010aa0016600106188cd00025010cb188cd008cc0002018ccd098cd,
  0x8cc000450152b00126208cd008cc000004306d0306c4304d0304c014cb012cb010cb000c6208cd008cc000004286d0286c4284d0284c014ab012ab010ab000a6208cd008cc0002018ccd098cd188cd,
  0x8c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c088300162a0142a001660014600026000130016600026000250170b208cd008cc01524014ea014ca014aa00146208cd,
  0xc6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050010cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090301008d0008c000005848d5048d1048d0108d1008d,
  0x25208cd008cc000000306c0304c000c6208cd008cc000000286c0284c010ab00cab000a6208cd008cc0002018ccd098cd188cd008cc0002500106188cd008cc00025188cd008cc000000306c0304c,
  0x110c048700003208230084300130b000ac000250150b014cb00146208cd008cc00001001660014600106000e6000a6388cd3882d0172a0152a012ea012aa001660014600126208cd008cc0130b012cb,
  0x28cc0286c0284c012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000000306c0304c012cb010cb000c60212c0002020d2d0a12d0212c0c070000001050d0110d0110c000001050d0110d,
  0x14600106010cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c000001854d0194d0194c000001854d0194d0194c05050001060003300000028ec,
  0x14600106010cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa00166,
  0xa05994d2912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2096d0096c00045001262096d0096c00126000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa00166,
  0xa02912d5808d5008d3880d0170a0150a010ea010aa001660014600106010cb2094d0094c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c,
  0x210c0002020d0d0a10d0210c00020050ec050cc0152b0150b001460110c00013000a02912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2094d0094c00045001262094d0094c00126,
  0x28ec028cc0286c0284c012ab010ab000a61212d2112d0112c00020050ec050cc0152b0150b001460112c000001052d0112d0112c000001052d0112d0112c08870000000306c0304c012cb010cb000c6,
  0x1660014600106010cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c000001854d0194d0194c000001854d0194d0194c05050001060003300000,
  0x1660014600106010cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa,
  0x50ec050cc0152b0150b001460194c000a05994d2912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2096d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa,
  0x10aa00166001060150b2094d0094c000a02912d5808d5008d3880d0170a0150a010ea010aa001660014600106010cb2094d0094c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020,
  0x190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c05050000320002020d0d0a10d0210c00013000a02912d5808d3880d3080d0170a010ea010ca,
  0x12ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045010eb0092c000004306d0306c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c0605000106,
  0x152b0150b001460190c000450150b2092d0092c00045001262092d0092c00045010eb2092d0092c000004306d0306c3082d010cb00c6b000c62092d0092c00000428ed028ec028cc4286d0286c0284c,
  0x10ec00032000452090d0090c00045001262090d0090c000452090d0090c000000306c3082d00c6b000c62090d0090c00000028ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc,
  0x1850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c05050000320003308230000000306c0304c012cb010cb000c6210ed010ec0003200020124ed294ed210ed,
  0x10ab000a62092d0092c0002018d2d0992d1892d0092c00045010eb0092c000000304c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050001060190c00000,
  0x152b0150b001460190c000450150b2092d0092c00045001262092d0092c00045010eb2092d0092c000000304c3082d010cb00c6b000c62092d0092c00000028ec428cd028cc4286d0286c0284c012ab,
  0x3200033000452090d0090c00045001262090d0090c000452090d0090c000000304c3082d00c6b000c62090d0090c00000028ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc,
  0x10ac000000306c0304c010cb000c6210ad010ac00020124ad294ad210ad010ac000000306c0304c012cb010cb000c6210cd010cc00020124cd294cd210cd010cc0003300020124ed294ed210ed010ec,
  0x284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc0004500106188cd008cc00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc060500130b00126210ad,
  0x12ea012ca012aa00166001260152b0150b00146018ec0004500106018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000045012cb208cd008cc000000286c4a84d,
  0x388cd390ad290ad3882d0172a0152a012ea012aa001660014600126012cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec000a0388cd308cd390ad310ad290ad3882d3082d0172a,
  0x188ad008ac0130b00045188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c000450152b208cd008cc0002018ced098ed188ed008ec0004500106188ed008ec000a0,
  0x184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000126208ad008ac00045208ad008ac000000286c0284c012ab000a6208ad008ac0002018cad098ad188ad008ac0004500106,
  0x8ac0002018ccd098cd188cd008cc0004500106188cd008cc0130b00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450152b00146018cc000450130b018cc00000,
  0x104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac01830001060108c000000306c0304c000c62108d0108c000201248d2948d2108d0108c00045208ad,
  0x12ab010ab000a6208cd008cc0002018ccd098cd188cd008cc00045188cd00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc060500130b100ad000ac00000584ad504ad,
  0x166001260152b0150b00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000126208cd008cc00045010cb208cd008cc000004286d0286c4284d0284c,
  0x12ea012aa001660014600126012cb010cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec0000100166000e6000c6000a6388cd308cd580ad3882d3082d0172a012ea012ca012aa,
  0x584ad504ad180ad000ac0000001cad584ad504ad180ad000ac000450150b208cd008cc0002018ced098ed188ed008ec00045188ed000010016600146000e6000a6388cd580ad500ad3882d0172a0152a,
  0xa6208cd008cc0002018ccd098cd188cd008cc00025188cd00025010eb188cd008cc000004306d0306c4304d0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050010cb,
  0x388cd3882d0172a0152a012ea012aa001660014600126208cd008cc0130b012cb00025010eb208cd008cc000004306d0306c4304d0304c000c6208cd008cc000004286d0286c4284d0284c010ab00cab,
  0x2009d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200a3000c300130b000ac000250150b014cb00146208cd008cc00001000e6000a6,
  0x1262092d0092c00045010cb2092d0092c00000028ec028cc4286d0286c0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045010cb1892d0092c0002018d2d0992d1892d0092c,
  0x192d0192c000001852d0192d0192c05050010cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c00020450ed050ec050cc0152b0150b001460190c000450150b2092d0092c00045,
  0x10eb2092d0092c00000028ec028cc4286d0286c4284d0284c012ab010ab00cab000a62092d0092c00020450ed050ec050cc0152b0150b014cb001460192c00045000001852d0192d0192c000001852d,
  0x1852d0192d0192c050501890d000250150b2092d0092c000010016600146000e6000c6000a63892d580ad500ad3882d0172a0152a012ea012aa001660014600126012cb001262092d0092c00025,
  0x10aa001660014600106010cb2092d0092c00000028ec028cc0286c0284c012ab010ab000a62092d0092c00020050ec050cc0152b0150b001460192c000001852d0192d0192c000001852d0192d0192c,
  0x990d1890d0090c000a03890d3090d3908d3108d2908d3880d3080d0170a010ea010ca010aa00166001060150b2092d0092c00045001262092d0092c000a03890d3908d2908d3880d0170a0150a010ea,
  0x3300033000330003300033000200887000033000004306d0306c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0003300033000330003300033000330002004870000320002018d0d,
  0x100ed000ec000320002020d0d0a10d0210c0001300033000003210d4306d0306c010cb000c61212d2112d0112c00000428ed028ec028cc4286d0286c4284d0284c012ab010ab000a61212d2112d0112c,
  0xc00190c0002018d0d0990d0190c0002018d0d0990d0190c00033000330003300033000330003300020028900003200a3000000584ed504ed104ed010ed100ed000ec0003200000594ed514ed014ed,
  0x94c000000304c010cb00c8b000c61894d0094c0002018d4d0994d1894d0094c06050000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c0305000033,
  0x94c00045010eb0094c000000304c3082d010cb00c6b000c62094d0094c00000028ec428cd028cc4286d0286c0284c012ab010ab000a62094d0094c0002018d4d0994d1894d0094c00045010eb1894d,
  0x10eb1892d0092c000004304d0304c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c00020450ed050ec450cd050cc0152b0150b001460192c000450150b2094d0094c00045001262094d,
  0x4304d0304c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0003300033000330003300033000330002004870000320002018d0d0990d0190c0002018d2d0992d1892d0092c00045,
  0x33000003210d4304d0304c010cb000c61212d2112d0112c00000028ec428cd028cc4286d0286c4284d0284c012ab010ab000a61212d2112d0112c0003300033000330003300033000200887000033,
  0x584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed014ed100ed000ec00032000330002020d0d0a10d0210c00013,
  0x188ad008ac0004500106188ad008ac0130b00045012cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac06050001262108d0108c00000584cd504cd104cd010cd100cd000cc00000,
  0x18cc000450130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000045012cb208ad008ac000000286c4a84d0284c012ab000a6208ad008ac0002018cad098ad,
  0x450152b208ad008ac0002018ccd098cd188cd008cc0004500106188cd008cc0130b00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450152b00146
]
private def s16 : State := State.mk 5 19356983674581838899597554 16735088303495706094958730441602270902726413 9747225852404363445594099 25821255692 606428013 49085307757 149879795598892236851 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 4), (0, 3, 0), (0, 2, 1)]
private def w16 : List Nat := [
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x18ac00045018ac00000184ad018ad018ac00000184ad018ad018ac050501888d0088c00025208ad008ac0004500126208ad008ac0130b000000286c0284c010ab000a6208ad008ac00025018ac00045,
  0x18ad018ac00000184ad018ad018ac03050001262088d0088c000000286c0284c000a62088d0088c00025208ad008ac0002500126208ad008ac000000286c0284c000a6208ad008ac00025018ac00045,
  0x8c0883038c2d0122a00026000452088d0088c00025188ad008ac0004500106188ad008ac0130b0002018cad098ad188ad008ac0002009cad188ad008ac00025018ac000450130b018ac00000184ad,
  0x98cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d,
  0x208cd008cc00045188cd008cc000010016600146000c6000a6588cd508cd5808d5008d5880d5080d0170a0150a010ca010aa001660014600106188cd008cc000000386c0384c000e6008cc0002018ccd,
  0x180ad000ac00045208cd008cc00025048ec00020048ec00020048ec00025048ec00020048ec0063000126208cd008cc000000386c0384c000e6208cd008cc000000286c0284c012ab010ab00eab000a6,
  0x16600146000e6000c6000a6588cd5808d5880d3880d0170a010ea010ca010aa00166001060150b00106188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x384c014eb012eb010eb000e6208cd008cc000000286c0284c014ab012ab010ab000a6208cd008cc00025188cd008cc00100000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc00001,
  0x13000000386c0384c012eb010eb000e6210ad010ac00020124ad494ad314ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450152b00126208cd008cc000000386c,
  0xe6000c6000a6588ad5880d3880d0170a010ea010ca010aa00166001060150b00106188ad008ac0130b00025188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c,
  0x150b00146020ec0002020ced0a0ed00025012eb020ec0002020ced0a0ed020ec0c070018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050188ad000010016600146,
  0x10ec000000286c0284c014ab012ab010ab000a6120ed210ed010ec00020214ed120ed490ed310ed290ed010ec00025020ec000010016600106000e6000c6000a63a0ed014ea014ca014aa001460152b,
  0x6300152b00126018cc000130001300045120ed210ed0152b0130b00126000a0390ed310ed290ed598cd5880d3880d0170a010ea010ca010aa00166001060150b0130b00106010ec00025120ed210ed,
  0x12ab000a6208cd008cc00025018cc00025048ec000450130b0104b00106048ec00025000e6048ec00020048ec00020048ec00025048ec000450130b0104b00106048ec00025000e6048ec00020048ec,
  0x8ac000000286c0284c014ab012ab000a6208ad008ac00025188ad008ac00025208cd008cc000450152b00126208cd008cc000000386c0384c014eb012eb000e6208cd008cc000000286c0284c014ab,
  0x450152b00126018cc00045018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc03050208ad000450152b00126208ad008ac000000386c0384c014eb012eb000e6208ad,
  0x140000e6000c6000a6588cd5880d3880d0170a010ea010ca010aa00166001060150b00106188cd008cc0130b00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc00025018cc,
  0x104ad010ad000ac00000014ad100ad000ac018300130b001060108c000000386c0384c012eb000e62108d0108c000201248d4948d3148d2948d2108d0108c00025208ad008ac00025188cd008cc,
  0x10aa001660010600000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050012eb010eb020cc0002020ccd0a0cd020cc0c0700150b100ad000ac00000104ad010ad100ad000ac,
  0x284c014ab012ab010ab00eab000a6208ed008ec00001018ec000003d44d0544c014ca014aa001460152b014eb00146000250152b00126018ec00000598ed3108d2908d3c44d0444c5880d0170a010ca,
  0x14ca014aa001460152b00146020cc0002020ccd0a0cd00001208ed008ec00025208ed00100000c6000a6588ed5882d0172a012ca012aa00166001260152b00126208ed008ec000004286d0286c4284d,
  0x120cd210cd0152b0012600025010eb120cd210cd010cc000004286d0286c4284d0284c014ab012ab010ab000a6120cd210cd010cc000250170b020cc000010016600106000e6000c6000a63a0cd014ea,
  0x1660014600106188cd000004386d0386c4384d0384c000e6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012eb010eb180ad000ac0000001cad180ad000ac000130001300045,
  0xeab000a6208ed008ec00001018ec0002500126018ec0002500000184ed018ed018ec00000184ed018ed018ec05050188cd008cc000a0588cd508cd3108d2908d5880d5080d0170a0150a010ca010aa,
  0x4286d0286c4284d0284c012ab010ab00eab000a6208cd008cc00001208ed008ec0002500126208ed008ec000004386d0386c4384d0384c000e6208ed008ec000004286d0286c4284d0284c012ab010ab,
  0x150b180ad000ac00045208cd008cc00025448ed048ec00020048ec00020448ed048ec00025448ed048ec00020048ec0063000126208cd008cc000004386d0386c4384d0384c000e6208cd008cc00000,
  0x1460152b00146008cc000a0588cd3908d3108d2908d5880d3880d0170a010ea010ca010aa0016600106188cd00025010eb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050,
  0x386c4384d0384c014eb012eb010eb000e6208cd008cc000004286d0286c4284d0284c014ab012ab010ab000a6208cd008cc00025188cd008cc000010016600106000e6000c6000a6014ea014ca014aa,
  0x286c3ac4d32c4d0284c000a600a8a000a600091000a6000710142a00146000260001300025208cd008cc01524014ea014ca014aa00146208cd008cc000450152b00126208cd008cc000004386d,
  0x18c8d0988d1888d0088c0002039c8d09c8d1888d0088c0605000e4a000e6000003b46d2b46d0306c2b04d0304c000c6000003ac6d32c6d0286c3ac4d32c4d0284c000a600a4a000a60005100c8a000c6,
  0x164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050010cb001061888d0088c0002038c8d18c8d0988d1888d0088c0002009c8d38c8d,
  0x144a0124a14428001460004601504010ea014cb010aa001660014600106018ac0130b0164a0124a0016600046000a05888d3888d5880d3880d0170a0150a010ea010aa0016600146001060130b018ac,
  0x12600106208ad008ac0130b0164a0144a14428001660014600046000200a4ad38cad208ad008ac000003a86d0286c3ac4d32c4d0284c010ab00cab000a638cad008ac000010014600106018ac0130b,
  0x130b0144a0124a1442800146000460000100166001260010658cad48cad38cad208ad008ac0130b0164a0124a0016600046000a05888d3888d5880d3880d0170a0150a010ea012cb010aa0016600146,
  0x1262088d0088c000200a48d38c8d2088d0088c000003a86d0286c3ac4d32c4d0284c00cab000a638c8d0088c000251888d0088c0002038c8d18c8d0988d1888d0088c000010014600106208ad008ac,
  0x3888d5882d3882d0172a0152a012ea012aa0016600146001260130b018ac0164a0144a1442800166001460004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac03050012cb,
  0x8ac0002039cad09cad188ad008ac000010014600126018ac0130b0144a0104a144280014600046015240150b012ea014cb012aa001660014600126018ac0130b0164a0104a0016600046000a05888d,
  0x5882d3882d0172a0152a012ea010cb012aa00166001460012600106188ad008ac0130b0164a0144a144280016600146000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad,
  0x18ac0305038c8d2088d0088c000010014600126188ad008ac0130b0144a0104a1442800146000460002058cad40cad38cad18cad098ad188ad008ac0130b0164a0104a0016600046000a05888d3888d,
  0x58c8d0164a0104a0016600046000003cc6d34c6d2cc6d04c6c0152b0130b012cb00126018ac58c8d48c8d0164a0124a001660004600000184ad018ad018ac00000184ad018ad018ac00000184ad018ad,
  0x48c8d0164a0124a00166000460002038cad18cad098ad188ad008ac0002009cad38cad18cad098ad188ad008ac0002039cad09cad188ad008ac0000100126018ac48c8d0124a0104a0004600025018ac,
  0x1048d0108d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a000252088d0088c0000100126188ad008ac48c8d0124a0104a00046000010012600106188ad008ac58c8d,
  0x446c0130b010cb00106180ad000ac00025012eb504ad180ad000ac0000001cad504ad180ad000ac090300164a0144a144280016600146000461008d0008c000005148d0148d1008d0008c000005048d,
  0x5b86d5386d4386d0386c2b84d0384c012eb010eb00ecb000e6210ad010ac00020124ad290ad210ad010ac000003dc6d35c6d2dc6d05c6c0172b0170b016cb00166180ad000ac000003c46d3446d2c46d,
  0x384c010eb00ecb000e62108d0108c000201248d2908d2108d0108c000250144a0124a1442800146000461008d0008c00013000003c46d3446d2c46d0446c0130b010cb010ab00106294ad010ac00000,
  0x10ad000ac00000504ad104ad010ad000ac00000514ad014ad100ad000ac018300130b012cb001262108d0108c000003c46d3446d2c46d0446c010cb010ab001062948d0108c000004386d0386c2b84d,
  0x14600126012eb504ad180ad000ac0000001cad504ad180ad000ac000002948d3cc6d34c6d2cc6d04c6c0172b0144a144280014600046100ad000ac00000514ad014ad100ad000ac00000504ad104ad,
  0x3908d2908d34c6d04c6c3882d0152a012ea012aa00146001260172b180ad000ac000003c46d3446d2c46d0446c010cb00106180ad000ac000002908d3cc6d34c6d04c6c5882d0172a0152a012aa00166,
  0x25012eb1888d0088c0002058c8d18c8d0988d1888d0088c0002009c8d58c8d18c8d0988d1888d0088c0002059c8d09c8d1888d0088c060500164a0144a0124a144280016600146000460001300000,
  0x5a86d5286d4a86d0286c3ac4d32c4d0284c012cb012ab00cab00126000a658c8d48c8d0088c000a05888d3888d5880d3880d0170a0150a010ea010aa0016600146001060130b010cb001061888d0088c,
  0x1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d3888d1888d0088c0605000e8a0e808000e60004000040000252088d0088c000200a48d58c8d48c8d2088d0088c000003cc6d34c6d2cc6d,
  0x130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c000000386c2b84d0384c000e61888d0088c0002018c8d0988d,
  0x1460012600086208ad008ac0130b000200a4ad208ad008ac000000306c2b04d0304c010cb000c6008ac000000286c3ac4d32c4d0284c010ab000a6008ac00025018ac000450150b00146018ac00045,
  0x1888d0088c00025001260130b0128a0014600086208ad008ac000a05888d3888d0170a010ea010ca010aa0016600126001060152b0150b0130b0168a0128a0016600086208ad008ac000450168a00166,
  0x18ac030500168a001660014600126000862088d0088c000200a48d2088d0088c000000306c2b04d0304c000c60088c000000286c3ac4d32c4d0284c000a60088c000251888d0088c0002018c8d0988d,
  0x9cad588ad388ad188ad008ac000250172b018ac000250152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad518ad018ad,
  0x188ad008ac0002018cad098ad188ad008ac0004500106188ad008ac0130b000000386c2b84d0384c012eb000e6188ad008ac0002018cad098ad188ad008ac0002009cad18cad098ad188ad008ac00020,
  0x18ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad018ad018ac00025000250002500025000250004004cac01250001260152b0168a0128a00166000862088d0088c000250172b,
  0x5048d1008d0008c000000148d5848d5008d1008d0008c01890001260168a0128a00166001460008600025001260128a00146000862088d0088c00001018ac00025000250130b018ac00000184ad018ad,
  0x500ad000ac030900130b1008d0008c00025012eb5848d5048d1008d0008c000004b06d0306c2b04d0304c012cb000c65848d5048d1008d0008c000004a86d0286c3ac4d32c4d0284c012ab000a65848d,
  0x584ad504ad184ad018ad180ad000ac00000584ad504ad184ad018ad180ad000ac0000001cad584ad504ad184ad018ad180ad000ac0000059cad51cad01cad180ad000ac00000584ad184ad018ad,
  0x1808d0008c000005848d1848d0188d5008d0008c000004b86d0386c2b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac,
  0x100ad000ac028900130b1808d0008c000005848d5048d1848d0188d1808d0008c000005848d5048d1848d0188d1808d0008c0000001c8d5848d5048d1848d0188d1808d0008c0000059c8d51c8d01c8d,
  0x504ad100ad000ac000004b06d0306c2b04d0304c012cb010cb000c6584ad504ad100ad000ac000004a86d0286c3ac4d32c4d0284c012ab010ab000a6584ad504ad100ad000ac00000014ad584ad500ad,
  0xe6a000e60008000080000004b86d0386c2b84d0384c012eb010eb000e6018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac0002058cad18cad098ad018ac00025012eb010eb584ad,
  0x18ad018ac00000184ad018ad018ac00000184ad018ad018ac050500166a0146a001660014600106000661888d0088c0002009c8d1888d0088c0002018c8d0988d0088c0002009c8d1888d0088c06050,
  0x5384d0384c010eb000e6208ad008ac000000286c5a84d5284d3a84d0284c010ab000a6208ad008ac000250170b018ac000003d44d3544d2d44d0544c0150b00146018ac000450130b018ac00000184ad,
  0x18c8d0988d1888d0088c000003dc4d35c4d2dc4d05c4c0170b00166208ad008ac000003d44d3544d2d44d0544c0150b00146208ad008ac0002500126208ad008ac0130b000000386c33c4d2bc4d5b84d,
  0x18ac00000184ad018ad018ac03050001262088d0088c000000386c33c4d2bc4d0384c000e62088d0088c000000286c3a84d0284c000a62088d0088c000250146a0106a00146000661888d0088c00020,
  0x66188ad008ac0130b0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac000450152b00146018ac000450130b018ac00000184ad018ad018ac00000184ad018ad,
  0x18ad018ac00000184ad018ad018ac00000184ad018ad018ac030502088d0088c000250130b0146a0106a0014600066188ad008ac0002018cad098ad188ad008ac000250166a0146a001660014600106,
  0x3544d2d44d0544c001460150b0166a0146a001660010600066188ad008ac0002009cad188ad008ac0002018cad098ad008ac0002009cad188ad008ac00025018ac00045018ac00045018ac00000184ad,
  0x2018c8d0988d0088c0002009c8d1888d0088c060500166a0146a0106a001660014600066000452088d0088c000003d44d3544d2d44d0544c001460150b0146a0106a00066188ad008ac000003d44d,
  0x2088d0088c0130b000252088d0088c000000286c5a84d5284d4284d0284c010ab000a62088d0088c0002009c8d1888d0088c0002009c8d18c8d0988d1888d0088c0002009c8d1888d0088c000250088c,
  0x172b018ac000003d44d3544d2d44d0544c0152b0150b00146018ac000003c44d3444d2c44d0444c00106018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad018ad018ac0305000126,
  0x5888d0172a0152a012ca012aa001660014600126012eb008ac0002018cad098ad008ac0002009cad188ad008ac000010016600146000e6000c6000a63888d3882d0152a012ea012ca012aa0014600126,
  0x170b001662088d0088c000003d44d3544d2d44d0544c0150b001462088d0088c0002009cad188ad008ac0002009cad18cad098ad188ad008ac0002009cad188ad008ac000010016600146000c6000a6,
  0x6000060000003dc4d35c4d2dc4d05c4c
]
private def s17 : State := State.mk 5 19347538941616099608908018 16735088303495706094958730441602270902726413 9747225852404363445594099 25821255692 606428013 49085307757 149879795598892236851 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 4), (0, 3, 0), (0, 2, 1)]
private def w17 : List Nat := [
  0xc070012cb010cb180ad000ac0000001cad180ad000ac090300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c0883038c2d30c2d0122a0001800031,
  0x128b001260004500106000000306c00c8b000c600045012501890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050082300002020ccd0a0cd020cc,
  0x12eb001260192c000005992d5192d5808d5008d3c44d3444d0444c5880d5080d0170a0150a010aa001660014600106010eb001060192c000001852d0192d0192c000001852d0192d0192c0004500045,
  0x584ad0162a00166000260990d1890d0090c000010016600146000e6000a65890d5090d5808d5008d5880d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c000250192c00020048ec,
  0x306c00c8b000c600045012502090d0090c00020048ec001262090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab000a62090d0090c00025,
  0x1890d0090c06050000250192c00020048ec001260192c00045001060192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c00045000250128b0012600045001060004500000,
  0x5880d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c000003a0cd0386c3880d00e8b000e61890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d,
  0x2090d0090c000e600000028ec0286c0284c012ab010ab00cab000a62090d0090c00025584ad0162a00166000260990d1890d0090c00001001660014600126000e6000a65890d5090d4c4ed5808d5008d,
  0x251890d0090c000000306c0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c06050584ad0162a0016600026000452090d0090c00045000e6048ec001262090d0090c000e0,
  0xa62090d0090c0002018d0d0990d1890d0090c000251890d0090c00001001660014600126000e6000a64c4ed044ec5808d5008d5080d3880d0170a0150a010ea010aa0016600146001061890d0090c,
  0x58ec0172b0170b016cb001662090d0090c000250146b2090d0090c00025048ec001262090d0090c000000386c0384c012eb010eb00ecb000e62090d0090c00000028ec0286c0284c012ab010ab00cab,
  0xecb020cc000130016600026000000386c0384c012eb010eb00ecb000e6210ed010ec00020124ed494ed294ed210ed010ec00000458ed5008d35c4d05c4c3880d016ea010ea016aa010aa0016600106,
  0x490cd290cd010cc00025584ad0162a00166000260a0cd020cc0002020ccd0a0cd000010170a0150a0166a0146a001660014600066000a65808d5008d5880d5080d010aa001660014600106012eb010eb,
  0x5080d3880d0170a0150a010ea010aa00166001460010600045120cd210cd010cc00000120cd210cd0306c0304c000c6000000286c0284c012ab010ab00cab000a6120cd210cd010cc00020214cd120cd,
  0x584ad0162a001660002600045000e6048ec00020048ec00020048ec00025048ec584ad0162a001660002600045000e6048ec00020048ec00630120cd210cd00126000a0390cd290cd5808d5008d5880d,
  0x3080d0170a010ea010ca010aa00166001060150b00106188cd008cc00025188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050180ad000ac0162a00166000260001300025048ec,
  0x14ab012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc000010016600106000e6000c6000a6014ea014ca014aa001460152b0150b00146008cc0000100166000e6000c6000a65808d3880d,
  0x20124ad494ad294ad210ad010ac00025208cd008cc001400152b0150b00146208cd008cc000450152b00126208cd008cc000000306c0304c014cb012cb010cb000c6208cd008cc000000286c0284c,
  0xcc090300152b00146020ac0002020cad0a0ad00025012cb020ac0002020cad0a0ad020ac0c0701008d0008c0162a0016600026000130016600026000000306c0304c012cb010cb000c6210ad010ac,
  0x106000e6000c6000a63a0ad320ad014ea014ca014aa001460150b0130b180cd000cc0000100106000e6000a63a0ad0150a014ea014aa00146014cb012cb584cd180cd000cc0000001ccd584cd180cd,
  0xa0ad020ac00001000e6000c6000a63a0ad320ad0130b014ea014ca014aa0014600106010cc0150b000000306c0304c014cb012cb000c6210cd010cc00020124cd494cd294cd210cd010cc0000100166,
  0x170a010ea010ca010aa00166001060150b0130b00106120ad010ac00025120ad210ad010ac000000286c0284c014ab012ab000a6120ad210ad010ac00020214ad120ad490ad290ad010ac0002020cad,
  0x100ad000ac018300130b001060108c000000306c0304c012cb000c62108d0108c000201248d4948d2948d2108d0108c000130001300045120ad210ad0152b00126000a0390ad310ad290ad3880d3080d,
  0x152b00146020cc0002020ccd0a0cd00025012cb010cb020cc0002020ccd0a0cd020cc0c0700150b100ad000ac0162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000014ad,
  0x12600025010cb120cd210cd010cc000004286d0286c4284d0284c014ab012ab010ab000a6120cd210cd010cc0002020ccd0a0cd020cc00001000e6000c6000a63a0cd320cd014ea014ca014aa00146,
  0x4306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec0605000a30012cb010cb180ad000ac0000001cad180ad000ac000130001300045120cd210cd0152b,
  0x20048cc012eb001260190c000005990d5190d2908d3c44d3444d0444c5880d5080d0170a0150a010aa001660014600106000001850d0190d0190c000001850d0190d0190c05050010eb188ed008ec,
  0x2090d0090c00020048cc012eb001262090d0090c000004306d0306c4304d0304c00ecb000c62090d0090c00000028cc4286d0286c4284d0284c012ab010ab00eab00cab000a62090d0090c000250190c,
  0x284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed3908d2908d5880d5080d3880d0170a0150a010ea010aa001660014600106188ed00025,
  0x3050208ed008ec00020048cc00126208ed008ec000004386d0386c4384d0384c012eb010eb00ecb000e6208ed008ec000004306d0306c4304d0304c000c6208ed008ec00000028cc4286d0286c4284d,
  0x4304d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c00020048cc001260190c00045000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c,
  0x8ec060500000100146504ad0150b0142a000260990d1890d0090c000a05890d5090d3908d2908d5880d3880d0170a0150a010ea010aa00166001061890d00025010eb1890d0090c000004306d0306c,
  0x3880d0170a0150a010ea010aa001660014600106188ed000004386d0386c010eb00e8b000e6188ed008ec000004306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed,
  0xc6208ed008ec00000428cd028cc4286d0286c4284d0284c012ab010ab00cab000a6208ed008ec00025584ad0162a0016600026098ed188ed008ec000a0588ed508ed4c4cd3908d2908d5880d5080d,
  0x25000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c03050208ed008ec00045000e6448cd048cc00126208ed008ec000e0208ed008ec000e6000004306d0306c4304d0304c,
  0x388ed4386d0386c010eb00e8b000e61890d0090c000004306d0306c4304d0304c000c60090c0002018d0d0990d1890d0090c0002009d0d1890d0090c000250190c00025000e6448cd048cc001260190c,
  0x188ed008ec06050584ad0162a00166000260000100146504ad0150b0142a000260990d1890d0090c000a05890d5090d4c4cd3908d2908d5880d3880d0170a0150a010ea010aa00166001061890d00000,
  0x4c4cd044cc3908d2908d5080d3880d0170a0150a010ea010aa001660014600106188ed00025010eb188ed008ec000004306d0306c4304d0304c000c6008ec0002018ced098ed188ed008ec0002009ced,
  0x208ed008ec000004306d0306c4304d0304c000c6208ed008ec00000428cd028cc4286d0286c4284d0284c012ab010ab00cab000a6208ed008ec0002018ced098ed188ed008ec00025188ed008ec000a0,
  0x100cd000cc000010016600106458cd058cc0172b0170b016cb00166208ed008ec000250146b208ed008ec00025448cd048cc00126208ed008ec000004386d0386c4384d0384c012eb010eb00ecb000e6,
  0x188cd008cc0002009ccd188cd008cc060500150b180ad000ac0162a0016600026000250150b100cd000cc584ad0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd,
  0x8cc00001000e6000c6000a6014ea014ca014aa001460152b00146008cc000a03908d3108d2908d3880d3080d0170a010ea010ca010aa0016600106188cd00025010cb188cd008cc0002018ccd098cd,
  0x8cc000450152b00126208cd008cc000004306d0306c4304d0304c014cb012cb010cb000c6208cd008cc000004286d0286c4284d0284c014ab012ab010ab000a6208cd008cc0002018ccd098cd188cd,
  0x8c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c088300162a0142a001660014600026000130016600026000250170b208cd008cc01524014ea014ca014aa00146208cd,
  0xc6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050010cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090301008d0008c000005848d5048d1048d0108d1008d,
  0x25208cd008cc000000306c0304c000c6208cd008cc000000286c0284c010ab00cab000a6208cd008cc0002018ccd098cd188cd008cc0002500106188cd008cc00025188cd008cc000000306c0304c,
  0x110c048700003208430082300130b000ac000250150b014cb00146208cd008cc00001001660014600106000e6000a6388cd3882d0172a0152a012ea012aa001660014600126208cd008cc0130b012cb,
  0x28cc0286c0284c012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000000306c0304c012cb010cb000c60212c0002020d2d0a12d0212c0c070000001050d0110d0110c000001050d0110d,
  0x14600106010cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c000001854d0194d0194c000001854d0194d0194c05050001060003300000028ec,
  0x14600106010cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa00166,
  0xa05994d2912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2096d0096c00045001262096d0096c00126000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa00166,
  0xa02912d5808d5008d3880d0170a0150a010ea010aa001660014600106010cb2094d0094c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020050ec050cc0152b0150b001460194c,
  0x210c0002020d0d0a10d0210c00020050ec050cc0152b0150b001460110c00013000a02912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2094d0094c00045001262094d0094c00126,
  0x28ec028cc0286c0284c012ab010ab000a61212d2112d0112c00020050ec050cc0152b0150b001460112c000001052d0112d0112c000001052d0112d0112c08870000000306c0304c012cb010cb000c6,
  0x1660014600106010cb1896d0096c0002018d6d0996d1896d0096c0002009d6d1896d0096c06050000001854d0194d0194c000001854d0194d0194c000001854d0194d0194c05050001060003300000,
  0x1660014600106010cb2096d0096c00000028ec028cc0286c0284c012ab010ab000a62096d0096c0002018d6d0996d1896d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa,
  0x50ec050cc0152b0150b001460194c000a05994d2912d5808d3880d3080d0170a010ea010ca010aa00166001060150b2096d0096c000a05994d5194d2912d5808d5008d3880d0170a0150a010ea010aa,
  0x10aa00166001060150b2094d0094c000a02912d5808d5008d3880d0170a0150a010ea010aa001660014600106010cb2094d0094c00000028ec028cc0286c0284c012ab010ab000a62094d0094c00020,
  0x190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c05050000320002020d0d0a10d0210c00013000a02912d5808d3880d3080d0170a010ea010ca,
  0x12ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045010eb0092c000004304d0304c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c0605000106,
  0x152b0150b001460190c000450150b2092d0092c00045001262092d0092c00045010eb2092d0092c000004304d0304c3082d010cb00c6b000c62092d0092c00000428ed028ec028cc0286c4284d0284c,
  0x10ec00032000452090d0090c00045001262090d0090c000452090d0090c000000304c3082d00c6b000c62090d0090c00000028ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc,
  0x1850d0190d0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c05050000320003308430000000306c0304c012cb010cb000c6210ed010ec0003200020124ed294ed210ed,
  0x10ab000a62092d0092c0002018d2d0992d1892d0092c00045010eb0092c000000306c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c06050001060190c00000,
  0x152b0150b001460190c000450150b2092d0092c00045001262092d0092c00045010eb2092d0092c000000306c3082d010cb00c6b000c62092d0092c00000028ec428cd028cc0286c4284d0284c012ab,
  0x3200033000452090d0090c00045001262090d0090c000452090d0090c000000306c3082d00c6b000c62090d0090c00000028ec028cc0286c0284c012ab010ab000a62090d0090c00020050ec050cc,
  0x10ac000000306c0304c010cb000c6210ad010ac00020124ad294ad210ad010ac000000306c0304c012cb010cb000c6210cd010cc00020124cd294cd210cd010cc0003300020124ed294ed210ed010ec,
  0x284c012ab010ab000a6208cd008cc0002018ccd098cd188cd008cc0004500106188cd008cc00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc060500130b00126210ad,
  0x12ea012ca012aa00166001260152b0150b00146018ec0004500106018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000045012cb208cd008cc000004a86d0286c,
  0x388cd390ad290ad3882d0172a0152a012ea012aa001660014600126012cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec000a0388cd308cd390ad310ad290ad3882d3082d0172a,
  0x188ad008ac0130b00045188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c000450152b208cd008cc0002018ced098ed188ed008ec0004500106188ed008ec000a0,
  0x184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000126208ad008ac00045208ad008ac000000286c0284c012ab000a6208ad008ac0002018cad098ad188ad008ac0004500106,
  0x8ac0002018ccd098cd188cd008cc0004500106188cd008cc0130b00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450152b00146018cc000450130b018cc00000,
  0x104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac01830001060108c000000306c0304c000c62108d0108c000201248d2948d2108d0108c00045208ad,
  0x12ab010ab000a6208cd008cc0002018ccd098cd188cd008cc00045188cd00045010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc060500130b100ad000ac00000584ad504ad,
  0x166001260152b0150b00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec0305000126208cd008cc00045010cb208cd008cc000004286d0286c4284d0284c,
  0x12ea012aa001660014600126012cb010cb188ed008ec0002018ced098ed188ed008ec0002009ced188ed008ec0000100166000e6000c6000a6388cd308cd580ad3882d3082d0172a012ea012ca012aa,
  0x584ad504ad180ad000ac0000001cad584ad504ad180ad000ac000450150b208cd008cc0002018ced098ed188ed008ec00045188ed000010016600146000e6000a6388cd580ad500ad3882d0172a0152a,
  0xa6208cd008cc0002018ccd098cd188cd008cc00025188cd00025010eb188cd008cc000004306d0306c4304d0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050010cb,
  0x388cd3882d0172a0152a012ea012aa001660014600126208cd008cc0130b012cb00025010eb208cd008cc000004306d0306c4304d0304c000c6208cd008cc000004286d0286c4284d0284c010ab00cab,
  0x2009d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200c3000a300130b000ac000250150b014cb00146208cd008cc00001000e6000a6,
  0x1262092d0092c00045010cb2092d0092c00000028ec028cc0286c4284d0284c012ab010ab000a62092d0092c0002018d2d0992d1892d0092c00045010cb1892d0092c0002018d2d0992d1892d0092c,
  0x192d0192c000001852d0192d0192c05050010cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c00020450ed050ec050cc0152b0150b001460190c000450150b2092d0092c00045,
  0x10eb2092d0092c00000028ec028cc4286d0286c4284d0284c012ab010ab00cab000a62092d0092c00020450ed050ec050cc0152b0150b014cb001460192c00045000001852d0192d0192c000001852d,
  0x1852d0192d0192c050501890d000250150b2092d0092c000010016600146000e6000c6000a63892d580ad500ad3882d0172a0152a012ea012aa001660014600126012cb001262092d0092c00025,
  0x10aa001660014600106010cb2092d0092c00000028ec028cc0286c0284c012ab010ab000a62092d0092c00020050ec050cc0152b0150b001460192c000001852d0192d0192c000001852d0192d0192c,
  0x990d1890d0090c000a03890d3090d3908d3108d2908d3880d3080d0170a010ea010ca010aa00166001060150b2092d0092c00045001262092d0092c000a03890d3908d2908d3880d0170a0150a010ea,
  0x3300033000330003300033000200887000033000004304d0304c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0003300033000330003300033000330002004870000320002018d0d,
  0x100ed000ec000320002020d0d0a10d0210c0001300033000003210d4304d0304c010cb000c61212d2112d0112c00000428ed028ec028cc4286d0286c4284d0284c012ab010ab000a61212d2112d0112c,
  0xc00190c0002018d0d0990d0190c0002018d0d0990d0190c00033000330003300033000330003300020028900003200c3000000584ed504ed104ed010ed100ed000ec0003200000594ed514ed014ed,
  0x94c000000306c010cb00c8b000c61894d0094c0002018d4d0994d1894d0094c06050000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c0305000033,
  0x94c00045010eb0094c000000306c3082d010cb00c6b000c62094d0094c00000028ec428cd028cc0286c4284d0284c012ab010ab000a62094d0094c0002018d4d0994d1894d0094c00045010eb1894d,
  0x10eb1892d0092c000004306d0306c010cb00c8b000c61892d0092c0002018d2d0992d1892d0092c00020450ed050ec450cd050cc0152b0150b001460192c000450150b2094d0094c00045001262094d,
  0x4306d0306c012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0003300033000330003300033000330002004870000320002018d0d0990d0190c0002018d2d0992d1892d0092c00045,
  0x33000003210d4306d0306c010cb000c61212d2112d0112c00000028ec428cd028cc4286d0286c4284d0284c012ab010ab000a61212d2112d0112c0003300033000330003300033000200887000033,
  0x584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed014ed100ed000ec00032000330002020d0d0a10d0210c00013,
  0x188ad008ac0004500106188ad008ac0130b00045012cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac06050001262108d0108c00000584cd504cd104cd010cd100cd000cc00000,
  0x18cc000450130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc0305000045012cb208ad008ac000004a86d0286c0284c012ab000a6208ad008ac0002018cad098ad,
  0x450152b208ad008ac0002018ccd098cd188cd008cc0004500106188cd008cc0130b00045012cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc000450152b00146
]
private def s18 : State := State.mk 5 19347536635773090395082994 11157179744927682801867093876580726380539661 261431759766457083891 25821255692 606395245 49085340525 149879795598890106928 324597781820940991120749564527360 150994946 4064 [(0, 8, 5), (0, 9, 4)]
private def w18 : List Nat := [
  0x1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c0883038c2d30c2d28c2d0162a0142a0122a0016600146000260001800a2a0a208000a600031000120841008210,
  0x8cc000000286c0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b1008d0008c000005848d5048d1048d0108d,
  0x8cc000000286c0284c000a6208cd008cc0002018ccd098cd188cd008cc000010016600146000e6000c65808d5008d3880d3080d0170a0150a010ea010ca001660014600106188cd008cc00025188cd,
  0x146001060152b0150b014ab00146208cd008cc00025000c6048ec00020048ec00025000c6048ec00020048ec00020048ec0063000126208cd008cc000000306c0304c012cb010cb00cab000c6208cd,
  0x2108d0108c000201248d4948d2108d0108c000000286c0284c012ab010ab000a6210ad010ac00020124ad494ad210ad010ac000005808d2d46d0546c3880d3080d0170a014ea010ea014ca010ca00166,
  0x584ad504ad180ad000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac018300130b001060108c000000286c0284c012ab000a6,
  0x170a0150a010ea010ca001660014600106188cd00025010cb188cd008cc000004286d0286c4284d0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad,
  0x8cc000004306d0306c4304d0304c012cb010cb00cab000c6208cd008cc000004286d0286c4284d0284c000a6208cd008cc0002018ccd098cd188cd008cc00001000e6000c63908d3108d3880d3080d,
  0x388cd308cd2d46d0546c014ea014ca001460152b0150b014ab00146208cd008cc00025000c6448ed048ec00020048ec00025000c6448ed048ec00020048ec00020448ed048ec0063000126208cd,
  0x104cd010cd100cd00000104cd010cd000cc08830010ab0a0ad020ac0146a00e6a00c6a00146000e6000c6000660c0700108c000001048d0108d0108c000001048d0108d0108c088700001200020,
  0x304c010cb00cab000c6210cd010cc00000210cd0286c0284c000a60001300025100cd000cc000450150b014ab0148b00146100cd000cc000450130b012ab100cd000cc00000104cd010cd100cd000cc,
  0x1850d0190d0190c000001850d0190d0190c000001850d0190d0190c050500002009ced098ed188ed008ec000004286d0286c4284d0284c000a6008ec0002009ced188ed008ec0605000106000000306c,
  0x16600106250ad520ad0150b0148b0142b001460190c000c0000a6588ed510cd390cd310cd5908d2c46d0446c5880d5080d3880d3080d0170a0150a010ea010ca0016600146001060130b0190c00000,
  0x126001062090d0090c0130b012ab000004306d0306c0304c010cb00cab000c62090d0090c000250190c000c0588ed490cd390cd310cd5908d5880d4880d3880d3080d0152b0170a0130a010ea010ca,
  0x98ed008ec0002009ced098ed188ed008ec000252090d0090c001402090d0090c000c0000a6588ed510cd390cd310cd5908d2c46d0446c5880d5080d3880d3080d0170a0150a010ea010ca0016600146,
  0x146210cd010cc000450130b012ab00126210cd010cc00025208ed008ec00140208ed008ec0004500126208ed008ec0130b012ab000004306d0306c4304d0304c010cb00cab000c6208ed008ec00025,
  0xc6a00146000e6000c600066098cd188cd008cc0002009ccd188cd008cc060500a0ad0130b0001300001000e6000c65908d5880d4880d3880d3080d0130a010ea010ca00166001061508d5108d0144b,
  0x170a0150a010ea010ca001660014600106010ab208ed008ec00045018ec000450142b018ec0004500126018ec00000184ed018ed018ec00000184ed018ed018ec0505000106008cc000450146a00e6a,
  0x8cc00045208ed008ec0004500e6a00c6a00a6a000e6000c6000a6000660146b208ed008ec000010016600146000e6000c6000a6588cd508cd388cd308cd5908d2c46d0446c5880d5080d3880d3080d,
  0x10ea010ca001660014600106010ab00106018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd008cc00045098cd008cc0004500e6a00c6a00a6a000e6000c6000a600066098cd188cd,
  0x98ed188ed008ec0002009ced188ed008ec00045018ec000450142b018ec00045012ab00126018ec000010016600146000e6000c6000a6598ed5908d2c46d0446c5880d5080d3880d3080d0170a0150a,
  0x388ed308ed5908d2c46d0446c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106010ab00106008ec000000286c0284c000a6012ab010ab00cab0146a00e6a00a6a00146000e600066,
  0xc6000a6000660146b208cd008cc00045098ed008ec000000286c0284c000a6012ab010ab00e6a00c6a00a6a000e6000c600066098ed188ed008ec000010016600146000e6000c6000a6588ed508ed,
  0xe6000c6000a600066000130001300146000e6000c600066000130000000013000450144b0a0ad020ac00e6a00c6a00a6a000e6000c6000a60006600045208cd008cc0004500e6a00c6a00a6a000e6,
  0x25320ad0306c3080d00c8b000c60990d0090c000000286c0284c000a60090c0002009d0d1890d0090c06050010ab0146a0106a00e6a00146000e60006608270084700a0ad020ac0c0700001300013,
  0x10162a0142a00e2a0e20800166000e6000260306c0b02d3082d00c2b000c62090d0090c000450990d0090c0002009d0d0990d1890d0090c0002009d0d1890d0090c0002009d0d0990d1890d0090c,
  0x1890d0090c060500146a00e6a00c6a00146000e6000c600066000452090d0090c001402090d0090c00045001262090d0090c0130b012ab00000038ec038cc0386c0384c010eb00eab000e62090d0090c,
  0x30ec030cc0306c0304c00cab000c62090d0090c000250990d0090c0002009d0d0990d1890d0090c000400090c010ab001060002009d0d0990d1890d0090c000000286c0284c000a60090c0002009d0d,
  0x1010d0010c000000286c0284c000a61010d0010c000000150d1010d0010c02890010ab0106a00e6a00c6a000e6000c600066000252090d0090c001402090d0090c00045001262090d0090c012ab00000,
  0x286c0284c000a60190c0002018d0d0990d0190c000451010d0010c000455082d0142b001461010d0010c00020040ec040cc001061010d0010c00000030ec030cc0306c0304c010cb00cab000c6,
  0xc6000660001300146000e6000660000000013000450990d0190c000455108d0144b001460990d0190c00020040ec040cc001060190c00000030ec030cc0306c0304c010cb00cab000c60990d0190c,
  0x320ad0304c3080d00c8b000c6098ed008ec000000286c0284c000a6008ec0002009ced188ed008ec06050010ab0146a0106a00e6a00146000e6000660001300013000e6000c6000660001300146000e6,
  0x384c010eb00eab000e6208ed008ec000000304c0b02d3082d00c2b000c6208ed008ec00045098ed008ec0002009ced098ed188ed008ec0002009ced188ed008ec0002009ced098ed188ed008ec00000,
  0x286c0284c000a6008ec0002009ced188ed008ec060500146a00e6a00c6a00146000e6000c60006600045208ed008ec00140208ed008ec0004500126208ed008ec0130b012ab00000038cc0386c,
  0x208ed008ec0004500126208ed008ec012ab00000030cc0306c0304c00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec00040008ec010ab001060002009ced098ed188ed008ec,
  0x184cd018cd018cc00000184cd018cd018cc030500144b0a0ad020ac0001300013000e6000c6000660001300146000e6000c6000660001300146000e60006600013000000001300025208ed008ec00140,
  0xc6a00a6a00106000e6000c6000a600066188cd008cc000450106a00e6a00c6a000e6000c600066098cd188cd008cc0002009ccd188cd008cc00045018cc00140018cc00045018cc00045018cc00000,
  0x142b00146018ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac030500148b0108c0001300013000130001300013000000001300045098cd008cc00140008cc0004500e6a,
  0x146098ad008ac0004500e6a00c6a00a6a00106000e6000c6000a600066188ad008ac000450106a00e6a00c6a000e6000c600066098ad188ad008ac0002009cad188ad008ac00045018ac000455080d,
  0x1300013000130001300013000130000000c701206d0206c00012000003946d3146d2946d2146d1206d0206c00012000130001300013000130001300013000000001300045098ad008ac000455080d,
  0xe6a00c6a000e6000c60006600020214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000084700108c000001048d0108d0108c000001048d0108d0108c,
  0xe6000c60006600013000e6000c60006600013000e6000660001300000084700a0ad020ac000130001300013000130001300000044700001300045120ad210ad00045014ab120ad210ad010ac0146a,
  0x10ea010ca00166001060150b010ab00106120cd010cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc010ab0146a0106a00e6a000e60006600020214cd120cd010cc0001300013,
  0x20214cd120cd010cc0001300013000e6000c6000a60006600013000e6000c600066000130000008470001460a0ad020ac00013000c0590cd490cd390cd310cd5880d4880d3880d3080d0170a0130a,
  0xc6000660001300000084700108c00013000130004500106120cd010cc0150b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0150b0106a00e6a00c6a000e6000c600066,
  0x10ac00e6a00c6a00a6a000e6000c6000a60006600045014ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6000c6000a60006600013000e6,
  0x5948d5148d0148d1008d0008c0883038c2d30c2d28c2d0162a0142a0122a0016600146000260001800a2a0a208000a6000310001208410000130001300045120ad210ad0152b000450150b00106120ad,
  0x8cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac090300130b1008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c00000,
  0x98cd188cd008cc000010016600146000e6000c65808d5008d3880d3080d0170a0150a010ea010ca001660014600106188cd008cc00025188cd008cc000000286c0284c000a6008cc0002009ccd188cd,
  0xc6048ec00020048ec00020048ec00025000c6048ec00020048ec0063000126208cd008cc000000306c0304c012cb010cb00cab000c6208cd008cc000000286c0284c000a6208cd008cc0002018ccd,
  0x284c012ab010ab000a6210ad010ac00020124ad494ad210ad010ac000005808d2d44d0544c3880d3080d0170a014ea010ea014ca010ca0016600146001060152b0150b014ab00146208cd008cc00025,
  0x100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac018300130b001060108c000000286c0284c012ab000a62108d0108c000201248d4948d2108d0108c000000286c,
  0x10cb188cd008cc000004286d0286c4284d0284c000a6008cc0002009ccd188cd008cc06050012ab010ab584ad504ad180ad000ac0000001cad584ad504ad180ad000ac00000584ad504ad104ad010ad,
  0xc6208cd008cc000004286d0286c4284d0284c000a6208cd008cc0002018ccd098cd188cd008cc00001000e6000c63908d3108d3880d3080d0170a0150a010ea010ca001660014600106188cd00025,
  0x150b014ab00146208cd008cc00025000c6448ed048ec00020048ec00020448ed048ec00025000c6448ed048ec00020048ec0063000126208cd008cc000004306d0306c4304d0304c012cb010cb00cab,
  0x24500188c000001848d0188d0188c000001848d0188d0188c00013000130001300013000130001300000014501206d0206c00012000130002000000388cd308cd2d44d0544c014ea014ca001460152b,
  0x1300045098ad188ad00045012ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000,
  0xa60004600045012ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c,
  0x130000004450098ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad0152b000450130b00106188ad008ac00e4a00c4a00a4a000e6000c6,
  0x12ab00126208cd008cc0104a00e4a00c4a000e6000c60004600025010cb208cd008cc012ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046,
  0x10ca0016600106010ab208cd008cc0130b0124a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000106188ad008ac00013000450130b,
  0x108d0108c0887000012084100001300013000130004500126208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5880d5080d3880d3080d0170a0150a010ea,
  0x104cd010cd100cd000cc00000104cd010cd100cd00000104cd010cd000cc08830010ab0a0ad020ac0146a00e6a00c6a00146000e6000c6000660c0700108c000001048d0108d0108c000001048d,
  0x8ec0605000106000000306c0304c010cb00cab000c6210cd010cc00000210cd0286c0284c000a60001300025100cd000cc000450150b014ab0148b00146100cd000cc000450130b012ab100cd000cc,
  0x146001060130b0190c000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c050500002009ced098ed188ed008ec000004286d0286c4284d0284c000a6008ec0002009ced188ed,
  0x152b0170a0130a010ea010ca0016600106250ad520ad0150b0148b0142b001460190c000c0000a6588ed510cd390cd310cd5908d2c44d0444c5880d5080d3880d3080d0170a0150a010ea010ca00166,
  0x150a010ea010ca001660014600126001062090d0090c0130b012ab000000306c4304d0304c010cb00cab000c62090d0090c000250190c000c0588ed490cd390cd310cd5908d5880d4880d3880d3080d,
  0xcab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec000252090d0090c001402090d0090c000c0000a6588ed510cd390cd310cd5908d2c44d0444c5880d5080d3880d3080d0170a,
  0x166001061508d5108d0144b00146210cd010cc000450130b012ab00126210cd010cc00025208ed008ec00140208ed008ec0004500126208ed008ec0130b012ab000004306d0306c4304d0304c010cb,
  0x106008cc000450146a00e6a00c6a00146000e6000c600066098cd188cd008cc0002009ccd188cd008cc060500a0ad0130b0001300001000e6000c65908d5880d4880d3880d3080d0130a010ea010ca,
  0x444c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106010ab208ed008ec00045018ec000450142b018ec0004500126018ec00000184ed018ed018ec00000184ed018ed018ec05050,
  0xc6000a600066098cd188cd008cc00045208ed008ec0004500e6a00c6a00a6a000e6000c6000a6000660146b208ed008ec000010016600146000e6000c6000a6588cd508cd388cd308cd5908d2c44d,
  0x5080d3880d3080d0170a0150a010ea010ca001660014600106010ab00106018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd008cc00045098cd008cc0004500e6a00c6a00a6a000e6,
  0xe6a00a6a00146000e600066098ed188ed008ec0002009ced188ed008ec00045018ec000450142b018ec00045012ab00126018ec000010016600146000e6000c6000a6598ed5908d2c44d0444c5880d,
  0xe6000c6000a6588ed508ed388ed308ed5908d2c44d0444c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106010ab00106008ec000000286c0284c000a6012ab010ab00cab0146a,
  0x4500e6a00c6a00a6a000e6000c6000a6000660146b208cd008cc00045098ed008ec000000286c0284c000a6012ab010ab00e6a00c6a00a6a000e6000c600066098ed188ed008ec000010016600146,
  0xa0ad020ac0c0700001300013000e6000c6000a600066000130001300146000e6000c600066000130000000013000450144b0a0ad020ac00e6a00c6a00a6a000e6000c6000a60006600045208cd008cc,
  0x2009d0d0990d1890d0090c00025320ad0304c3080d00c8b000c60990d0090c000000286c0284c000a60090c0002009d0d1890d0090c06050010ab0146a0106a00e6a00146000e6000660847008270,
  0x10eb00eab000e62090d0090c000010162a0142a00e2a0e20800166000e6000260304c0b02d3082d00c2b000c62090d0090c000450990d0090c0002009d0d0990d1890d0090c0002009d0d1890d0090c,
  0x284c000a60090c0002009d0d1890d0090c060500146a00e6a00c6a00146000e6000c600066000452090d0090c001402090d0090c00045001262090d0090c0130b012ab00000038ec038cc0386c0384c,
  0x1262090d0090c012ab00000030ec030cc0306c0304c00cab000c62090d0090c000250990d0090c0002009d0d0990d1890d0090c000400090c010ab001060002009d0d0990d1890d0090c000000286c,
  0x306c0304c010cb00cab000c61010d0010c000000286c0284c000a61010d0010c000000150d1010d0010c02890010ab0106a00e6a00c6a000e6000c600066000252090d0090c001402090d0090c00045,
  0x10cb00cab000c60990d0190c000000286c0284c000a60190c0002018d0d0990d0190c000451010d0010c000455082d0142b001461010d0010c00020040ec040cc001061010d0010c00000030ec030cc,
  0xc6000660001300146000e6000c6000660001300146000e6000660000000013000450990d0190c000455108d0144b001460990d0190c00020040ec040cc001060190c00000030ec030cc0306c0304c,
  0x9ced098ed188ed008ec00000320ad0306c3080d00c8b000c6098ed008ec000000286c0284c000a6008ec0002009ced188ed008ec06050010ab0146a0106a00e6a00146000e6000660001300013000e6,
  0x130b012ab00000038cc0386c0384c010eb00eab000e6208ed008ec000000306c0b02d3082d00c2b000c6208ed008ec00045098ed008ec0002009ced098ed188ed008ec0002009ced188ed008ec00020,
  0x2009ced098ed188ed008ec000000286c0284c000a6008ec0002009ced188ed008ec060500146a00e6a00c6a00146000e6000c60006600045208ed008ec00140208ed008ec0004500126208ed008ec,
  0x1300025208ed008ec00140208ed008ec0004500126208ed008ec012ab00000030cc0306c0304c00cab000c6208ed008ec00025098ed008ec0002009ced098ed188ed008ec00040008ec010ab00106,
  0x45018cc00045018cc00000184cd018cd018cc00000184cd018cd018cc030500144b0a0ad020ac0001300013000e6000c6000660001300146000e6000c6000660001300146000e6000660001300000,
  0x8cc00140008cc0004500e6a00c6a00a6a00106000e6000c6000a600066188cd008cc000450106a00e6a00c6a000e6000c600066098cd188cd008cc0002009ccd188cd008cc00045018cc00140018cc,
  0x8ac00045018ac000455080d0142b00146018ac00045018ac00045018ac00000184ad018ad018ac00000184ad018ad018ac030500148b0108c0001300013000130001300013000000001300045098cd,
  0x45098ad008ac000455080d00146098ad008ac0004500e6a00c6a00a6a00106000e6000c6000a600066188ad008ac000450106a00e6a00c6a000e6000c600066098ad188ad008ac0002009cad188ad,
  0xc7000012006101204d0204c000003944d3144d2944d2144d1204d0204c00013000003946d3146d2946d2146d1206d0206c0001200013000130001300013000130001300013000130000000013,
  0x214ad120ad010ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000084700108c000001048d0108d0108c000001048d0108d0108c000130001300013000130001300013,
  0x6600013000e6000660001300000084700a0ad020ac000130001300013000130001300000044700001300045120ad210ad00045014ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020,
  0x106120cd010cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc010ab0146a0106a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c6,
  0xe6000c6000a60006600013000e6000c600066000130000008470001460a0ad020ac00013000c0590cd490cd390cd310cd5880d4880d3880d3080d0170a0130a010ea010ca00166001060150b010ab,
  0x13000130004500106120cd010cc0150b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0150b0106a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013,
  0xa60006600045014ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6000c6000a60006600013000e6000c6000660001300000084700108c,
  0x1848d0188d0188c000001848d0188d0188c000130001300013000130001300013000000145000012000130001300045120ad210ad0152b000450150b00106120ad010ac00e6a00c6a00a6a000e6000c6,
  0x188ad00045012ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c00000,
  0x12ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c0001300045098ad,
  0x98ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad0152b000450130b00106188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045,
  0x8cc0104a00e4a00c4a000e6000c60004600025010cb208cd008cc012ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004450,
  0x10ab208cd008cc0130b0124a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000106188ad008ac00013000450130b012ab00126208cd,
  0x12000130001300013000130004500126208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5880d5080d3880d3080d0170a0150a010ea010ca0016600106,
  0x10ac0001300013000e6000c6000a6000660001300013000e6000c6000660001300000082700108c000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000a70,
  0xe6000660001300000082700a0ad020ac000130001300013000130001300000042700001300045120ad210ad00045014ab120ad210ad010ac0146a00e6a00c6a000e6000c60006600020214ad120ad,
  0x10cc0146a00e6a00c6a000e6000c60006600025014cb120cd210cd010cc010ab0146a0106a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c60006600013,
  0xa60006600013000e6000c600066000130000008270001460a0ad020ac00013000c0590cd490cd390cd310cd5880d4880d3880d3080d0170a0130a010ea010ca00166001060150b010ab00106120cd,
  0x4500106120cd010cc0150b00e6a00c6a00a6a000e6000c6000a60006600045014ab120cd210cd010cc0150b0106a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013000e6000c6,
  0x45014ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6000c6000a60006600013000e6000c6000660001300000082700108c0001300013,
  0x188c000001848d0188d0188c000130001300013000130001300013000000125000012000130001300045120ad210ad0152b000450150b00106120ad010ac00e6a00c6a00a6a000e6000c6000a600066,
  0x12ab098ad188ad008ac0124a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000022500188c000001848d0188d,
  0x188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c6000460001300000022500188c0001300045098ad188ad00045,
  0x8ac0002009cad188ad008ac000130001300013000130001300000022500001300045098ad188ad0152b000450130b00106188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045012ab098ad,
  0xe4a00c4a000e6000c60004600025010cb208cd008cc012ab0124a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e600046000130000004250098ad188ad,
  0x8cc0130b0124a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000425000106188ad008ac00013000450130b012ab00126208cd008cc0104a,
  0x1300013000130004500126208cd008cc0130b00e4a00c4a00a4a000e6000c6000a600046000c0588ad508ad388ad308ad5880d5080d3880d3080d0170a0150a010ea010ca0016600106010ab208cd,
  0x13
]
private def s19 : State := State.mk 5 19356983674581838899597554 16735088302197631880325023534434471038267149 2437445258779921684031475 25821255692 606428013 49085307757 592601653367923556451 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w19 : List Nat := [
  0x10cc0487000000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x286c0284c010ab000a6120ed210ed010ec00020214ed120ed390ed310ed290ed010ec00025020ec0004500126020ec0130b0002020ced0a0ed020ec0c07000000104cd010cd010cc00000104cd010cd,
  0x208ad0130b000000286c0284c010ab000a6208ad008ac000250150b018ac00025020cc0004500126020cc0130b0002020ccd0a0cd020cc00025010cc000450130b010cc00025120ed210ed010ec00000,
  0xa0ed020ec0c070000450130b00106010cc00000104cd010cd010cc00000104cd010cd010cc08870018ac00000184ad018ad018ac00000184ad018ad018ac050501888d000250150b208ad008ac00045,
  0x290cd010cc00025010cc00025120ed210ed010ec000450130b00106010ec000000286c0284c012ab010ab000a6120ed210ed010ec00020214ed120ed390ed310ed290ed010ec00025020ec0002020ced,
  0x286c0284c012ab000a6208ad008ac000450152b018ac00025120cd210cd010cc000450130b00106010cc000000286c0284c012ab010ab000a6120cd210cd010cc00020214cd120cd390cd310cd,
  0x286c0284c012ab000a6120ad210ad010ac00020214ad120ad390ad310ad290ad010ac00045020ac0002020cad0a0ad020ac0c0702088d000000286c0284c000a62088d0088c0001300025208ad008ac,
  0x1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c08830001260122a00026000452088d0088c00045120ad210ad010ac0004500106120ad010ac0130b00000,
  0x170a0150a010ca010aa001660014600106448ad00106188cd008cc000e0188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050000e6048ac00020048ac00020048ac082300130b,
  0x180ed000ec09030208cd000e0208cd008cc000002c8ad4a8ad4a86d0286c0284c012ab010ab000a6208cd008cc000130002018ccd098cd188cd000010016600146000c6000a65808d5008d5880d5080d,
  0x20048ec0003208430012eb010eb180cd000cc0000001ccd180cd000cc09030048ac000250152b208cd008cc00025210ed010ec00020124ed314ed294ed210ed010ec00025180ed000ec0000001ced,
  0x10ac00025210cd010cc000003c8ad4b86d0386c0384c012eb010eb000e6210cd010cc00020124cd314cd294cd210cd010cc00025180cd000cc0003300020124ed314ed294ed210ed010ec0003200033,
  0xe6048ec00020048ec00020048ec0063000000104cd010cd010cc00000104cd010cd010cc08870210ad010ac000004b86d0386c0384c012eb010eb000e6210ad010ac00020124ad314ad294ad210ad,
  0x284c012ab010ab000a6120cd210cd010cc00025010cc00000390ad310ad290ad0544c014ea014ca014aa001460150b00146010cc0152b00025048ec00025000e6048ec00020048ec00025048ec00025,
  0x8ac0130b00025012eb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c00025120cd210cd010cc000450010600025012eb120cd210cd010cc000004a86d0286c,
  0x106048cc00025000e6048cc00020048cc00020048cc00630208ad00025012eb208ad008ac000004a86d0286c0284c012ab000a6208ad008ac00013000130002018cad098ad188ad0004500106188ad,
  0x130b0104b00106048cc00025000e6048cc00020048cc00020048cc006300152b208ad008ac00025048cc000450130b0104b00106048cc00025000e6048cc00020048cc00025048cc000450130b0104b,
  0x4b86d0386c0384c012eb000e62108d0108c000201248d3148d2948d2108d0108c000250172b208ad008ac00025048cc000450130b0104b00106048cc00025000e6048cc00020048cc00025048cc00045,
  0x10ca010aa001660014600106188cd000e0188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050000e6448ad048ac00020048ac00020448ad048ac00a30001060108c0130b00000,
  0x1830208cd000e0208cd008cc000002c8ad4a8ad4a86d4286d0286c4284d0284c012ab010ab000a6208cd008cc000130002018ccd098cd188cd000a05908d5108d3108d2908d5880d5080d0170a0150a,
  0x48ac00100000c6000a6548ad014ea014ca014aa0146a001460152b0150b208cd008cc00025180ed000ec0000001ced180ed000ec00025100ed000ec00000104ed010ed000ec00000014ed100ed000ec,
  0x320003300020048ec0003200c30012eb010eb180cd000cc0000001ccd180cd000cc00025100cd000cc00000104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc01830448ad,
  0x98cd188cd008cc0002009ccd188cd008cc06050100ad000ac00000104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac00025180cd000cc000330003300000014ed100ed000ec,
  0x208cd00025012eb010eb208cd008cc000004a86d4286d0286c4284d0284c012ab010ab000a6208cd008cc00013000130002018ccd098cd188cd00045188cd00025012eb010eb188cd008cc0002018ccd,
  0xa6388cd014ca014aa0146a001460152b0150b208cd008cc00025448ed048ec00025000e6448ed048ec00020048ec00025448ed048ec00025000e6448ed048ec00020048ec00020448ed048ec00630,
  0x10016600106000e6000c6000a6388cd016ca016aa0166a001660172b0170b208cd008cc000003148d2948d5908d3908d0446c0444c5880d0170a010ea014ca014aa001660014600106000e6000c6,
  0x284c012ab000a6208ad008ac00013000130002018cad098ad188ad0004500106188ad008ac0130b00025012eb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060502108d0108c,
  0x104b00106048cc00025000e6048cc00020048cc00025048cc000454108d0130b0104b00106048cc00025000e6048cc00020048cc00020048cc00630208ad00025012eb208ad008ac000004a86d0286c,
  0x100000e6000c6000a6388ad3908d3108d2908d014ca014aa0146a001464108d0130b0104b00106048cc00025000e6048cc00020048cc00020048cc006300152b008ac00025048cc000454108d0130b,
  0x14600026000250172b208ad008ac00025048cc00100000e6000c6000a6388ad3908d3108d2908d014ca014aa0146a001464108d0130b0104b00106048cc00025000e6048cc00020048cc00025048cc,
  0x5048d1048d0108d1008d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a0011100c8a000c6000000286c3ac4d32c4d0284c000a60009100a4a000a6000510142a,
  0x5a02d5202d0172a0152a001660014600126012eb188ad008ac0002040cad18cad098ad188ad008ac0002041cad09cad188ad008ac060500130b012cb012ab001260008c000005148d0148d1008d0008c,
  0x208ad008ac000200a4ad208ad008ac0001300013000010016600146000e6388ad5808d5008d5a02d5202d3a02d0172a0152a012ea001660014600126188ad000005808d5008d3cc6d34c6d2cc6d04c6c,
  0x388ad5808d5008d34c6d2cc6d04c6c5a02d5202d3a02d0172a0152a012ea001660014600126208ad000005808d5008d3cc6d34c6d2cc6d04c6c5a02d5202d0172a0152a001660014600126012eb010eb,
  0x1008d0008c000005008d34c6d2cc6d04c6c5202d3a02d0152a012ea00146001260172b208ad008ac000005808d34c6d2cc6d04c6c5a02d3a02d0172a012ea00166001260152b208ad008ac00000588ad,
  0x3a02d0172a0152a012ea00146001260130b012cb012ab00126180ad000ac000003c44d3444d2c44d0444c010cb010ab00106180ad000ac00025504ad180ad000ac0000001cad504ad180ad000ac09030,
  0x3c44d3444d2c44d0444c010cb010ab00106514ad010ac000000386c4384d2b84d0384c010eb00ecb00eab000e6210ad010ac00020124ad514ad210ad010ac0016000146000e6580ad500ad5a02d5202d,
  0x188ad008ac060502108d0108c000003c44d3444d2c44d0444c010cb010ab001065148d0108c000000386c4384d2b84d0384c010eb00ecb00eab000e62108d0108c000201248d5148d2108d0108c00000,
  0x208ad0130b000010130b012eb010eb0148a0128a0014600086208ad008ac000200a4ad208ad008ac000130001300025188ad00025188ad008ac0002040cad18cad098ad188ad008ac0002041cad09cad,
  0xac03090010eb0208c0002020c8d0a08d0208c0002020c8d0a08d0208c0c0700106a00025008ac000010130b0128a00e8a0e808000e600086208ad008ac000250148a00e8a0e80800146000e600086,
  0x98ad018ac00025180ad000ac00025180ad000ac00045180ad000ac0000001cad180ad000ac00000184ad018ad000ac00000184ad018ad180ad000ac0000001cad180ad000ac00000184ad018ad500ad,
  0x13001200130b012eb012cb012ab00126018ac000003c46d3446d2c46d0446c010cb010ab00106018ac000004386d0386c2b84d0384c00ecb00eab000e6018ac0002018cad098ad018ac0002018cad,
  0x8ac0002009cad188ad008ac060500208c0002020c8d0a08d0208c000010016600146000e65a08d3a08d5a02d5202d3a02d0172a0152a012ea0016600146001260130b012cb012ab001260208c00013,
  0x4148d2148d1208d5108d0108c00025208ad008ac00025208ad00025208ad008ac000200a4ad208ad008ac000130001300025188ad0002009cad188ad008ac00025188ad008ac0002018cad098ad188ad,
  0xc6000000286c3ac4d32c4d0284c010aa000a6000451208d2108d0108c000451208d2108d0108c000451208d2108d0108c000404248d1248d1208d2108d0108c000404148d2148d1208d0108c00020,
  0xe60208c0002020c8d0a08d0208c0002020c8d0a08d0208c0c07000e8a0e808000e600100001000010001304010ea4202d5880d4880d3880d001660014600106000e6000000306c2b04d0304c010ca,
  0x106188ad008ac0130b000000386c2b84d0384c012eb00eab000e6188ad008ac0002018cad098ad188ad008ac0002009cad388ad188ad008ac06050012ab001260208c000000386c2b84d0384c00eab,
  0x104ed510ed010ed010ec088700130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050000e0000c6388ad5880d0170a0150a010ea010ca001660014600106010ab,
  0x10ec00120000e6000c6590ed510ed598cd518cd5880d0170a0150a010ea010ca001660014600106010ab00106010ec00000104ed010ed010ec00000104ed010ed010ec00000104ed010ed010ec00000,
  0x306c2b04d0304c012cb010cb00cab000c6120ed010ec00040214ed120ed010ec00020214ed120ed510ed310ed010ec00025010ec000c0388ad5a08d5a02d3202d0172a012ea012ca00166001260152b,
  0x1263242d0152b0168a0016600086120ed210ed010ec000c0590ed510ed310ed598cd518cd5880d0170a0150a010ea010ca001660014600106010ab00106010ec00040124ed120ed210ed010ec00000,
  0x4202d3202d0172a0130a014eb012ca0016600126000e64d0ed050ec000204d0ed3d0ed050ec00020050ec006300152b014ab00146018cc000253242d0148a0014600086120ed210ed010ec0000100166,
  0xe64d0ed050ec000204d0ed3d0ed050ec00001001264d0ed050ec000c0388ad5a08d5a02d3202d0172a0150b012ea012ca0104b0016600126001064d0ed050ec00000408ad5a08d5386d0386c5a02d,
  0x1264d0ed050ec000c0388ad5a08d5a02d3202d0172a0150b012ea012ca0104b0016600126001064d0ed050ec00000408ad5a08d2b84d0384c5a02d4202d3202d0172a0130a014eb012ca0016600126,
  0x253242d0172b0148a0014600086208cd008cc000253242d0152b0168a0016600086208cd008cc000200a4cd208cd008cc000000306c2b04d0304c012cb00cab000c6008cc000250172b018cc00001,
  0xa08d0208c000253242d0172b0148a0014600086208ad008ac000253242d0152b0168a0016600086208ad008ac000200a4ad208ad008ac000000306c2b04d0304c012cb00cab000c6008ac0001300013,
  0x4870010ab001061208d0108c000401248d1208d2108d0108c000000306c2b04d0304c00cab000c61208d0108c000402148d1208d0108c000202148d1208d5108d3108d0108c000250208c0002020c8d,
  0x10ac000c05908d5108d3108d5880d0170a0150a010ea010ca0016600146001060130b010ac00000104ad010ad010ac00000104ad010ad010ac00000104ad010ad010ac00000104ad510ad010ad010ac,
  0x20ac0130b000000386c2b84d0384c010eb00eab000e6020ac0002020cad0a0ad020ac0002020cad0a0ad020ac00025010ac000c05908d3108d5880d4880d0170a0130a010ea010ca00166001060150b,
  0x1208d2108d0108c000253242d0168a0128a00166000861208d2108d0108c00025020ac0002020cad0a0ad020ac000c05908d5108d3108d5880d0170a0150a010ea010ca012ab00166001460012600106,
  0x10ab001061888d0088c000251888d0088c0002018c8d0988d1888d0088c0002009c8d4888d1888d0088c060503a42d3242d0168a0148a0128a001660014600086000253242d0148a0128a0014600086,
  0x44500130b018ac00000184ad018ad018ac00000184ad018ad018ac00000184ad598ad518ad018ad018ac050501888d012ab00126000c03888d3880d0170a0150a010ea010ca0016600146001060130b,
  0x200a4cd208cd008cc000200a4cd208cd008cc00001001660014600126012eb010eb008cc000000306c2b04d0304c012cb010cb00cab000c6008cc00025000250002500025000c6000402cccd04ccc,
  0x88c0001300013000200a4ad208ad008ac000200a4ad208ad008ac00025012eb008ac000000306c2b04d0304c012cb00cab000c6008ac000250172b016ab00166018ac000250152b014ab00146018ac,
  0x88c0002039c8d09c8d1888d0088c0605000e4a000e60008000080000200a48d2088d0088c000200a48d2088d0088c000200a48d2088d00025012eb0088c000000306c2b04d0304c012cb00cab000c6,
  0x5b84d5384d0384c010eb000e6504cd180cd000cc0000001ccd504cd180cd000cc0004500045000450143004450001061888d0088c0164a0144a144280016600146000460002038c8d18c8d0988d1888d,
  0x294ed210ed010ec00000038ac0386c33c4d2bc4d5b84d5384d0384c010eb000e6314ed294ed210ed010ec00020124ed314ed294ed210ed010ec0004500045000450843000000038ac0386c33c4d2bc4d,
  0x286c5a84d5284d3a84d0284c010ab000a658cad38cad208ad008ac000450004500000058ac3dc4d35c4d2dc4d05c4c0170b00166180cd000cc000450130b00126180cd000cc000250170b314ed,
  0x144a1442800166001460004600000184cd018cd018cc00000184cd018cd018cc0505000126000000386c33c4d2bc4d0384c012eb000e6020ac0002020cad0a0ad020ac0c0701888d00045208ad0130b,
  0x10ec000250172b010ec000003d44d3544d2d44d0544c0152b0150b00146010ec0004500106010ec00000104ed010ed010ec00000104ed010ed010ec00000104ed010ed010ec088700130b018cc0164a,
  0x120ed210ed010ec00040214ed120ed210ed010ec0004500106010ec00040214ed120ed210ed010ec000000286c5a84d5284d3a84d0284c012ab010ab000a6210ed010ec00020214ed120ed310ed290ed,
  0x100166001264d0ed050ec00020050ec0106b00106000010016600126000e64d0ed050ec000204d0ed050ec00020050ec006300152b0150b00146018cc0130b0164a0104a001660004600040214ed,
  0x8cc000250172b018cc0130b0144a0104a1442800146000460000100166001264d0ed050ec00000050ec3c44d3444d2c44d0444c0106b00106000010016600126000e64d0ed050ec000204d0ed050ec,
  0x20cad0a0ad020ac000250172b208cd008cc0130b0144a0104a144280014600046000250152b58ccd38ccd208cd008cc0130b0164a0104a0016600046000000286c3a84d0284c012ab000a638ccd208cd,
  0x164a0144a1442800166001460010600046120ad010ac00040214ad120ad210ad010ac000000286c3a84d0284c012ab000a6210ad010ac00020214ad120ad510ad310ad290ad010ac00045020ac00020,
  0x286c3a84d0284c000a638c8d2088d0088c000130014600046000130016600046000250144a0104a144280014600046120ad210ad010ac000250164a0104a0016600046120ad210ad010ac000450130b,
  0x12ab000a6210ad010ac00020214ad120ad510ad310ad290ad010ac00045020ac0002020cad0a0ad020ac000000386c33c4d2bc4d0384c012eb000e6020ac0002020cad0a0ad020ac0c0702088d00000,
  0x120ad210ad010ac000250130b0164a0104a0016600046120ad210ad010ac000450164a0144a1442800166001460010600046120ad010ac0130b00040214ad120ad210ad010ac000000286c3a84d0284c,
  0x88300164a0144a0104a14428001660014600046000252088d0088c0144a0104a1442800146000460002558c8d38c8d2088d0088c0164a0104a0016600046000250130b0144a0104a144280014600046,
  0x180ad000ac00025012eb504ad180ad000ac0000001cad504ad180ad000ac090300130b001260008c000000148d1008d0008c000001048d0108d0008c000001048d0108d0008c000000148d1008d0008c,
  0x386c5b84d5384d4384d0384c012eb010eb000e6210ad010ac00020124ad314ad294ad210ad010ac000003dc4d35c4d2dc4d05c4c0172b0170b00166180ad000ac000003c44d3444d2c44d0444c00106,
  0x384c010eb000e62108d0108c000201248d3148d2948d2108d0108c000000148d1008d0008c000250172b314ad294ad210ad010ac000003c44d3444d2c44d0444c00106314ad294ad010ac000004b86d,
  0x4000040000253148d2948d2108d0108c000003c44d3444d2c44d0444c001063148d2948d0108c000000386c5b84d5384d4384d
]
private def s20 : State := State.mk 5 10891694197461620010112736668036764946674 16735088302846669026336947948634655963328269 7310927469101395544565747 25821255692 10270104429 49085307757 592601653367923556451 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 6), (0, 2, 0), (0, 3, 1)]
private def w20 : List Nat := [
  0x504ad180ad000ac0000001cad584ad504ad180ad000ac090301008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c08830,
  0x104ed010ed010ec00000104ed010ed00000104ed010ed010ec08870000cc00025100cd000cc000000306c0304c000c6100cd000cc000000286c0284c010ab00cab000a6100cd000cc01890010cb584ad,
  0x120ed210ed010ec00000120ed210ed0306c0304c012cb000c6000000286c0284c012ab010ab00cab000a6120ed210ed010ec00020214ed120ed590ed510ed290ed010ec000250150b014cb010ec00000,
  0x1ccd180cd000cc000250150b014cb00146100cd000cc00025120ed210ed010ec000a0590ed510ed390ed290ed5808d5008d3880d0170a0150a010ea010aa0016600146001060130b0010600025,
  0x286c0284c012ab010ab000a6100cd000cc018900130b00126180ad000ac00025180cd000cc00045180cd000cc0004500106180cd000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc,
  0x290ed010ec000a0580cd580ad5a02d3a02d3202d2a02d0172a012ea012ca012aa00166001260152b0150b010ec00000104ed010ed010ec00000104ed010ed010ec0887000045012cb100cd000cc00000,
  0x500cd580ad500ad5a02d5202d3a02d2a02d0172a0152a012ea012aa001660014600126012cb120ed210ed010ec000000286c0284c012ab010ab000a6120ed210ed010ec00020214ed120ed590ed510ed,
  0x18cd180cd000cc0000001ccd180cd000cc000450152b100cd000cc000a0580cd580ad5a02d3a02d3202d2a02d0172a012ea012ca012aa00166001260152b120ed210ed010ec0004500106000a0580cd,
  0x9030001260008c000000306c0304c010cb000c6210ad010ac00020124ad594ad514ad294ad210ad010ac000450152b180cd000cc0004500106180cd000cc00000184cd018cd180cd000cc00000184cd,
  0x10cb00025012eb188cd008cc000004b06d0306c0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac,
  0x450130b018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050188cd00001000e6000a6388cd3880d0170a0150a010ea010aa001660014600106188cd008cc0130b,
  0x208cd008cc00013000250152b014cb00146208ed008ec00025012eb208ed008ec000000306c0304c000c6208ed008ec000000286c0284c012ab00cab000a6208ed008ec000250152b014cb00146018ec,
  0x184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd00025012eb208cd008cc000004b06d0306c0304c000c6208cd008cc000004a86d0286c0284c012ab00cab000a6,
  0x106188ed008ec0130b010cb00025012eb188ed008ec000004b06d0306c0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec000250152b014cb00146018ec000450130b018ec,
  0x286c0284c012ab010ab000a6100cd000cc018900130b180ad000ac000250152b014cb00146208cd008cc0001300001001660014600126000e6000a6388ed3880d0170a0150a010ea010aa0016600146,
  0xa6580cd580ad3880d3080d0170a010ea010ca010aa00166001060152b0150b010ec00000104ed010ed010ec00000104ed010ed010ec0487000106100cd000cc00045012cb100cd000cc000004a86d,
  0x20ced0a0ed020ec00045000010016600146000e6000a6580cd500cd580ad500ad3880d0170a0150a010ea010aa001660014600106012cb010cb020ec0002020ced0a0ed020ec0000100166000e6000c6,
  0x20124ad594ad514ad294ad210ad010ac000450152b180cd000cc00045180cd00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc000450152b100cd000cc00020,
  0x286c4284d0284c012ab010ab000a61012d0012c01890000001050d0110d0110c000001050d0110d0110c0887000032012300143000106010ac0130b000004b06d0306c0304c012cb000c6210ad010ac,
  0x284c012ab010ab000a61014d0014c0289000033000001852d0192d1812d0012c0000001d2d1812d0012c000450152b0150b1012d0012c00045012cb010cb1012d0012c00000028ec4a8cd028cc4a86d,
  0x306c4304d0304c012cb010cb000c60194c0002018d4d0994d0194c0002018d4d0994d0194c000450152b0150b1014d0014c00045012cb010cb1014d0014c00000028ec4a8cd028cc4a86d0286c4284d,
  0x1216d2116d0116c00000028ec028cc4a86d0286c4284d0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d0216c0004500045012cb010cb0216c0002020d6d0a16d0216c0c070000004b06d,
  0x12ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c0000100166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb,
  0x150b0110c000450152b0150b1812d0012c000451812d00013000003994d3194d5812d54ced04cec5808d2cc6d04c6c2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa,
  0xa03892d3092d590ad390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001061892d00045012cb010cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c060500152b,
  0x10ab000a62094d0094c00020458ed058ec4d8cd058cc0172b0170b001660194c00020450ed050ec4d0cd050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c050501892d,
  0x14ca014aa001462094d0094c000203892d54ccd04ccc5808d5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb2094d0094c00000028ec4a8cd028cc4286d0286c4284d0284c014ab012ab,
  0x12ab010ab000a62092d0092c0001300013000203892d3092d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b2094d0094c000203894d3094d450ed050ec4d0cd050cc014ea,
  0x450ed050ec050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c030502092d00045012cb010cb2092d0092c00000028ec4a8cd028cc4a86d4286d0286c4284d0284c014ab,
  0x5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb1894d0094c0002018d4d0994d1894d0094c0002009d4d1894d0094c000204d8ed458ed058ec058cc0172b0170b001660194c000204d0ed,
  0x50cc014ea014ca014aa001462092d0092c0001300013000a03894d3094d590ad390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001061894d000003892d54ced04cec5808d34c6d04c6c,
  0x12cb010cb1210d2110d0110c00000028ec4a8cd028cc4a86d4286d0286c4284d0284c012ab010ab000a61210d2110d0110c000450172b0170b2092d0092c000203892d3092d4d0ed450ed050ec4d0cd,
  0xec000320003300025000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00025000a6012ab010ab00caa000a65910d5110d2910d0016600146000c6,
  0x4306d0306c4304d0304c000c6000004a8cd028cc4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c6000330002008270012cb010cb584ed504ed180ed,
  0x110d0110c000001050d0110d0110c000001050d0110d0110c08870000320123000001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4b06d,
  0x450152b0150b1012d0012c00033000004304d0304c012cb010cb00c6b000c61012d0012c00000028ec4a8cd428cd028cc4a86d0286c4284d0284c012ab010ab000a61012d0012c01890000001050d,
  0x25014eb012eb010eb0212c000004304d0304c2302d014cb012cb010cb00c8b00c4b000c60212c0002020d2d0a12d0212c0c0700152b0150b0110c0003300033000330003300033000330003300020,
  0x1014d0014c00045000003494d0494c044ec5808d0446c5a02d3880d0170a014ea010ea014ca014aa010aa00166001460012600106000c64d0cd450cd050cc150ad0144b0014600033000450004500a90,
  0x12ca012aa001260172b0170b1014d0014c000451014d00033000004304d0304c012cb010cb00c6b000c61014d0014c00000028ec4a8cd428cd028cc4286d0286c4284d0284c014ab012ab010ab000a6,
  0x2112d0112c00000028ec4a8cd428cd028cc4a86d4286d0286c4284d0284c014ab012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000a03a12d5cccd54ccd04ccc3a02d3202d2a02d012ea,
  0x284c012ab010ab000a61210d2110d0110c00001000e6000c6000a63912d3112d2912d001660172b0170b1212d2112d0112c00025012eb010eb1212d0112c000004304d0304c012cb010cb000c61212d,
  0x3910d3110d2910d001460152b0150b1210d2110d0110c00045012eb010eb1210d0110c000004304d0304c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4a86d4286d0286c4284d,
  0x180cd000cc0000001ccd584cd504cd180cd000cc000330000001ced584ed504ed180ed000ec000320003300033000010168a00c8a0c80800166000c600086000a6014aa012ab010ab000e6000c6000a6,
  0x9d2d1892d0092c0004500033000004304d0304c2302d00c8b000c6000450003302450000001050d0110d0110c000001050d0110d000001050d0110d0110c088700003200630012cb010cb584cd504cd,
  0x510ad390ad290ad3880d0170a0150a010ea010aa001660014600106000004384d0384c012eb010eb000e61892d0092c000004b06d0306c4304d0304c000c60092c0002018d2d0992d1892d0092c00020,
  0x4306d0306c4304d0304c000c600000028ec4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000250152b0150b014cb0110c00013000451892d000a03892d5910d5110d590ad,
  0x33000200827000032000330003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c000004384d0384c012eb010eb000e61210d0110c000001210d2110d4b06d,
  0x1210d2110d0110c00033000001210d2110d4b06d4306d0306c4304d0304c000c6000004a8ed028ec4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c6,
  0x514ad014ad100ad000ac01830001060108c000000306c0304c000c62108d0108c000201248d5948d5148d2948d2108d0108c0003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b,
  0x12c01890000001050d0110d0110c000001050d0110d0110c088700003201230014300130b00126000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad,
  0x33000001852d0192d1812d0012c0000001d2d1812d0012c000450152b0150b1012d0012c00045012cb010cb1012d0012c00000028ec4a8cd028cc4a86d0286c4284d0284c012ab010ab000a61012d,
  0x2018d4d0994d0194c0002018d4d0994d0194c000450152b0150b1014d0014c00045012cb010cb1014d0014c00000028ec4a8cd028cc4a86d0286c4284d0284c012ab010ab000a61014d0014c02890,
  0x286c4284d0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d0216c0004500045012cb010cb0216c0002020d6d0a16d0216c0c070000004b06d0306c4304d0304c012cb010cb000c60194c,
  0x2916d001460152b0150b1216d2116d0116c0000100166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec028cc4a86d,
  0x451812d00013000003994d3194d5812d54ced04cec580ad2cc6d04c6c2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d,
  0x3880d3080d0170a010ea010ca010aa00166001061892d00045012cb010cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c060500152b0150b0110c000450152b0150b1812d0012c,
  0x4d8cd058cc0172b0170b001660194c00020450ed050ec4d0cd050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c050501892d000a03892d3092d5908d3908d3108d2908d,
  0x54ccd04ccc580ad5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb2094d0094c00000028ec4a8cd028cc4286d0286c4284d0284c014ab012ab010ab000a62094d0094c00020458ed058ec,
  0x203892d3092d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b2094d0094c000203894d3094d450ed050ec4d0cd050cc014ea014ca014aa001462094d0094c000203892d,
  0x1854d0194d0194c000001854d0194d0194c030502092d00045012cb010cb2092d0092c00000028ec4a8cd028cc4a86d4286d0286c4284d0284c014ab012ab010ab000a62092d0092c0001300013,
  0x126012cb010cb1894d0094c0002018d4d0994d1894d0094c0002009d4d1894d0094c000204d8ed458ed058ec058cc0172b0170b001660194c000204d0ed450ed050ec050cc001460194c0004500033,
  0x1300013000a03894d3094d5908d3908d3108d2908d3880d3080d0170a010ea010ca010aa00166001061894d000003892d54ced04cec580ad34c6d04c6c5a02d3a02d2a02d0172a012ea012aa00166,
  0x4a8cd028cc4a86d4286d0286c4284d0284c012ab010ab000a61210d2110d0110c000450172b0170b2092d0092c000203892d3092d4d0ed450ed050ec4d0cd050cc014ea014ca014aa001462092d0092c,
  0x10ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00025000a6012ab010ab00caa000a65910d5110d2910d0016600146000c6012cb010cb1210d2110d0110c00000028ec,
  0x28cc4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c6000330002008270012cb010cb584ed504ed180ed000ec000320003300025000a6014aa012ab,
  0x1050d0110d0110c08870000320123000001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4b06d4306d0306c4304d0304c000c6000004a8cd,
  0x4304d0304c012cb010cb00c6b000c61012d0012c00000028ec4a8cd428cd028cc4a86d0286c4284d0284c012ab010ab000a61012d0012c01890000001050d0110d0110c000001050d0110d0110c00000,
  0x304c2302d014cb012cb010cb00c8b00c4b000c60212c0002020d2d0a12d0212c0c0700152b0150b0110c0003300033000330003300033000330003300020000450152b0150b1012d0012c0003300000,
  0x580ad0446c5a02d3880d0170a014ea010ea014ca014aa010aa00166001460012600106000c64d0cd450cd050cc1508d0144b0014600033000450004500a9000025014eb012eb010eb0212c000004304d,
  0x451014d00033000004304d0304c012cb010cb00c6b000c61014d0014c00000028ec4a8cd428cd028cc4286d0286c4284d0284c014ab012ab010ab000a61014d0014c00045000003494d0494c044ec,
  0x4a86d4286d0286c4284d0284c014ab012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000a03a12d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b1014d0014c,
  0x1000e6000c6000a63912d3112d2912d001660172b0170b1212d2112d0112c00025012eb010eb1212d0112c000004304d0304c012cb010cb000c61212d2112d0112c00000028ec4a8cd428cd028cc,
  0x2110d0110c00045012eb010eb1210d0110c000004304d0304c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4a86d4286d0286c4284d0284c012ab010ab000a61210d2110d0110c,
  0xcc000330000001ced584ed504ed180ed000ec000320003300033000010168a00c8a0c80800166000c600086000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d,
  0x304c2302d00c8b000c6000450003302450000001050d0110d0110c000001050d0110d000001050d0110d0110c088700003200630012cb010cb584cd504cd180cd000cc0000001ccd584cd504cd180cd,
  0x10aa001660014600106000004384d0384c012eb010eb000e61892d0092c000004b06d0306c4304d0304c000c60092c0002018d2d0992d1892d0092c0002009d2d1892d0092c0004500033000004304d,
  0x4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000250152b0150b014cb0110c00013000451892d000a03892d5910d5110d5908d5108d3908d2908d3880d0170a0150a010ea,
  0xe6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c000004384d0384c012eb010eb000e61210d0110c000001210d2110d4b06d4306d0306c4304d0304c000c600000028ec,
  0x4b06d4306d0306c4304d0304c000c6000004a8ed028ec4a86d4286d0286c4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c600033000200827000032000330003300001,
  0x8cc06050010cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac0003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d,
  0x184ed018ed018ec00000184ed018ed018ec05050188cd0130b00045188cd00025010eb188cd008cc000004306d0306c4304d0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd,
  0x8ec000004306d0306c4304d0304c012cb000c6208ed008ec000004286d0286c4284d0284c012ab010ab00cab000a6208ed008ec000250152b0150b014cb00146018ec0004500000184ed018ed018ec,
  0x4304d0304c000c6208cd008cc000004286d0286c4284d0284c010ab00cab000a6208cd008cc0001300000388ed3546d0546c014ea014aa001460152b0150b014cb00146208ed008ec00025010eb208ed,
  0x9ced188ed008ec000250152b0150b014cb00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd0130b00025010eb208cd008cc000004306d0306c,
  0x388ed5908d5108d3908d2908d3880d0170a0150a010ea010aa001660014600106188ed00025010eb188ed008ec000004306d0306c4304d0304c012cb000c6008ec0002018ced098ed188ed008ec00020,
  0x9d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200a3000c300130b00126180ad000ac000250150b014cb00146208cd008cc00013000a0,
  0x116c0002020d6d0a16d0216c00045012cb010cb0216c0002020d6d0a16d0216c0c0700004500033000001054d0114d0114c0887000045012cb010cb1892d0092c0002018d2d0992d1892d0092c00020,
  0x166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec4a8cd028cc4286d0286c0284c012ab010ab000a61216d2116d,
  0x44ec54ccd04ccc580ad2c46d0446c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c00001,
  0x2914d0016600146000c6012cb010cb1214d2114d0114c00000028ec4a8cd028cc4286d0286c0284c012ab010ab000a61214d2114d0114c000450152b0150b0114c000005914d3892d3092d544ed2c4ed,
  0x10ca001660012600106000a6014aa012ab010ab000e6000c6000a63914d3114d2914d001460152b0150b1214d2114d0114c0000100166001460012600106000a6012ab010ab00caa000a65914d5114d,
  0x10cb2092d0092c00000028ec4a8cd028cc4286d0286c0284c012ab010ab000a62092d0092c00013000003892d3092d544ed2c4ed044ec54ccd04ccc580ad2c46d0446c5a02d3880d3080d0170a010ea,
  0x45012cb010cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c00020450ed050ec4d0cd050cc0152b0150b001460190c000450152b0150b2092d0092c000452092d00045012cb,
  0x216c00045012cb010cb0216c0002020d6d0a16d0216c0c0700004500033000001054d0114d0114c08870000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c05050000451890d,
  0xa6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec4a8cd028cc4286d0286c0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d,
  0x2c46d0446c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c0000100166001460012600106,
  0x12cb010cb1214d2114d0114c00000028ec4a8cd028cc4286d0286c0284c012ab010ab000a61214d2114d0114c000450152b0150b0114c000005914d3890d3090d544ed2c4ed044ec54ccd04ccc580ad,
  0xa6014aa012ab010ab000e6000c6000a63914d3114d2914d001460152b0150b1214d2114d0114c0000100166001460012600106000a6012ab010ab00caa000a65914d5114d2914d0016600146000c6,
  0xa62092d0092c00020450ed050ec4d0cd050cc0152b0150b001460192c000003890d3090d544ed2c4ed044ec54ccd04ccc580ad2c46d0446c5a02d3880d3080d0170a010ea010ca001660012600106,
  0x2110d0110c00033000330003300033000330003300020088700003200013000450152b0150b2092d0092c00045012cb010cb2092d0092c00000028ec4a8cd028cc4286d0286c4284d0284c012ab010ab,
  0x3110d2910d001460152b0150b1210d2110d0110c00033000004306d0306c012cb010cb000c61210d2110d0110c000004a8ed428ed028ec4a8cd028cc4286d0286c4284d0284c012ab010ab000a61210d,
  0x100ed000ec0003200000594ed514ed014ed100ed000ec000320002054ced2cced04cec54ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d,
  0x192c000001852d0192d0192c0505000045012eb010eb0210c000004304d0304c2302d012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0c0700003200a3000000584ed504ed104ed010ed,
  0x12ab010ab000a61214d2114d0114c000450152b0150b0114c0004500033000001054d0114d0114c000001054d0114d0114c08870000001852d0192d0192c000001852d0192d0192c000001852d0192d,
  0xc6000a63914d3114d2914d001460152b0150b1214d2114d0114c00045012eb010eb1214d0114c000000304c012cb010cb000c61214d2114d0114c00000028ec4a8cd428cd028cc4286d0286c0284c,
  0x450ed050ec4d0cd450cd050cc0152b0150b001460192c00000544ed2c4ed044ec544cd044cc580ad2c46d0446c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6,
  0x152b0150b2092d0092c00045012eb010eb0092c000004304d0304c012cb010cb00c6b000c62092d0092c00000028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a62092d0092c00020,
  0x10eb1210d0110c000004304d0304c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a61210d2110d0110c0002020d0d0a10d0210c00045,
  0x32000c0000a60008654ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00045012eb,
  0x4304d0304c012cb010cb000c61210d2110d0110c000004a8ed028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a61210d2110d0110c0003300033000330003300033000330002008870,
  0x2054ced2cced04cec54ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c0003300000,
  0x104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed014ed100ed000ec0003200033,
  0x584cd504cd
]
private def s21 : State := State.mk 5 19356983674581838899597554 16735088302197631880325023534434471038267149 2437445258779921684031475 25821255692 606428013 49085307757 592601653367921475683 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w21 : List Nat := [
  0x10cc0487000000184ad018ad018ac00000184ad018ad018ac05050001061888d0088c0002018c8d0988d1888d0088c0002009c8d1888d0088c0605000e2a0e208000e6000260003100c2a0c208000c6,
  0x286c0284c010ab000a6120ed210ed010ec00020214ed120ed390ed310ed290ed010ec00025020ec0004500126020ec0130b0002020ced0a0ed020ec0c07000000104cd010cd010cc00000104cd010cd,
  0x208ad0130b000000286c0284c010ab000a6208ad008ac000250150b018ac00025020cc0004500126020cc0130b0002020ccd0a0cd020cc00025010cc000450130b010cc00025120ed210ed010ec00000,
  0xa0ed020ec0c070000450130b00106010cc00000104cd010cd010cc00000104cd010cd010cc08870018ac00000184ad018ad018ac00000184ad018ad018ac050501888d000250150b208ad008ac00045,
  0x290cd010cc00025010cc00025120ed210ed010ec000450130b00106010ec000000286c0284c012ab010ab000a6120ed210ed010ec00020214ed120ed390ed310ed290ed010ec00025020ec0002020ced,
  0x286c0284c012ab000a6208ad008ac000450152b018ac00025120cd210cd010cc000450130b00106010cc000000286c0284c012ab010ab000a6120cd210cd010cc00020214cd120cd390cd310cd,
  0x286c0284c012ab000a6120ad210ad010ac00020214ad120ad390ad310ad290ad010ac00045020ac0002020cad0a0ad020ac0c0702088d000000286c0284c000a62088d0088c0001300025208ad008ac,
  0x1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c08830001260122a00026000452088d0088c00045120ad210ad010ac0004500106120ad010ac0130b00000,
  0x5880d5080d0170a0150a010ca010aa001660014600106448ad00106188cd008cc000e0188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050000e6048ac00020048ac082300130b,
  0x1ced180ed000ec09030208cd000e0208cd008cc000002c8ad4a8ad0286c4a84d0284c012ab010ab000a6208cd008cc000130002018ccd098cd188cd000010016600146000c6000a65808d5008d,
  0x3300020048ec000320003308430012eb010eb180cd000cc0000001ccd180cd000cc09030048ac000250152b208cd008cc00025210ed010ec00020124ed314ed294ed210ed010ec00025180ed000ec,
  0x210ad010ac00025210cd010cc000003c8ad0386c4b84d0384c012eb010eb000e6210cd010cc00020124cd314cd294cd210cd010cc00025180cd000cc0003300020124ed314ed294ed210ed010ec00032,
  0x25048ec00025000e6048ec00020048ec0063000000104cd010cd010cc00000104cd010cd010cc08870210ad010ac000000386c4b84d0384c012eb010eb000e6210ad010ac00020124ad314ad294ad,
  0x4a84d0284c012ab010ab000a6120cd210cd010cc00025010cc00000390ad310ad290ad0546c014ea014ca014aa001460150b00146010cc0152b00025048ec00025000e6048ec00020048ec00020048ec,
  0x188ad008ac0130b00025012eb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c00025120cd210cd010cc000450010600025012eb120cd210cd010cc000000286c,
  0x450130b0104b00106048cc00025000e6048cc00020048cc00630208ad00025012eb208ad008ac000000286c4a84d0284c012ab000a6208ad008ac00013000130002018cad098ad188ad0004500106,
  0x25048cc000450130b0104b00106048cc00025000e6048cc00020048cc006300152b208ad008ac00025048cc000450130b0104b00106048cc00025000e6048cc00020048cc00020048cc00025048cc,
  0x386c4b84d0384c012eb000e62108d0108c000201248d3148d2948d2108d0108c000250172b208ad008ac00025048cc000450130b0104b00106048cc00025000e6048cc00020048cc00020048cc,
  0x5880d5080d0170a0150a010ca010aa001660014600106188cd000e0188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050000e6448ad048ac00020048ac00a30001060108c0130b,
  0x14ed100ed000ec01830208cd000e0208cd008cc000002c8ad4a8ad4286d0286c4a84d4284d0284c012ab010ab000a6208cd008cc000130002018ccd098cd188cd000a05908d5108d3108d2908d,
  0x100cd000cc01830448ad048ac00100000c6000a6548ad014ea014ca014aa0146a001460152b0150b208cd008cc00025180ed000ec0000001ced180ed000ec00025100ed000ec00000104ed010ed000ec,
  0x320003300020048ec0003200020448ed048ec0003200c30012eb010eb180cd000cc0000001ccd180cd000cc00025100cd000cc00000104cd010cd100cd000cc00000104cd010cd000cc00000014cd,
  0x9ccd188cd008cc06050100ad000ac00000104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac00025180cd000cc0003300000104ed010ed000ec0003200000014ed100ed000ec,
  0x208cd008cc000004286d0286c4a84d4284d0284c012ab010ab000a6208cd008cc00013000130002018ccd098cd188cd00045188cd00025012eb010eb188cd008cc0002018ccd098cd188cd008cc00020,
  0x146a001460152b0150b208cd008cc00025448ed048ec00025000e6448ed048ec00020048ec00020448ed048ec00025448ed048ec00025000e6448ed048ec00020048ec00630208cd00025012eb010eb,
  0xc6000a6388cd016ca016aa0166a001660172b0170b208cd008cc000003148d2948d5908d3908d0446c0444c5880d0170a010ea014ca014aa001660014600106000e6000c6000a6388cd014ca014aa,
  0x8ac00013000130002018cad098ad188ad0004500106188ad008ac0130b00025012eb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060502108d0108c000010016600106000e6,
  0xe6048cc00020048cc00020048cc00025048cc000454108d0130b0104b00106048cc00025000e6048cc00020048cc00630208ad00025012eb208ad008ac000000286c4a84d0284c012ab000a6208ad,
  0xc6000a6388ad3908d3108d2908d014ca014aa0146a001464108d0130b0104b00106048cc00025000e6048cc00020048cc006300152b008ac00025048cc000454108d0130b0104b00106048cc00025,
  0x208ad008ac00025048cc00100000e6000c6000a6388ad3908d3108d2908d014ca014aa0146a001464108d0130b0104b00106048cc00025000e6048cc00020048cc00020048cc00025048cc00100000e6,
  0x1008d0008c000005048d1048d0108d0008c000005148d0148d1008d0008c088300104a0011100c8a000c6000003ac6d32c6d0286c0284c000a60009100a4a000a6000510142a0014600026000250172b,
  0x1660014600126012eb188ad008ac0002040cad18cad098ad188ad008ac0002041cad09cad188ad008ac060500130b012cb012ab001260008c000005148d0148d1008d0008c000005048d1048d0108d,
  0x208ad008ac0001300013000010016600146000e6388ad5808d5008d5a02d5202d3a02d0172a0152a012ea001660014600126188ad000005808d5008d3cc4d34c4d2cc4d04c4c5a02d5202d0172a0152a,
  0x2cc4d04c4c5a02d5202d3a02d0172a0152a012ea001660014600126208ad000005808d5008d3cc4d34c4d2cc4d04c4c5a02d5202d0172a0152a001660014600126012eb010eb208ad008ac000200a4ad,
  0x34c4d2cc4d04c4c5202d3a02d0152a012ea00146001260172b208ad008ac000005808d34c4d2cc4d04c4c5a02d3a02d0172a012ea00166001260152b208ad008ac00000588ad388ad5808d5008d34c4d,
  0x146001260130b012cb012ab00126180ad000ac000003c46d3446d2c46d0446c010cb010ab00106180ad000ac00025504ad180ad000ac0000001cad504ad180ad000ac090301008d0008c000005008d,
  0x10cb010ab00106514ad010ac000004386d2b86d0386c0384c010eb00ecb00eab000e6210ad010ac00020124ad514ad210ad010ac0016000146000e6580ad500ad5a02d5202d3a02d0172a0152a012ea,
  0x108c000003c46d3446d2c46d0446c010cb010ab001065148d0108c000004386d2b86d0386c0384c010eb00ecb00eab000e62108d0108c000201248d5148d2108d0108c000003c46d3446d2c46d0446c,
  0x12eb010eb0148a0128a0014600086208ad008ac000200a4ad208ad008ac000130001300025188ad00025188ad008ac0002040cad18cad098ad188ad008ac0002041cad09cad188ad008ac060502108d,
  0x2020c8d0a08d0208c0002020c8d0a08d0208c0c0700106a00025008ac000010130b0128a00e8a0e808000e600086208ad008ac000250148a00e8a0e80800146000e600086208ad0130b000010130b,
  0xac00025180ad000ac00045180ad000ac0000001cad180ad000ac00000184ad018ad000ac00000184ad018ad180ad000ac0000001cad180ad000ac00000184ad018ad500ad000ac03090010eb0208c,
  0x12cb012ab00126018ac000003c44d3444d2c44d0444c010cb010ab00106018ac000002b86d0386c4384d0384c00ecb00eab000e6018ac0002018cad098ad018ac0002018cad098ad018ac00025180ad,
  0x8ac060500208c0002020c8d0a08d0208c000010016600146000e65a08d3a08d5a02d5202d3a02d0172a0152a012ea0016600146001260130b012cb012ab001260208c0001300013001200130b012eb,
  0x108c00025208ad008ac00025208ad00025208ad008ac000200a4ad208ad008ac000130001300025188ad0002009cad188ad008ac00025188ad008ac0002018cad098ad188ad008ac0002009cad188ad,
  0x286c0284c010aa000a6000451208d2108d0108c000451208d2108d0108c000451208d2108d0108c000404248d1248d1208d2108d0108c000404148d2148d1208d0108c000204148d2148d1208d5108d,
  0xa08d0208c0002020c8d0a08d0208c0c07000e8a0e808000e600100001000010001304010ea4202d5880d4880d3880d001660014600106000e6000002b06d0306c0304c010ca000c6000003ac6d32c6d,
  0x2b86d0386c0384c012eb00eab000e6188ad008ac0002018cad098ad188ad008ac0002009cad388ad188ad008ac06050012ab001260208c000002b86d0386c0384c00eab000e60208c0002020c8d,
  0x88700130b018cc00000184cd018cd018cc00000184cd018cd018cc00000184cd018cd018cc05050000e0000c6388ad5880d0170a0150a010ea010ca001660014600106010ab00106188ad008ac0130b,
  0x590ed510ed598cd518cd5880d0170a0150a010ea010ca001660014600106010ab00106010ec00000104ed010ed010ec00000104ed010ed010ec00000104ed010ed010ec00000104ed510ed010ed010ec,
  0x10cb00cab000c6120ed010ec00040214ed120ed010ec00020214ed120ed510ed310ed010ec00025010ec000c0388ad5a08d5a02d3202d0172a012ea012ca00166001260152b010ec00120000e6000c6,
  0x16600086120ed210ed010ec000c0590ed510ed310ed598cd518cd5880d0170a0150a010ea010ca001660014600106010ab00106010ec00040124ed120ed210ed010ec000002b06d0306c0304c012cb,
  0x172a0130a014eb012ca0016600126000e64d0ed050ec000204d0ed3d0ed050ec006300152b014ab00146018cc000253242d0148a0014600086120ed210ed010ec0000100166001263242d0152b0168a,
  0x4d0ed3d0ed050ec00020050ec00001001264d0ed050ec000c0388ad5a08d5a02d3202d0172a0150b012ea012ca0104b0016600126001064d0ed050ec00000408ad5a08d2b86d0386c5a02d4202d3202d,
  0x388ad5a08d5a02d3202d0172a0150b012ea012ca0104b0016600126001064d0ed050ec00000408ad5a08d5384d0384c5a02d4202d3202d0172a0130a014eb012ca0016600126000e64d0ed050ec00020,
  0x14600086208cd008cc000253242d0152b0168a0016600086208cd008cc000200a4cd208cd008cc000002b06d0306c0304c012cb00cab000c6008cc000250172b018cc00001001264d0ed050ec000c0,
  0x172b0148a0014600086208ad008ac000253242d0152b0168a0016600086208ad008ac000200a4ad208ad008ac000002b06d0306c0304c012cb00cab000c6008ac0001300013000253242d0172b0148a,
  0x108c000401248d1208d2108d0108c000002b06d0306c0304c00cab000c61208d0108c000402148d1208d0108c000202148d1208d5108d3108d0108c000250208c0002020c8d0a08d0208c000253242d,
  0x3108d5880d0170a0150a010ea010ca0016600146001060130b010ac00000104ad010ad010ac00000104ad010ad010ac00000104ad010ad010ac00000104ad510ad010ad010ac04870010ab001061208d,
  0x386c0384c010eb00eab000e6020ac0002020cad0a0ad020ac0002020cad0a0ad020ac00025010ac000c05908d3108d5880d4880d0170a0130a010ea010ca00166001060150b010ac000c05908d5108d,
  0x3242d0168a0128a00166000861208d2108d0108c00025020ac0002020cad0a0ad020ac000c05908d5108d3108d5880d0170a0150a010ea010ca012ab00166001460012600106020ac0130b000002b86d,
  0x251888d0088c0002018c8d0988d1888d0088c0002009c8d4888d1888d0088c060503a42d3242d0168a0148a0128a001660014600086000253242d0148a0128a00146000861208d2108d0108c00025,
  0x184ad018ad018ac00000184ad018ad018ac00000184ad598ad518ad018ad018ac050501888d012ab00126000c03888d3880d0170a0150a010ea010ca0016600146001060130b010ab001061888d0088c,
  0x200a4cd208cd008cc00001001660014600126012eb010eb008cc000002b06d0306c0304c012cb010cb00cab000c6008cc00025000250002500025000c6000402cccd04ccc042500130b018ac00000,
  0xa4ad208ad008ac000200a4ad208ad008ac00025012eb008ac000002b06d0306c0304c012cb00cab000c6008ac000250172b016ab00166018ac000250152b014ab00146018ac000200a4cd208cd008cc,
  0x1888d0088c0605000e4a000e60008000080000200a48d2088d0088c000200a48d2088d0088c000200a48d2088d00025012eb0088c000002b06d0306c0304c012cb00cab000c60088c000130001300020,
  0xe6504cd180cd000cc0000001ccd504cd180cd000cc0004500045000450123004250001061888d0088c0164a0144a144280016600146000460002038c8d18c8d0988d1888d0088c0002039c8d09c8d,
  0x38ac33c6d2bc6d5b86d5386d0386c0384c010eb000e6314ed294ed210ed010ec00020124ed314ed294ed210ed010ec0004500045000450823000000038ac33c6d2bc6d5b86d5386d0386c0384c010eb,
  0x286c0284c010ab000a658cad38cad208ad008ac000450004500000058ac3dc6d35c6d2dc6d05c6c0170b00166180cd000cc000450130b00126180cd000cc000250170b314ed294ed210ed010ec00000,
  0x4600000184cd018cd018cc00000184cd018cd018cc05050001260000033c6d2bc6d0386c0384c012eb000e6020ac0002020cad0a0ad020ac0c0701888d00045208ad0130b000005a86d5286d3a86d,
  0x3d46d3546d2d46d0546c0152b0150b00146010ec0004500106010ec00000104ed010ed010ec00000104ed010ed010ec00000104ed010ed010ec088700130b018cc0164a0144a144280016600146,
  0x214ed120ed210ed010ec0004500106010ec00040214ed120ed210ed010ec000005a86d5286d3a86d0286c0284c012ab010ab000a6210ed010ec00020214ed120ed310ed290ed010ec000250172b010ec,
  0x50ec3c46d3446d2c46d0446c0106b00106000010016600126000e64d0ed050ec000204d0ed050ec006300152b0150b00146018cc0130b0164a0104a001660004600040214ed120ed210ed010ec00040,
  0x130b0144a0104a1442800146000460000100166001264d0ed050ec00020050ec0106b00106000010016600126000e64d0ed050ec000204d0ed050ec00020050ec0000100166001264d0ed050ec00000,
  0x172b208cd008cc0130b0144a0104a144280014600046000250152b58ccd38ccd208cd008cc0130b0164a0104a0016600046000003a86d0286c0284c012ab000a638ccd208cd008cc000250172b018cc,
  0x1460010600046120ad010ac00040214ad120ad210ad010ac000003a86d0286c0284c012ab000a6210ad010ac00020214ad120ad510ad310ad290ad010ac00045020ac0002020cad0a0ad020ac00025,
  0x38c8d2088d0088c000130014600046000130016600046000250144a0104a144280014600046120ad210ad010ac000250164a0104a0016600046120ad210ad010ac000450130b0164a0144a1442800166,
  0x20214ad120ad510ad310ad290ad010ac00045020ac0002020cad0a0ad020ac0000033c6d2bc6d0386c0384c012eb000e6020ac0002020cad0a0ad020ac0c0702088d000003a86d0286c0284c000a6,
  0x130b0164a0104a0016600046120ad210ad010ac000450164a0144a1442800166001460010600046120ad010ac0130b00040214ad120ad210ad010ac000003a86d0286c0284c012ab000a6210ad010ac,
  0x14428001660014600046000252088d0088c0144a0104a1442800146000460002558c8d38c8d2088d0088c0164a0104a0016600046000250130b0144a0104a144280014600046120ad210ad010ac00025,
  0x504ad180ad000ac0000001cad504ad180ad000ac090300130b001260008c000000148d1008d0008c000001048d0108d0008c000001048d0108d0008c000000148d1008d0008c088300164a0144a0104a,
  0x384c012eb010eb000e6210ad010ac00020124ad314ad294ad210ad010ac000003dc6d35c6d2dc6d05c6c0172b0170b00166180ad000ac000003c46d3446d2c46d0446c00106180ad000ac00025012eb,
  0x108c000201248d3148d2948d2108d0108c000000148d1008d0008c000250172b314ad294ad210ad010ac000003c46d3446d2c46d0446c00106314ad294ad010ac000005b86d5386d4386d0386c4b84d,
  0x4000040000253148d2948d2108d0108c000003c46d3446d2c46d0446c001063148d2948d0108c000005b86d5386d4386d0386c0384c010eb000e62108d
]
private def s22 : State := State.mk 5 10891694197461620010112736668036764946674 16735088302846669026336947948634655963328269 7310927469101395544565747 25821255692 10270104429 49085307757 592601653367921475683 324597781820940991120818300781324 150995524 4064 [(0, 8, 5), (0, 9, 6), (0, 3, 0), (0, 2, 1)]
private def w22 : List Nat := [
  0x504ad180ad000ac0000001cad584ad504ad180ad000ac090301008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c08830,
  0x104ed010ed010ec00000104ed010ed00000104ed010ed010ec08870000cc00025100cd000cc000000306c0304c000c6100cd000cc000000286c0284c010ab00cab000a6100cd000cc01890010cb584ad,
  0x120ed210ed010ec00000120ed210ed0306c0304c012cb000c6000000286c0284c012ab010ab00cab000a6120ed210ed010ec00020214ed120ed590ed510ed290ed010ec000250150b014cb010ec00000,
  0x1ccd180cd000cc000250150b014cb00146100cd000cc00025120ed210ed010ec000a0590ed510ed390ed290ed5808d5008d3880d0170a0150a010ea010aa0016600146001060130b0010600025,
  0x286c0284c012ab010ab000a6100cd000cc018900130b00126180ad000ac00025180cd000cc00045180cd000cc0004500106180cd000cc00000184cd018cd180cd000cc00000184cd018cd180cd000cc,
  0x290ed010ec000a0580cd580ad5a02d3a02d3202d2a02d0172a012ea012ca012aa00166001260152b0150b010ec00000104ed010ed010ec00000104ed010ed010ec0887000045012cb100cd000cc00000,
  0x500cd580ad500ad5a02d5202d3a02d2a02d0172a0152a012ea012aa001660014600126012cb120ed210ed010ec000000286c0284c012ab010ab000a6120ed210ed010ec00020214ed120ed590ed510ed,
  0x18cd180cd000cc0000001ccd180cd000cc000450152b100cd000cc000a0580cd580ad5a02d3a02d3202d2a02d0172a012ea012ca012aa00166001260152b120ed210ed010ec0004500106000a0580cd,
  0x9030001260008c000000306c0304c010cb000c6210ad010ac00020124ad594ad514ad294ad210ad010ac000450152b180cd000cc0004500106180cd000cc00000184cd018cd180cd000cc00000184cd,
  0x10cb00025012eb188cd008cc000000306c4b04d0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050012cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac,
  0x450130b018ec00000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec05050188cd00001000e6000a6388cd3880d0170a0150a010ea010aa001660014600106188cd008cc0130b,
  0x208cd008cc00013000250152b014cb00146208ed008ec00025012eb208ed008ec000000306c0304c000c6208ed008ec000000286c0284c012ab00cab000a6208ed008ec000250152b014cb00146018ec,
  0x184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd00025012eb208cd008cc000000306c4b04d0304c000c6208cd008cc000000286c4a84d0284c012ab00cab000a6,
  0x106188ed008ec0130b010cb00025012eb188ed008ec000000306c4b04d0304c000c6008ec0002018ced098ed188ed008ec0002009ced188ed008ec000250152b014cb00146018ec000450130b018ec,
  0x4a84d0284c012ab010ab000a6100cd000cc018900130b180ad000ac000250152b014cb00146208cd008cc0001300001001660014600126000e6000a6388ed3880d0170a0150a010ea010aa0016600146,
  0xa6580cd580ad3880d3080d0170a010ea010ca010aa00166001060152b0150b010ec00000104ed010ed010ec00000104ed010ed010ec0487000106100cd000cc00045012cb100cd000cc000000286c,
  0x20ced0a0ed020ec00045000010016600146000e6000a6580cd500cd580ad500ad3880d0170a0150a010ea010aa001660014600106012cb010cb020ec0002020ced0a0ed020ec0000100166000e6000c6,
  0x20124ad594ad514ad294ad210ad010ac000450152b180cd000cc00045180cd00000184cd018cd180cd000cc00000184cd018cd180cd000cc0000001ccd180cd000cc000450152b100cd000cc00020,
  0x286c4a84d0284c012ab010ab000a61012d0012c01890000001050d0110d0110c000001050d0110d0110c0887000032014300123000106010ac0130b000000306c4b04d0304c012cb000c6210ad010ac,
  0x284c012ab010ab000a61014d0014c0289000033000001852d0192d1812d0012c0000001d2d1812d0012c000450152b0150b1012d0012c00045012cb010cb1012d0012c00000028ec4a8cd028cc4286d,
  0x306c4b04d0304c012cb010cb000c60194c0002018d4d0994d0194c0002018d4d0994d0194c000450152b0150b1014d0014c00045012cb010cb1014d0014c00000028ec4a8cd028cc4286d0286c4a84d,
  0x1216d2116d0116c00000028ec028cc4286d0286c4a84d0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d0216c0004500045012cb010cb0216c0002020d6d0a16d0216c0c070000004306d,
  0x12ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c0000100166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb,
  0x150b0110c000450152b0150b1812d0012c000451812d00013000003994d3194d5812d54ced04cec5808d2c46d0446c2cc4d04c4c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa,
  0xa03892d3092d590ad390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001061892d00045012cb010cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c060500152b,
  0x10ab000a62094d0094c00020458ed058ec4d8cd058cc0172b0170b001660194c00020450ed050ec4d0cd050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c050501892d,
  0x14ca014aa001462094d0094c000203892d54ccd04ccc5808d5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb2094d0094c00000028ec4a8cd028cc4286d0286c4284d0284c014ab012ab,
  0x12ab010ab000a62092d0092c0001300013000203892d3092d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b2094d0094c000203894d3094d450ed050ec4d0cd050cc014ea,
  0x450ed050ec050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c030502092d00045012cb010cb2092d0092c00000028ec4a8cd028cc4286d0286c4a84d4284d0284c014ab,
  0x5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb1894d0094c0002018d4d0994d1894d0094c0002009d4d1894d0094c000204d8ed458ed058ec058cc0172b0170b001660194c000204d0ed,
  0x50cc014ea014ca014aa001462092d0092c0001300013000a03894d3094d590ad390ad310ad290ad3880d3080d0170a010ea010ca010aa00166001061894d000003892d54ced04cec5808d34c4d04c4c,
  0x12cb010cb1210d2110d0110c00000028ec4a8cd028cc4286d0286c4a84d4284d0284c012ab010ab000a61210d2110d0110c000450172b0170b2092d0092c000203892d3092d4d0ed450ed050ec4d0cd,
  0xec000320003300025000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00025000a6012ab010ab00caa000a65910d5110d2910d0016600146000c6,
  0x306c4b04d4304d0304c000c6000004a8cd028cc4286d0286c4a84d4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c6000330002008470012cb010cb584ed504ed180ed,
  0x110d0110c000001050d0110d0110c000001050d0110d0110c08870000320143000001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4306d,
  0x450152b0150b1012d0012c00033000004306d0306c012cb010cb00c6b000c61012d0012c00000028ec4a8cd428cd028cc4286d0286c4a84d0284c012ab010ab000a61012d0012c01890000001050d,
  0x25014eb012eb010eb0212c000004306d0306c2302d014cb012cb010cb00c8b00c4b000c60212c0002020d2d0a12d0212c0c0700152b0150b0110c0003300033000330003300033000330003300020,
  0x1014d0014c00045000003494d0494c044ec5808d0444c5a02d3880d0170a014ea010ea014ca014aa010aa00166001460012600106000c64d0cd450cd050cc150ad0144b0014600033000450004500c90,
  0x12ca012aa001260172b0170b1014d0014c000451014d00033000004306d0306c012cb010cb00c6b000c61014d0014c00000028ec4a8cd428cd028cc4286d0286c4284d0284c014ab012ab010ab000a6,
  0x2112d0112c00000028ec4a8cd428cd028cc4286d0286c4a84d4284d0284c014ab012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000a03a12d5cccd54ccd04ccc3a02d3202d2a02d012ea,
  0x284c012ab010ab000a61210d2110d0110c00001000e6000c6000a63912d3112d2912d001660172b0170b1212d2112d0112c00025012eb010eb1212d0112c000004306d0306c012cb010cb000c61212d,
  0x3910d3110d2910d001460152b0150b1210d2110d0110c00045012eb010eb1210d0110c000004306d0306c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4286d0286c4a84d4284d,
  0x180cd000cc0000001ccd584cd504cd180cd000cc000330000001ced584ed504ed180ed000ec000320003300033000010168a00c8a0c80800166000c600086000a6014aa012ab010ab000e6000c6000a6,
  0x4b04d4304d0304c000c6000004a8ed028ec4286d0286c4a84d4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c60003300020084700003200630012cb010cb584cd504cd,
  0x110d0110c000001050d0110d000001050d0110d0110c08870000320003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4306d0306c,
  0xe61892d0092c000004306d0306c4b04d0304c000c60092c0002018d2d0992d1892d0092c0002009d2d1892d0092c0004500033000004306d0306c2302d00c8b000c6000450003302250000001050d,
  0x1210d2110d0110c000250152b0150b014cb0110c00013000451892d000a03892d5910d5110d590ad510ad390ad290ad3880d0170a0150a010ea010aa001660014600106000004386d0386c012eb010eb,
  0x150b1210d2110d0110c000004386d0386c012eb010eb000e61210d0110c000001210d2110d4306d0306c4b04d4304d0304c000c600000028ec4286d0286c4a84d4284d0284c012ab010ab00cab000a6,
  0x514ad014ad100ad000ac01830001060108c000000306c0304c000c62108d0108c000201248d5948d5148d2948d2108d0108c000330003300001000e6000c6000a63910d3110d2910d014ca001460152b,
  0x12c01890000001050d0110d0110c000001050d0110d0110c088700003201430012300130b00126000ac00000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad,
  0x33000001852d0192d1812d0012c0000001d2d1812d0012c000450152b0150b1012d0012c00045012cb010cb1012d0012c00000028ec4a8cd028cc4286d0286c4a84d0284c012ab010ab000a61012d,
  0x2018d4d0994d0194c0002018d4d0994d0194c000450152b0150b1014d0014c00045012cb010cb1014d0014c00000028ec4a8cd028cc4286d0286c4a84d0284c012ab010ab000a61014d0014c02890,
  0x286c4a84d0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d0216c0004500045012cb010cb0216c0002020d6d0a16d0216c0c070000004306d0306c4b04d0304c012cb010cb000c60194c,
  0x2916d001460152b0150b1216d2116d0116c0000100166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec028cc4286d,
  0x451812d00013000003994d3194d5812d54ced04cec580ad2c46d0446c2cc4d04c4c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d,
  0x3880d3080d0170a010ea010ca010aa00166001061892d00045012cb010cb1892d0092c0002018d2d0992d1892d0092c0002009d2d1892d0092c060500152b0150b0110c000450152b0150b1812d0012c,
  0x4d8cd058cc0172b0170b001660194c00020450ed050ec4d0cd050cc001460194c0004500033000001854d0194d0194c000001854d0194d0194c050501892d000a03892d3092d5908d3908d3108d2908d,
  0x54ccd04ccc580ad5a02d3a02d2a02d0172a012ea012aa0016600126012cb010cb2094d0094c00000028ec4a8cd028cc4286d0286c4284d0284c014ab012ab010ab000a62094d0094c00020458ed058ec,
  0x203892d3092d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b2094d0094c000203894d3094d450ed050ec4d0cd050cc014ea014ca014aa001462094d0094c000203892d,
  0x1854d0194d0194c000001854d0194d0194c030502092d00045012cb010cb2092d0092c00000028ec4a8cd028cc4286d0286c4a84d4284d0284c014ab012ab010ab000a62092d0092c0001300013,
  0x126012cb010cb1894d0094c0002018d4d0994d1894d0094c0002009d4d1894d0094c000204d8ed458ed058ec058cc0172b0170b001660194c000204d0ed450ed050ec050cc001460194c0004500033,
  0x1300013000a03894d3094d5908d3908d3108d2908d3880d3080d0170a010ea010ca010aa00166001061894d000003892d54ced04cec580ad34c4d04c4c5a02d3a02d2a02d0172a012ea012aa00166,
  0x4a8cd028cc4286d0286c4a84d4284d0284c012ab010ab000a61210d2110d0110c000450172b0170b2092d0092c000203892d3092d4d0ed450ed050ec4d0cd050cc014ea014ca014aa001462092d0092c,
  0x10ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00025000a6012ab010ab00caa000a65910d5110d2910d0016600146000c6012cb010cb1210d2110d0110c00000028ec,
  0x28cc4286d0286c4a84d4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c6000330002008470012cb010cb584ed504ed180ed000ec000320003300025000a6014aa012ab,
  0x1050d0110d0110c08870000320143000001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4306d0306c4b04d4304d0304c000c6000004a8cd,
  0x4306d0306c012cb010cb00c6b000c61012d0012c00000028ec4a8cd428cd028cc4286d0286c4a84d0284c012ab010ab000a61012d0012c01890000001050d0110d0110c000001050d0110d0110c00000,
  0x306c2302d014cb012cb010cb00c8b00c4b000c60212c0002020d2d0a12d0212c0c0700152b0150b0110c0003300033000330003300033000330003300020000450152b0150b1012d0012c0003300000,
  0x580ad0444c5a02d3880d0170a014ea010ea014ca014aa010aa00166001460012600106000c64d0cd450cd050cc1508d0144b0014600033000450004500c9000025014eb012eb010eb0212c000004306d,
  0x451014d00033000004306d0306c012cb010cb00c6b000c61014d0014c00000028ec4a8cd428cd028cc4286d0286c4284d0284c014ab012ab010ab000a61014d0014c00045000003494d0494c044ec,
  0x4286d0286c4a84d4284d0284c014ab012ab010ab000a61212d2112d0112c0002020d2d0a12d0212c000a03a12d5cccd54ccd04ccc3a02d3202d2a02d012ea012ca012aa001260172b0170b1014d0014c,
  0x1000e6000c6000a63912d3112d2912d001660172b0170b1212d2112d0112c00025012eb010eb1212d0112c000004306d0306c012cb010cb000c61212d2112d0112c00000028ec4a8cd428cd028cc,
  0x2110d0110c00045012eb010eb1210d0110c000004306d0306c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4286d0286c4a84d4284d0284c012ab010ab000a61210d2110d0110c,
  0xcc000330000001ced584ed504ed180ed000ec000320003300033000010168a00c8a0c80800166000c600086000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d,
  0x4286d0286c4a84d4284d0284c012ab010ab00cab000a61210d2110d0110c000330003300033000c60003300020084700003200630012cb010cb584cd504cd180cd000cc0000001ccd584cd504cd180cd,
  0x110d0110c08870000320003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c00033000001210d2110d4306d0306c4b04d4304d0304c000c6000004a8ed028ec,
  0x304c000c60092c0002018d2d0992d1892d0092c0002009d2d1892d0092c0004500033000004306d0306c2302d00c8b000c6000450003302250000001050d0110d0110c000001050d0110d000001050d,
  0x110c00013000451892d000a03892d5910d5110d5908d5108d3908d2908d3880d0170a0150a010ea010aa001660014600106000004386d0386c012eb010eb000e61892d0092c000004306d0306c4b04d,
  0x12eb010eb000e61210d0110c000001210d2110d4306d0306c4b04d4304d0304c000c600000028ec4286d0286c4a84d4284d0284c012ab010ab00cab000a61210d2110d0110c000250152b0150b014cb,
  0x8cc06050010cb584ad504ad180ad000ac0000001cad584ad504ad180ad000ac000330003300001000e6000c6000a63910d3110d2910d014ca001460152b0150b1210d2110d0110c000004386d0386c,
  0x184ed018ed018ec00000184ed018ed018ec05050188cd0130b00045188cd00025010eb188cd008cc000004306d0306c4304d0304c000c6008cc0002018ccd098cd188cd008cc0002009ccd188cd,
  0x8ec000004306d0306c4304d0304c012cb000c6208ed008ec000004286d0286c4284d0284c012ab010ab00cab000a6208ed008ec000250152b0150b014cb00146018ec0004500000184ed018ed018ec,
  0x4304d0304c000c6208cd008cc000004286d0286c4284d0284c010ab00cab000a6208cd008cc0001300000388ed3544d0544c014ea014aa001460152b0150b014cb00146208ed008ec00025010eb208ed,
  0x9ced188ed008ec000250152b0150b014cb00146018ec0004500000184ed018ed018ec00000184ed018ed018ec00000184ed018ed018ec03050208cd0130b00025010eb208cd008cc000004306d0306c,
  0x388ed5908d5108d3908d2908d3880d0170a0150a010ea010aa001660014600106188ed00025010eb188ed008ec000004306d0306c4304d0304c012cb000c6008ec0002018ced098ed188ed008ec00020,
  0x9d2d1892d0092c06050000001850d0190d0190c000001850d0190d0190c000001850d0190d0190c030500003200c3000a300130b00126180ad000ac000250150b014cb00146208cd008cc00013000a0,
  0x116c0002020d6d0a16d0216c00045012cb010cb0216c0002020d6d0a16d0216c0c0700004500033000001054d0114d0114c0887000045012cb010cb1892d0092c0002018d2d0992d1892d0092c00020,
  0x166001460012600106000a6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec4a8cd028cc0286c4284d0284c012ab010ab000a61216d2116d,
  0x44ec54ccd04ccc580ad2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c00001,
  0x2914d0016600146000c6012cb010cb1214d2114d0114c00000028ec4a8cd028cc0286c4284d0284c012ab010ab000a61214d2114d0114c000450152b0150b0114c000005914d3892d3092d544ed2c4ed,
  0x10ca001660012600106000a6014aa012ab010ab000e6000c6000a63914d3114d2914d001460152b0150b1214d2114d0114c0000100166001460012600106000a6012ab010ab00caa000a65914d5114d,
  0x10cb2092d0092c00000028ec4a8cd028cc0286c4284d0284c012ab010ab000a62092d0092c00013000003892d3092d544ed2c4ed044ec54ccd04ccc580ad2c44d0444c5a02d3880d3080d0170a010ea,
  0x45012cb010cb1890d0090c0002018d0d0990d1890d0090c0002009d0d1890d0090c00020450ed050ec4d0cd050cc0152b0150b001460190c000450152b0150b2092d0092c000452092d00045012cb,
  0x216c00045012cb010cb0216c0002020d6d0a16d0216c0c0700004500033000001054d0114d0114c08870000001852d0192d0192c000001852d0192d0192c000001852d0192d0192c05050000451890d,
  0xa6012ab010ab00caa000a65916d5116d2916d0016600146000c6012cb010cb1216d2116d0116c00000028ec4a8cd028cc0286c4284d0284c012ab010ab000a61216d2116d0116c0002020d6d0a16d,
  0x2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6000c6000a63916d3116d2916d001460152b0150b1216d2116d0116c0000100166001460012600106,
  0x12cb010cb1214d2114d0114c00000028ec4a8cd028cc0286c4284d0284c012ab010ab000a61214d2114d0114c000450152b0150b0114c000005914d3890d3090d544ed2c4ed044ec54ccd04ccc580ad,
  0xa6014aa012ab010ab000e6000c6000a63914d3114d2914d001460152b0150b1214d2114d0114c0000100166001460012600106000a6012ab010ab00caa000a65914d5114d2914d0016600146000c6,
  0xa62092d0092c00020450ed050ec4d0cd050cc0152b0150b001460192c000003890d3090d544ed2c4ed044ec54ccd04ccc580ad2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106,
  0x2110d0110c00033000330003300033000330003300020088700003200013000450152b0150b2092d0092c00045012cb010cb2092d0092c00000028ec4a8cd028cc4286d0286c4284d0284c012ab010ab,
  0x3110d2910d001460152b0150b1210d2110d0110c00033000004304d0304c012cb010cb000c61210d2110d0110c000004a8ed428ed028ec4a8cd028cc4286d0286c4284d0284c012ab010ab000a61210d,
  0x100ed000ec0003200000594ed514ed014ed100ed000ec000320002054ced2cced04cec54ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d,
  0x192c000001852d0192d0192c0505000045012eb010eb0210c000004306d0306c2302d012cb010cb00c8b00c4b000c60210c0002020d0d0a10d0210c0c0700003200c3000000584ed504ed104ed010ed,
  0x12ab010ab000a61214d2114d0114c000450152b0150b0114c0004500033000001054d0114d0114c000001054d0114d0114c08870000001852d0192d0192c000001852d0192d0192c000001852d0192d,
  0xc6000a63914d3114d2914d001460152b0150b1214d2114d0114c00045012eb010eb1214d0114c000000306c012cb010cb000c61214d2114d0114c00000028ec4a8cd428cd028cc0286c4284d0284c,
  0x450ed050ec4d0cd450cd050cc0152b0150b001460192c00000544ed2c4ed044ec544cd044cc580ad2c44d0444c5a02d3880d3080d0170a010ea010ca001660012600106000a6014aa012ab010ab000e6,
  0x152b0150b2092d0092c00045012eb010eb0092c000004306d0306c012cb010cb00c6b000c62092d0092c00000028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a62092d0092c00020,
  0x10eb1210d0110c000004306d0306c012cb010cb000c61210d2110d0110c00000028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a61210d2110d0110c0002020d0d0a10d0210c00045,
  0x32000c0000a60008654ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c00045012eb,
  0x4306d0306c012cb010cb000c61210d2110d0110c000004a8ed028ec4a8cd428cd028cc4286d0286c4284d0284c012ab010ab000a61210d2110d0110c0003300033000330003300033000330002008870,
  0x2054ced2cced04cec54ccd2cccd04ccc580ad5a02d0172a012ea012ca0016600126000a6014aa012ab010ab000e6000c6000a63910d3110d2910d001460152b0150b1210d2110d0110c0003300000,
  0x104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000584ed504ed104ed010ed000ec0003200000594ed514ed014ed100ed000ec0003200033,
  0x584cd504cd
]
private def s23 : State := State.mk 5 19347536635773090395082994 11157179743629608587233386969412926516080397 704153617535486322675 25821255692 606395245 49085340525 592601653367919345760 324597781820940991120749564527360 150994946 4064 [(0, 8, 5), (0, 9, 6)]
private def w23 : List Nat := [
  0x48ac00020048ac082300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c08830001260122a000180003100a2a0a208000a600031000120241002210,
  0x110c000330016600026000200490c08430012eb010eb180ed000ec0000001ced180ed000ec0903000000104cd010cd010cc00000104cd010cd010cc00000104cd010cd010cc08870000c6048ac00020,
  0x210ed010ec0162a0016600026000003c8ad0386c0384c012eb010eb000e6210ed010ec00020124ed294ed210ed010ec00045180ed000ec0162a0016600026000330016600026000201250d2950d2110d,
  0x210ed010ec00020124ed294ed210ed010ec00025048ec0152b0150b0142a0002600140548ad0152b0150b0144b00146048ec0148b0162a001660002600025000e6048ec00020048ec08430010cc00045,
  0x210cd010cc00020214cd120cd290cd010cc00025210ed010ec0152b0150b0142a0002600140548ad0150b00146210ed010ec0152b0162a0016600026000003c8ad4b86d0386c0384c012eb010eb000e6,
  0x170a0150a010ea010aa001660014600106448ad0010600045012eb120cd210cd010cc00000120cd210cd010cc4b06d0306c012cb000c6000002c8ad4a8ad4a86d0286c0284c012ab010ab000a6120cd,
  0x32000330000001ced584ed180ed000ec0003209030000c6048cc00020048cc08430048ac0162a001660002600045120cd210cd010cc000a0590cd510cd390cd290cd5808d5008d5880d5080d3880d,
  0x10cb000c6210ad010ac00020124ad294ad210ad010ac00000348ad4b06d0306c0304c012cb010cb000c6210cd010cc00020124cd594cd294cd210cd010cc0003300020124ed594ed294ed210ed010ec,
  0x330003300020048ec0003201230000c6048cc00020048cc0003300033000330003301430000c6048cc00020048cc00020048cc00630210ad010ac0162a0016600026000004b06d0306c0304c012cb,
  0x188ad0004500106188ad008ac0130b00045012cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c0162a0016600026000330000001ced584ed180ed000ec00032,
  0x48cc000450130b0104b00106048cc00045000c6048cc00020048cc00020048cc00630208ad00045012cb208ad008ac000004a86d0286c0284c012ab000a6208ad008ac00013000130002018cad098ad,
  0x106048cc00045000c6048cc00020048cc000450130b0104b00106048cc00045000c6048cc00020048cc00020048cc006300152b208ad008ac000450130b0104b00106048cc00045000c6048cc00020,
  0xc6448ad048ac00020048ac00020448ad048ac00a30001060108c0130b000004b06d0306c0304c012cb000c62108d0108c000201248d2948d2108d0108c000450172b208ad008ac000450130b0104b,
  0x3201830448cd048cc0162a00166000260003300166000260000001ced180ed000ec00033001660002600000104ed010ed000ec00000014ed100ed000ec01830000e6448cd048cc00020048cc00c30,
  0x100cd000cc0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc000330000001ced584ed180ed000ec00032000330003300000594ed014ed100ed000ec,
  0x330000001ced584ed180ed000ec00032000330003300000594ed014ed100ed000ec0003201830000c6448cd048cc00020048cc00c30448ad048ac0162a00166000260003300033000330003301430,
  0x162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000014ad100ad000ac00000584cd104cd010cd100cd000cc00000584cd104cd010cd000cc00000594cd014cd100cd000cc,
  0x4284d0284c012ab010ab000a6208cd008cc00013000130002018ccd098cd188cd00045188cd00045012cb010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050100ad000ac,
  0x146a001460152b0150b208cd008cc00045000c6448ed048ec00020048ec00045000c6448ed048ec00020048ec00020448ed048ec00630208cd00045012cb010cb208cd008cc000004a86d4286d0286c,
  0x2018cad098ad188ad008ac0002009cad188ad008ac060502108d0108c0162a0016600026000450172b0170b208cd008cc000000546c014ea014ca014aa00146000e6000c6000a6388cd308cd014aa,
  0x48cc00020048cc00630208ad00045012cb208ad008ac000004a86d0286c0284c012ab000a6208ad008ac00013000130002018cad098ad188ad0004500106188ad008ac0130b00045012cb188ad008ac,
  0x48cc00045000c6048cc00020048cc00020048cc006300152b008ac000454108d0130b0104b00106048cc00045000c6048cc00020048cc000454108d0130b0104b00106048cc00045000c6048cc00020,
  0x14aa0146a001464108d0130b0104b00106048cc00045000c6048cc00020048cc00001001660014600106000e6000c6000a6388ad308ad3908d3108d2908d014aa0146a001464108d0130b0104b00106,
  0x1008d0008c08830001260162a0142a0122a001660014600026000180162a0142a001660014600026000450172b208ad008ac00001001660014600106000e6000c6000a6388ad308ad3908d3108d2908d,
  0xc6048cc00020048cc08430000a6048ac00020048ac00020048ac082300130b1008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d,
  0x348ad4b06d0306c0304c012cb010cb000c6210cd010cc00020124cd594cd514cd210cd010cc0003300020124ed594ed514ed210ed010ec00032000330000001ced584ed504ed180ed000ec0003209030,
  0x108c0130b000004a86d0286c0284c012ab000a62108d0108c000201248d5948d5148d2108d0108c000004a86d0286c0284c012ab010ab000a6210ad010ac00020124ad594ad514ad210ad010ac00000,
  0x1ced584ed504ed180ed000ec00032000330003300000594ed514ed014ed100ed000ec0003201830000c6448cd048cc00020048cc00c30000a6448ad048ac00020048ac00020448ad048ac00a3000106,
  0x584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac00000584cd504cd104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc0003300000,
  0x84700108c000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000c701886d0086c00012000130002000000584ad504ad104ad010ad100ad000ac00000,
  0x108c0001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6000c6000a60006600013000e6000c60006600013,
  0xc6000a60006600045012ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6000c6000a60006600013000e6000c600066000130000008470,
  0xe6000c60006600013000e6000660001300000084700a0ad020ac000130001300013000130001300000044700001300045120ad210ad0152b000450130b00106120ad010ac00e6a00c6a00a6a000e6,
  0x130b010ab00106120cd010cc0126a00e6a00c6a000e6000c60006600025012cb120cd210cd010cc010ab0126a0106a00e6a000e60006600020214cd120cd010cc0001300013000e6000c60006600013,
  0x1300013000e6000c6000a60006600013000e6000c600066000130000008470001260a0ad020ac00013000c0590cd510cd390cd310cd5880d5080d3880d3080d0170a0150a010ea010ca0016600106,
  0x24100001300013000130004500106120cd010cc0130b00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0130b0106a00e6a00c6a000e6000c60006600020214cd120cd010cc,
  0x8870000c6048ac00020048ac082300130b1008d0008c000001048d0108d1008d0008c000001048d0108d0008c000000148d1008d0008c08830001260122a000180003100a2a0a208000a60003100012,
  0x2950d2110d0110c000330016600026000200490c000200490c08430012eb010eb180ed000ec0000001ced180ed000ec0903000000104cd010cd010cc00000104cd010cd010cc00000104cd010cd010cc,
  0x10cc00045210ed010ec0162a0016600026000003c8ad0386c0384c012eb010eb000e6210ed010ec00020124ed294ed210ed010ec00045180ed000ec0162a0016600026000330016600026000201250d,
  0x210ed010ec00020124ed294ed210ed010ec00025048ec0152b0150b0142a0002600140548ad0152b0150b0144b00146048ec0148b0162a001660002600025000e6048ec00020048ec00020048ec08430,
  0x210cd010cc00020214cd120cd290cd010cc00025210ed010ec0152b0150b0142a0002600140548ad0150b00146210ed010ec0152b0162a0016600026000003c8ad0386c4b84d0384c012eb010eb000e6,
  0x3880d0170a0150a010ea010aa001660014600106448ad0010600045012eb120cd210cd010cc00000120cd210cd010cc0306c012cb000c6000002c8ad4a8ad0286c4a84d0284c012ab010ab000a6120cd,
  0x330000001ced584ed180ed000ec0003209030000c6048cc00020048cc00020048cc08430048ac0162a001660002600045120cd210cd010cc000a0590cd510cd390cd290cd5808d5008d5880d5080d,
  0xc6210ad010ac00020124ad294ad210ad010ac00000348ad0306c4b04d0304c012cb010cb000c6210cd010cc00020124cd594cd294cd210cd010cc0003300020124ed594ed294ed210ed010ec00032,
  0x48cc00020048cc000330000001ced584ed180ed000ec00032000330003300020048ec0003201430000c6048cc00020048cc00630210ad010ac0162a0016600026000000306c4b04d0304c012cb010cb,
  0x4500106188ad008ac0130b00045012cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060501008d0008c0162a00166000260003300033000330003301230000c6048cc00020,
  0x20048cc000450130b0104b00106048cc00045000c6048cc00020048cc00630208ad00045012cb208ad008ac000000286c4a84d0284c012ab000a6208ad008ac00013000130002018cad098ad188ad,
  0x48cc00045000c6048cc00020048cc00020048cc000450130b0104b00106048cc00045000c6048cc00020048cc006300152b208ad008ac000450130b0104b00106048cc00045000c6048cc00020048cc,
  0x48cc00c30000c6448ad048ac00020048ac00a30001060108c0130b000000306c4b04d0304c012cb000c62108d0108c000201248d2948d2108d0108c000450172b208ad008ac000450130b0104b00106,
  0x1830448cd048cc0162a00166000260003300166000260000001ced180ed000ec00033001660002600000104ed010ed000ec00000014ed100ed000ec01830000e6448cd048cc00020048cc00020448cd,
  0xcc0162a001660002600000104cd010cd100cd000cc00000104cd010cd000cc00000014cd100cd000cc000330000001ced584ed180ed000ec00032000330003300000594ed014ed100ed000ec00032,
  0xec0003201830000c6448cd048cc00020048cc00020448cd048cc00c30448ad048ac0162a0016600026000330000001ced584ed180ed000ec00032000330003300020448ed048ec0003201430100cd,
  0x14ad100ad000ac00000584cd104cd010cd100cd000cc00000584cd104cd010cd000cc00000594cd014cd100cd000cc000330000001ced584ed180ed000ec00032000330003300000594ed014ed100ed,
  0x45188cd00045012cb010cb188cd008cc0002018ccd098cd188cd008cc0002009ccd188cd008cc06050100ad000ac0162a001660002600000104ad010ad100ad000ac00000104ad010ad000ac00000,
  0x448ed048ec00045000c6448ed048ec00020048ec00630208cd00045012cb010cb208cd008cc000004286d0286c4a84d4284d0284c012ab010ab000a6208cd008cc00013000130002018ccd098cd188cd,
  0x16600026000450172b0170b208cd008cc000000544c014ea014ca014aa00146000e6000c6000a6388cd308cd014aa0146a001460152b0150b208cd008cc00045000c6448ed048ec00020048ec00020,
  0x12ab000a6208ad008ac00013000130002018cad098ad188ad0004500106188ad008ac0130b00045012cb188ad008ac0002018cad098ad188ad008ac0002009cad188ad008ac060502108d0108c0162a,
  0x130b0104b00106048cc00045000c6048cc00020048cc00020048cc000454108d0130b0104b00106048cc00045000c6048cc00020048cc00630208ad00045012cb208ad008ac000000286c4a84d0284c,
  0x20048cc00001001660014600106000e6000c6000a6388ad308ad3908d3108d2908d014aa0146a001464108d0130b0104b00106048cc00045000c6048cc00020048cc006300152b008ac000454108d,
  0x1660014600026000450172b208ad008ac00001001660014600106000e6000c6000a6388ad308ad3908d3108d2908d014aa0146a001464108d0130b0104b00106048cc00045000c6048cc00020048cc,
  0x1008d0008c000005848d5048d1048d0108d1008d0008c000005848d5048d1048d0108d0008c000005948d5148d0148d1008d0008c08830001260162a0142a0122a001660014600026000180162a0142a,
  0x210cd010cc0003300020124ed594ed514ed210ed010ec00032000330000001ced584ed504ed180ed000ec0003209030000c6048cc00020048cc00020048cc08430000a6048ac00020048ac082300130b,
  0x5148d2108d0108c000000286c4a84d0284c012ab010ab000a6210ad010ac00020124ad594ad514ad210ad010ac00000348ad0306c4b04d0304c012cb010cb000c6210cd010cc00020124cd594cd514cd,
  0xec0003201830000c6448cd048cc00020048cc00020448cd048cc00c30000a6448ad048ac00020048ac00a30001060108c0130b000000286c4a84d0284c012ab000a62108d0108c000201248d5948d,
  0x504cd104cd010cd100cd000cc00000584cd504cd104cd010cd000cc00000594cd514cd014cd100cd000cc000330000001ced584ed504ed180ed000ec00032000330003300000594ed514ed014ed100ed,
  0x1848d0188d0188c000001848d0188d0188c03050000120002000000584ad504ad104ad010ad100ad000ac00000584ad504ad104ad010ad000ac00000594ad514ad014ad100ad000ac00000584cd,
  0xcc0000001ccd180cd000cc09030010ab208ad008ac0144a00e4a00c4a00146000e6000c6000460001300013000e6000c6000a600046000130001300146000e6000c6000460001300000060500188c,
  0x284c000a6010cc00020124cd210cd010cc00025180cd000cc00140180cd000cc000450130b012ab00126180cd000cc000000306c0304c010cb00cab000c6180cd000cc000000286c0284c000a6180cd,
  0x1400a0ed020ec00045001260a0ed020ec0130b012ab000004306d0306c4304d0304c010cb00cab000c60a0ed020ec0c07000106010cc000000306c0304c010cb00cab000c6210cd010cc000000286c,
  0x10ca00166001061d08d5188d0146b00146210cd010cc00025210ed010ec00040214ed120ed210ed010ec00040214ed120ed210ed010ec000004286d0286c4284d0284c000a6010ec000250a0ed020ec,
  0x10ed010ec00000104ed010ed00000104ed010ed010ec08870180cd000cc0000001ccd180cd000cc09030208ad0130b00025210cd010cc00001000e6000c65988d5880d4880d3880d3080d0130a010ea,
  0x148b010ec00045012ab00126010ec000010016600146000e6000c6000a6590ed5988d2c46d0446c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106010ab00106010ec00000104ed,
  0x10ec000000286c0284c000a6012ab010ab00cab0144a00e4a00a4a00146000e600046120ed210ed010ec00000120ed210ed0286c0284c012ab010ab000a600020214ed120ed010ec00045010ec00045,
  0xe6000c600046120ed210ed010ec000010016600146000e6000c6000a6590ed510ed390ed310ed5988d2c46d0446c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106010ab00106,
  0x210cd010cc00045180cd000cc0004500e4a00c4a00a4a000e6000c6000a6000460144b180cd000cc0004500126180cd000cc00045210ed010ec000000286c0284c000a6012ab010ab00e4a00c4a00a4a,
  0x170a0150a010ea010ca001660014600106000001050d0110d0110c000001050d0110d0110c08870010ab0a0ed020ec0c07000106010cc000000286c0284c012ab010ab000a6210cd010cc00020124cd,
  0xe6000461210d2110d0110c000450110c000450148b0110c00045012ab001260110c000010016600146000e6000c6000a65910d590cd510cd390cd310cd5988d2c46d0446c5880d5080d3880d3080d,
  0x461210d2110d0110c00000590cd5988d3446d2c46d4286d0286c3444d2c44d4284d0284c5880d5080d3880d0170a0150a010ea001660014600106000a6010cb012ab00cab0144a00e4a00a4a00146,
  0x120ed210ed010ec000450a0ed020ec0004500e4a00c4a00a4a000e6000c6000a6000460144b0a0ed020ec000452110d0110c000004286d0286c4284d0284c000a6012ab00e4a00c4a00a4a000e6000c6,
  0xc6000a60004600045210cd010cc00045210cd010cc00045210ed010ec0004500e4a00c4a00a4a000e6000c6000a600046120ed210ed010ec00045010ab0144a00e4a00c4a00146000e6000c600046,
  0x1d0d1810d0010c09030010ab0144a0104a00e4a00146000e6000460225002450208ad008ac0001300013000130001300013000000605000013000450146b208ad008ac00e4a00c4a00a4a000e6,
  0x10c00000038ec038cc0386c0384c010eb00eab000e61810d0010c000010168a0148a00e8a0e80800166000e6000860306c2302d3202d00c8b000c61810d0010c000000286c0284c000a61810d0010c,
  0x38ec038cc0386c0384c010eb00eab000e62110d0110c000c02110d0110c000000286c0284c000a60110c000201250d2110d0110c000451810d0010c001401810d0010c00040040ec040cc001061810d,
  0x30cc0306c0304c00cab000c60a10d0210c0c0700144a00e4a00c4a00146000e6000c600046000452110d0110c00025050ec1d08d5188d0146b001462110d0110c00040040ec040cc001060110c00000,
  0x110c000600110c010ab00106000402150d1210d2110d0110c000000286c0284c000a60110c000202150d1210d0110c000250a10d0210c001400a10d0210c00045001260a10d0210c012ab00000030ec,
  0x306c0304c010cb00cab000c61810d0010c000000286c0284c000a61810d0010c0000001d0d1810d0010c09030010ab0104a00e4a00c4a000e6000c600046000252110d0110c000402150d1210d2110d,
  0x10cb00cab000c62110d0110c000000286c0284c000a60110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d0010c00040040ec040cc001061810d0010c00000030ec030cc,
  0xc6000460001300146000e6000c6000460001300146000e6000460000000013000452110d0110c000455188d0146b001462110d0110c00040040ec040cc001060110c00000030ec030cc0306c0304c,
  0xa0ed020ec0130b012ab00000038cc0386c0384c010eb00eab000e60a0ed020ec000000304c2302d3202d00c8b000c60a0ed020ec0c070010ab0144a0104a00e4a00146000e6000460001300013000e6,
  0x120ed010ec00040214ed120ed210ed010ec00000308ad0304c3080d00c2b000c6210ed010ec000000286c0284c000a6010ec00020214ed120ed010ec000450a0ed020ec001400a0ed020ec0004500126,
  0x20ec00045001260a0ed020ec012ab00000030cc0306c0304c00cab000c60a0ed020ec0c0700144a00e4a00c4a00146000e6000c60004600045210ed010ec00040214ed120ed210ed010ec00040214ed,
  0x1300025210ed010ec00040214ed120ed210ed010ec00060010ec010ab0010600040214ed120ed210ed010ec000000286c0284c000a6010ec00020214ed120ed010ec000250a0ed020ec001400a0ed,
  0x45010cc00045010cc00000104cd010cd010cc00000104cd010cd010cc048700146b208ad008ac0001300013000e6000c6000460001300146000e6000c6000460001300146000e6000460001300000,
  0x46000130001300013000e6000c6000a60004600013000e6000c6000460001300000060500142b0188c00013000450a0cd020cc00045001260a0cd020cc000450a0cd020cc00045010cc00140010cc,
  0x14501886d0086c000120000009c6d38c6d30c6d28c6d1886d0086c0001200013000130001300013000130001300000000130001300045208ad00045010ab208ad008ac0104a00e4a00c4a000e6000c6,
  0x188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000024500188c000001848d0188d0188c000001848d0188d0188c00013000130001300013000130001300000,
  0x4450098ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad00045014ab098ad188ad008ac0144a00e4a00c4a000e6000c6000460002009cad,
  0x208cd008cc0104a00e4a00c4a000e6000c60004600025010cb208cd008cc014ab0144a0104a00e4a000e6000460001300013000e6000c60004600013000e6000c60004600013000e6000460001300000,
  0x106010ab208cd008cc0150b0144a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c60004600013000000445000106188ad008ac00013000450150b014ab00146,
  0x1300000024500188c00013000130004500146208cd008cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad388ad308ad5880d4880d3880d3080d0170a0130a010ea010ca00166,
  0xc4a00a4a000e6000c6000a60004600045014ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac000130001300013000e6000c6000a60004600013000e6000c600046,
  0x146000e6000c6000460001300000060500188c000001848d0188d0188c000001848d0188d0188c03050000120001302410000130001300045098ad188ad0152b000450150b00106188ad008ac00e4a,
  0xc6180cd000cc000000286c0284c000a6180cd000cc0000001ccd180cd000cc09030010ab208ad008ac0144a00e4a00c4a00146000e6000c6000460001300013000e6000c6000a6000460001300013,
  0x304c010cb00cab000c6210cd010cc000000286c0284c000a6010cc00020124cd210cd010cc00025180cd000cc00140180cd000cc000450130b012ab00126180cd000cc000000306c0304c010cb00cab,
  0x286c4284d0284c000a6010ec000250a0ed020ec001400a0ed020ec00045001260a0ed020ec0130b012ab000004306d0306c4304d0304c010cb00cab000c60a0ed020ec0c07000106010cc000000306c,
  0xc65988d5880d4880d3880d3080d0130a010ea010ca00166001061d08d5188d0146b00146210cd010cc00025210ed010ec00040214ed120ed210ed010ec00040214ed120ed210ed010ec000004286d,
  0x1660014600106010ab00106010ec00000104ed010ed010ec00000104ed010ed00000104ed010ed010ec08870180cd000cc0000001ccd180cd000cc09030208ad0130b00025210cd010cc00001000e6,
  0xa600020214ed120ed010ec00045010ec000450148b010ec00045012ab00126010ec000010016600146000e6000c6000a6590ed5988d2c44d0444c5880d5080d3880d3080d0170a0150a010ea010ca,
  0x150a010ea010ca001660014600106010ab00106010ec000000286c0284c000a6012ab010ab00cab0144a00e4a00a4a00146000e600046120ed210ed010ec00000120ed210ed0286c0284c012ab010ab,
  0x286c0284c000a6012ab010ab00e4a00c4a00a4a000e6000c600046120ed210ed010ec000010016600146000e6000c6000a6590ed510ed390ed310ed5988d2c44d0444c5880d5080d3880d3080d0170a,
  0x284c012ab010ab000a6210cd010cc00020124cd210cd010cc00045180cd000cc0004500e4a00c4a00a4a000e6000c6000a6000460144b180cd000cc0004500126180cd000cc00045210ed010ec00000,
  0x310cd5988d2c44d0444c5880d5080d3880d3080d0170a0150a010ea010ca001660014600106000001050d0110d0110c000001050d0110d0110c08870010ab0a0ed020ec0c07000106010cc000000286c,
  0xa6010cb012ab00cab0144a00e4a00a4a00146000e6000461210d2110d0110c000450110c000450148b0110c00045012ab001260110c000010016600146000e6000c6000a65910d590cd510cd390cd,
  0x284c000a6012ab00e4a00c4a00a4a000e6000c6000461210d2110d0110c00000590cd5988d3446d2c46d4286d0286c3444d2c44d4284d0284c5880d5080d3880d0170a0150a010ea001660014600106,
  0x10ab0144a00e4a00c4a00146000e6000c600046120ed210ed010ec000450a0ed020ec0004500e4a00c4a00a4a000e6000c6000a6000460144b0a0ed020ec000452110d0110c000004286d0286c4284d,
  0x450146b208ad008ac00e4a00c4a00a4a000e6000c6000a60004600045210cd010cc00045210cd010cc00045210ed010ec0004500e4a00c4a00a4a000e6000c6000a600046120ed210ed010ec00045,
  0x1810d0010c000000286c0284c000a61810d0010c0000001d0d1810d0010c09030010ab0144a0104a00e4a00146000e6000460245002250208ad008ac0001300013000130001300013000000605000013,
  0x1401810d0010c00040040ec040cc001061810d0010c00000038ec038cc0386c0384c010eb00eab000e61810d0010c000010168a0148a00e8a0e80800166000e6000860304c2302d3202d00c8b000c6,
  0x2110d0110c00040040ec040cc001060110c00000038ec038cc0386c0384c010eb00eab000e62110d0110c000c02110d0110c000000286c0284c000a60110c000201250d2110d0110c000451810d0010c,
  0x210c00045001260a10d0210c012ab00000030ec030cc0306c0304c00cab000c60a10d0210c0c0700144a00e4a00c4a00146000e6000c600046000452110d0110c00025050ec1d08d5188d0146b00146,
  0x46000252110d0110c000402150d1210d2110d0110c000600110c010ab00106000402150d1210d2110d0110c000000286c0284c000a60110c000202150d1210d0110c000250a10d0210c001400a10d,
  0x40ec040cc001061810d0010c00000030ec030cc0306c0304c010cb00cab000c61810d0010c000000286c0284c000a61810d0010c0000001d0d1810d0010c09030010ab0104a00e4a00c4a000e6000c6,
  0x40cc001060110c00000030ec030cc0306c0304c010cb00cab000c62110d0110c000000286c0284c000a60110c000201250d2110d0110c000451810d0010c000455202d0148b001461810d0010c00040,
  0x104a00e4a00146000e6000460001300013000e6000c6000460001300146000e6000c6000460001300146000e6000460000000013000452110d0110c000455188d0146b001462110d0110c00040040ec,
  0x450a0ed020ec001400a0ed020ec00045001260a0ed020ec0130b012ab00000038cc0386c0384c010eb00eab000e60a0ed020ec000000306c2302d3202d00c8b000c60a0ed020ec0c070010ab0144a,
  0x10ec00040214ed120ed210ed010ec00040214ed120ed010ec00040214ed120ed210ed010ec00000308ad0306c3080d00c2b000c6210ed010ec000000286c0284c000a6010ec00020214ed120ed010ec,
  0x214ed120ed010ec000250a0ed020ec001400a0ed020ec00045001260a0ed020ec012ab00000030cc0306c0304c00cab000c60a0ed020ec0c0700144a00e4a00c4a00146000e6000c60004600045210ed,
  0xc6000460001300146000e60004600013000000001300025210ed010ec00040214ed120ed210ed010ec00060010ec010ab0010600040214ed120ed210ed010ec000000286c0284c000a6010ec00020,
  0x20cc000450a0cd020cc00045010cc00140010cc00045010cc00045010cc00000104cd010cd010cc00000104cd010cd010cc048700146b208ad008ac0001300013000e6000c6000460001300146000e6,
  0x10ab208ad008ac0104a00e4a00c4a000e6000c600046000130001300013000e6000c6000a60004600013000e6000c6000460001300000060500142b0188c00013000450a0cd020cc00045001260a0cd,
  0x6101884d0084c0000009c4d38c4d30c4d28c4d1884d0084c000130000009c6d38c6d30c6d28c6d1886d0086c000120001300013000130001300013000130001300000000130001300045208ad00045,
  0x130001300013000e6000c6000a60006600013000e6000c6000660001300000084700108c000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000c7000012,
  0x13000e6000c6000a60006600013000e6000c6000660001300000084700108c0001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac,
  0x120ad210ad0152b000450130b00106120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045012ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013,
  0xe60006600020214cd120cd010cc0001300013000e6000c60006600013000e6000c60006600013000e6000660001300000084700a0ad020ac000130001300013000130001300000044700001300045,
  0x390cd310cd5880d5080d3880d3080d0170a0150a010ea010ca00166001060130b010ab00106120cd010cc0126a00e6a00c6a000e6000c60006600025012cb120cd210cd010cc010ab0126a0106a00e6a,
  0x10cc0130b0106a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013000e6000c6000a60006600013000e6000c600066000130000008470001260a0ad020ac00013000c0590cd510cd,
  0x1848d0188d0188c0001300013000130001300013000130000001450000120001300013000130004500106120cd010cc0130b00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd,
  0x98ad188ad008ac0144a00e4a00c4a000e6000c6000460002009cad188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000024500188c000001848d0188d0188c,
  0xc60004600013000e6000c60004600013000e600046000130000004450098ad188ad008ac0002009cad188ad008ac000130001300013000130001300000024500001300045098ad188ad00045014ab,
  0x13000000445000106188ad008ac00013000450150b014ab00146208cd008cc0104a00e4a00c4a000e6000c60004600025010cb208cd008cc014ab0144a0104a00e4a000e6000460001300013000e6,
  0x388ad308ad5880d4880d3880d3080d0170a0130a010ea010ca0016600106010ab208cd008cc0150b0144a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c600046,
  0x130001300013000e6000c6000a60004600013000e6000c6000460001300000024500188c00013000130004500146208cd008cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad,
  0x1300045098ad188ad0152b000450150b00106188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045014ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac,
  0x13000e6000c6000a60006600013000e6000c6000660001300000082700108c000001048d0108d0108c000001048d0108d0108c0001300013000130001300013000130000000a70000120001300013,
  0xc6000a60006600013000e6000c6000660001300000082700108c0001300045120ad210ad00045012ab120ad210ad010ac0126a00e6a00c6a000e6000c60006600020214ad120ad010ac0001300013,
  0x152b000450130b00106120ad010ac00e6a00c6a00a6a000e6000c6000a60006600045012ab120ad210ad010ac0106a00e6a00c6a000e6000c60006600020214ad120ad010ac000130001300013000e6,
  0x20214cd120cd010cc0001300013000e6000c60006600013000e6000c60006600013000e6000660001300000082700a0ad020ac000130001300013000130001300000042700001300045120ad210ad,
  0x5880d5080d3880d3080d0170a0150a010ea010ca00166001060130b010ab00106120cd010cc0126a00e6a00c6a000e6000c60006600025012cb120cd210cd010cc010ab0126a0106a00e6a000e600066,
  0x106a00e6a00c6a000e6000c60006600020214cd120cd010cc0001300013000e6000c6000a60006600013000e6000c600066000130000008270001260a0ad020ac00013000c0590cd510cd390cd310cd,
  0x188d0188c0001300013000130001300013000130000001250000120001300013000130004500106120cd010cc0130b00e6a00c6a00a6a000e6000c6000a60006600045012ab120cd210cd010cc0130b,
  0x8ac0144a00e4a00c4a000e6000c6000460002009cad188ad008ac0001300013000e6000c6000a6000460001300013000e6000c6000460001300000022500188c000001848d0188d0188c000001848d,
  0x13000e6000c60004600013000e600046000130000004250098ad188ad008ac0002009cad188ad008ac000130001300013000130001300000022500001300045098ad188ad00045014ab098ad188ad,
  0x425000106188ad008ac00013000450150b014ab00146208cd008cc0104a00e4a00c4a000e6000c60004600025010cb208cd008cc014ab0144a0104a00e4a000e6000460001300013000e6000c600046,
  0x5880d4880d3880d3080d0170a0130a010ea010ca0016600106010ab208cd008cc0150b0144a00e4a00c4a000e6000c6000460001300013000e6000c6000a60004600013000e6000c6000460001300000,
  0x13000e6000c6000a60004600013000e6000c6000460001300000022500188c00013000130004500146208cd008cc0150b00e4a00c4a00a4a000e6000c6000a600046000c0588ad488ad388ad308ad,
  0x98ad188ad0152b000450150b00106188ad008ac00e4a00c4a00a4a000e6000c6000a60004600045014ab098ad188ad008ac0104a00e4a00c4a000e6000c6000460002009cad188ad008ac0001300013,
  0x13000130001300045
]
private def s24 : State := State.mk 5 19347536635773090395082994 11151733894906779683522195343499297877499917 8538482675 25821255692 23405 49085340525 0 0 0 0 []
private def w24 : List Nat := [
  0x3a42d3242d2a42d0a42d2082d0082c0000038c2d30c2d28c2d20c2d0a02d0082c0c0101880d0080c0000009c0d38c0d30c0d28c0d1880d0080c0601000e0a00c0a00a0a00007000e6000c6000a600006,
  0xa00d2080d0080c000003a40d3240d2a40d0a40d2080d0080c0000038c0d30c0d28c0d20c0d0a00d0080c000181202d0202c000003942d3142d2942d2142d1202d0202c000180a02d2082d0082c00000,
  0x181202d0202c000003942d3142d2942d2142d1202d0202c000181882d0082c0000009c2d38c2d30c2d28c2d1882d0082c0a010
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem parts0 :
    (chkP s13 5545 w13 [s8, s12] = true) ∧
    (chkP s22 3587 w22 [] = true) ∧
    (chkP s17 3166 w17 [s16] = true) ∧
    (chkP s6 2842 w6 [s5] = true) ∧
    (chkP s2 2688 w2 [] = true) ∧
    (chkP s16 2503 w16 [] = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem parts1 :
    (chkP s23 5028 w23 [s19, s20, s21, s22] = true) ∧
    (chkP s20 3587 w20 [] = true) ∧
    (chkP s15 3166 w15 [s14] = true) ∧
    (chkP s5 2842 w5 [] = true) ∧
    (chkP s0 2688 w0 [] = true) ∧
    (chkP s14 2503 w14 [] = true) ∧
    (chkP s24 85 w24 [s4, s13, s18, s23] = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem parts2 :
    (chkP s7 4276 w7 [s6] = true) ∧
    (chkP s4 3809 w4 [s1, s3] = true) ∧
    (chkP s1 3166 w1 [s0] = true) ∧
    (chkP s8 3095 w8 [s7] = true) ∧
    (chkP s9 2842 w9 [] = true) ∧
    (chkP s21 2649 w21 [] = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem parts3 :
    (chkP s11 4276 w11 [s10] = true) ∧
    (chkP s18 3809 w18 [s15, s17] = true) ∧
    (chkP s3 3166 w3 [s2] = true) ∧
    (chkP s12 3095 w12 [s11] = true) ∧
    (chkP s10 2842 w10 [s9] = true) ∧
    (chkP s19 2645 w19 [] = true) := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

private lemma refute_start : CanRefute (mkBase 5 0x524a494 0) := by
  have r0 : CanRefute s0 := chkP_sound parts1.2.2.2.2.1 (List.forall_mem_nil _)
  have r1 : CanRefute s1 := chkP_sound parts2.2.2.1 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_nil _⟩)
  have r2 : CanRefute s2 := chkP_sound parts0.2.2.2.2.1 (List.forall_mem_nil _)
  have r3 : CanRefute s3 := chkP_sound parts3.2.2.1 (List.forall_mem_cons.mpr ⟨r2, List.forall_mem_nil _⟩)
  have r4 : CanRefute s4 := chkP_sound parts2.2.1 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩)
  have r5 : CanRefute s5 := chkP_sound parts1.2.2.2.1 (List.forall_mem_nil _)
  have r6 : CanRefute s6 := chkP_sound parts0.2.2.2.1 (List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩)
  have r7 : CanRefute s7 := chkP_sound parts2.1 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩)
  have r8 : CanRefute s8 := chkP_sound parts2.2.2.2.1 (List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩)
  have r9 : CanRefute s9 := chkP_sound parts2.2.2.2.2.1 (List.forall_mem_nil _)
  have r10 : CanRefute s10 := chkP_sound parts3.2.2.2.2.1 (List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩)
  have r11 : CanRefute s11 := chkP_sound parts3.1 (List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩)
  have r12 : CanRefute s12 := chkP_sound parts3.2.2.2.1 (List.forall_mem_cons.mpr ⟨r11, List.forall_mem_nil _⟩)
  have r13 : CanRefute s13 := chkP_sound parts0.1 (List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_nil _⟩⟩)
  have r14 : CanRefute s14 := chkP_sound parts1.2.2.2.2.2.1 (List.forall_mem_nil _)
  have r15 : CanRefute s15 := chkP_sound parts1.2.2.1 (List.forall_mem_cons.mpr ⟨r14, List.forall_mem_nil _⟩)
  have r16 : CanRefute s16 := chkP_sound parts0.2.2.2.2.2 (List.forall_mem_nil _)
  have r17 : CanRefute s17 := chkP_sound parts0.2.2.1 (List.forall_mem_cons.mpr ⟨r16, List.forall_mem_nil _⟩)
  have r18 : CanRefute s18 := chkP_sound parts3.2.1 (List.forall_mem_cons.mpr ⟨r15, List.forall_mem_cons.mpr ⟨r17, List.forall_mem_nil _⟩⟩)
  have r19 : CanRefute s19 := chkP_sound parts3.2.2.2.2.2 (List.forall_mem_nil _)
  have r20 : CanRefute s20 := chkP_sound parts1.2.1 (List.forall_mem_nil _)
  have r21 : CanRefute s21 := chkP_sound parts2.2.2.2.2.2 (List.forall_mem_nil _)
  have r22 : CanRefute s22 := chkP_sound parts0.2.1 (List.forall_mem_nil _)
  have r23 : CanRefute s23 := chkP_sound parts1.1 (List.forall_mem_cons.mpr ⟨r19, List.forall_mem_cons.mpr ⟨r20, List.forall_mem_cons.mpr ⟨r21, List.forall_mem_cons.mpr ⟨r22, List.forall_mem_nil _⟩⟩⟩⟩)
  have r24 : CanRefute s24 := chkP_sound parts1.2.2.2.2.2.2 (List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r18, List.forall_mem_cons.mpr ⟨r23, List.forall_mem_nil _⟩⟩⟩⟩)
  rw [stEq_eq (a := mkBase 5 0x524a494 0) (b := s24) (by decide +kernel)]
  exact r24

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  obtain ⟨ps, hp⟩ := exists_stream refute_start
  refine ⟨[ps], ?_⟩
  unfold checkOrbits orbits5Hi orbits5Hi_0
  simp [hp]
