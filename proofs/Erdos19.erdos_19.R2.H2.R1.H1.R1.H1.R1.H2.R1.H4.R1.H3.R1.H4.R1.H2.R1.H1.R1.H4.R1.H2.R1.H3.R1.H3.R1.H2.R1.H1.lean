import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkOrbits mkBase orbits3 orbits5 orbits6
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open E19K6Cert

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
    ∀ f tail, ts.length ≤ f → runStep (fun _ => false) f s (ts ++ tail) = some tail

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

private abbrev noL : State → Bool := fun _ => false

private lemma good_AW {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
    (s : State) (a c : Nat) : ∀ (rem seenW : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchAW step s a c rem seenW ts)
        (fun f ts => runBranchAW (fun t ts => runStep noL f t ts) s a c rem seenW ts)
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
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
    (a : Nat) : ∀ (rem : Nat) (cur : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchE step a rem cur ts) (fun f ts => runBranchE (fun t ts => runStep noL f t ts) a rem cur ts)
  | 0, _, _, h => by simpa only [runBranchE] using good_leaf h
  | rem + 1, cur, ts, h => by
    unfold runBranchE; dsimp only
    refine good_ite (fun _ => good_E hs a rem cur ts h) fun _ => ?_
    refine good_seq (hs (State.mk (State.m cur) (or12 (State.rYes cur) a (11 - rem)) (State.rNo cur)
      (State.uYes cur) (State.uNo cur) (State.rdLo cur) (State.rdHi cur) (State.aMask cur) (State.aNo cur)
      (State.aNbr cur) (State.aForb cur) (State.acCnt cur) (State.cap8 cur) (State.aEdges cur)) ts h)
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

private lemma good_AC {st1 : State → List Nat → Option (List Nat)} {st2 : Nat → State → List Nat → Option (List Nat)}
    {r1 : State → Nat → Nat → List Nat → Option (List Nat)} {r2 : Nat → State → Nat → Nat → List Nat → Option (List Nat)}
    (hr : ∀ s x y ts, (∀ t ∈ ts, t < 1048576) → Good (r1 s x y ts) (fun f ts => r2 f s x y ts))
    (s : State) (v w0 rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runMatchRemAC st1 s v w0 rv rc r1 rem seen ts) (fun f ts => runMatchRemAC (st2 f) s v w0 rv rc (r2 f) rem seen ts)
  | 0, _, _, h => by simpa only [runMatchRemAC] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runMatchRemAC; dsimp only
    refine good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ => good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ => ?_
    cases addAEdge s v w0 (5 - rem) with
    | none => exact good_AC hr s v w0 rv rc rem _ ts h
    | some ns =>
      exact good_bind (hr ns (rv - (1 <<< w0)) (rc - (1 <<< (5 - rem))) ts h) (fun ts' h' => good_AC (st2 := st2) hr s v w0 rv rc rem (seen ||| (1 <<< (5 - rem))) ts' h')
        (fun f ts ts' hx => by simp only [hx])

private lemma good_AWm {st1 : State → List Nat → Option (List Nat)} {st2 : Nat → State → List Nat → Option (List Nat)}
    {r1 : State → Nat → Nat → List Nat → Option (List Nat)} {r2 : Nat → State → Nat → Nat → List Nat → Option (List Nat)}
    (hr : ∀ s x y ts, (∀ t ∈ ts, t < 1048576) → Good (r1 s x y ts) (fun f ts => r2 f s x y ts))
    (s : State) (v c rv nc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runMatchRemAW st1 s v c rv nc r1 rem seen ts) (fun f ts => runMatchRemAW (st2 f) s v c rv nc (r2 f) rem seen ts)
  | 0, _, _, h => by simpa only [runMatchRemAW] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runMatchRemAW; dsimp only
    refine good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ => good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ =>
      good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ => ?_
    cases addAEdge s v (11 - rem) c with
    | none => exact good_AWm hr s v c rv nc rem _ ts h
    | some ns =>
      exact good_bind (hr ns (rv - (1 <<< (11 - rem))) nc ts h) (fun ts' h' => good_AWm (st2 := st2) hr s v c rv nc rem (seen ||| (1 <<< (11 - rem))) ts' h')
        (fun f ts ts' hx => by simp only [hx])

section
variable {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
include hs

private lemma good_A (v : Nat) : ∀ (fuel : Nat) (s : State) (rv rc : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runMatchRemA step v fuel s rv rc ts) (fun f ts => runMatchRemA (fun t ts => runStep noL f t ts) v fuel s rv rc ts)
  | 0, s, _, rc, ts, h => by unfold runMatchRemA; exact good_nr fun _ => hs s ts h
  | fuel + 1, s, rv, rc, ts, h => by
    unfold runMatchRemA; dsimp only
    exact good_ite (fun _ => hs s ts h) fun _ => good_ite
      (fun _ => good_AC (r2 := fun f ns rV rC ts' => runMatchRemA (fun t ts => runStep noL f t ts) v fuel ns rV rC ts')
        (st2 := fun f t ts => runStep noL f t ts) (fun ns x y ts' h' => good_A v fuel ns x y ts' h') s v _ rv rc 6 0 ts h)
      (fun _ => good_AWm (r2 := fun f ns rV rC ts' => runMatchRemA (fun t ts => runStep noL f t ts) v fuel ns rV rC ts')
        (st2 := fun f t ts => runStep noL f t ts) (fun ns x y ts' h' => good_A v fuel ns x y ts' h') s v _ rv _ 12 0 ts h)

private lemma good_TY (s : State) (v c x rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTY step s v c x rv rc rem seen ts) (fun f ts => runBranchTY (fun t ts => runStep noL f t ts) s v c x rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTY] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTY; dsimp only
    refine good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ => ?_
    generalize hq : runMatchRemA step v 4 _ _ _ ts = q
    refine good_bind (k := fun ts' => runBranchTY step s v c x rv rc rem (seen ||| (1 <<< (11 - rem))) ts')
      (hq ▸ good_A hs v 4 _ _ _ ts h) (fun ts' h' => good_TY s v c x rv rc rem _ ts' h') (fun f ts ts' hx => by simp only [hx])

private lemma good_TX (s : State) (v c rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTX step s v c rv rc rem seen ts) (fun f ts => runBranchTX (fun t ts => runStep noL f t ts) s v c rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTX] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTX; dsimp only
    refine good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ => ?_
    exact good_bind (good_TY hs s v c (11 - rem) rv rc 12 0 ts h) (fun ts' h' => good_TX s v c rv rc rem (seen ||| (1 <<< (11 - rem))) ts' h')
      (fun f ts ts' hx => by simp only [hx])

private lemma good_TC (s : State) (v rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTC step s v rv rc rem seen ts) (fun f ts => runBranchTC (fun t ts => runStep noL f t ts) s v rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTC] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTC; dsimp only
    refine good_ite (fun _ => good_TC s v rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TC s v rv rc rem _ ts h) fun _ => ?_
    exact good_bind (good_TX hs s v (5 - rem) rv rc 12 0 ts h) (fun ts' h' => good_TC s v rv rc rem (seen ||| (1 <<< (5 - rem))) ts' h')
      (fun f ts ts' hx => by simp only [hx])
end

private lemma run_sub {ok : State → Bool} (hok : ∀ s, ok s = true → CanRefute s) :
    ∀ (f : Nat) (s : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runStep ok f s ts) (fun f ts => runStep noL f s ts)
  | 0, _, _, _ => by intro rest hr; simp [runStep] at hr
  | _ + 1, _, [], _ => by intro rest hr; simp [runStep] at hr
  | f + 1, s, tok :: rs, h => by
    have htok := h tok (by simp)
    have hrs : ∀ t ∈ rs, t < 1048576 := fun t ht => h t (by simp [ht])
    have ih := fun s' => run_sub hok f s' rs hrs
    by_cases h24 : (tok &&& 31) = 24
    · intro rest hr
      rw [runStep] at hr; dsimp only at hr; rw [h24] at hr
      by_cases ho : ok s = true
      · rw [if_pos ho] at hr; injection hr with hr; subst hr
        exact ⟨hok s ho, hrs⟩
      · rw [if_neg ho] at hr; cases hr
    -- a step that is not a leaf: keep the token
    suffices hb : Good (runStep ok (f + 1) s (tok :: rs)) (fun g ts => runStep noL (g + 1) s (tok :: ts)) by
      intro rest hr
      obtain ⟨⟨out, hl, hrun⟩, hg⟩ := hb rest hr
      refine ⟨⟨tok :: out, fun t ht => ?_, fun g tail hle => ?_⟩, hg⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact htok
        · exact hl t ht
      · cases g with
        | zero => simp at hle
        | succ g => exact hrun g tail (by simpa using hle)
    simp only [runStep]
    generalize (tok &&& 31) = op at h24 ⊢
    have hL := good_leaf hrs
    split
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact ih _
    · exact good_nl fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · exact good_nl fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => ih _
    · refine good_nl fun _ => good_nl fun _ => ?_
      refine good_seq (good_AW (run_sub hok f) s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15) 12 0 rs hrs) (fun ts' h' => run_sub hok f (setANoSameC s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15)) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        split at hr
        · cases hr
        · rename_i ts' hx; exact ⟨ts', hx, hr⟩
    · exact good_nl fun _ => good_E (run_sub hok f) _ 12 s rs hrs
    · exact good_nl fun _ => good_nl fun _ => good_nl fun _ => good_nl fun _ => ih _
    · exact good_nl fun _ => good_nl fun _ => good_ite (fun _ => hL) fun _ =>
        good_nl fun _ => good_nl fun _ => good_nr fun _ => hL
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => good_nl fun _ => good_nr fun _ => hL
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => good_nl fun _ => good_nl fun _ => ih _
    · refine good_nl fun _ => ?_
      refine good_seq (ih (setRdLo s ((tok >>> 5) &&& 15) 6)) (fun ts' h' => run_sub hok f (setRdHi s ((tok >>> 5) &&& 15) 5) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        split at hr
        · cases hr
        · rename_i ts' hx; exact ⟨ts', hx, hr⟩
    · exact good_nl fun _ => good_TC (run_sub hok f) s _ _ _ 6 0 rs hrs
    · exact absurd rfl h24
    · exact good_none

private def okL (l : List State) (s : State) : Bool := l.any fun t => decide (s = t)

/-- the check of one part: stream `(n, w)` refutes `s`, and its leaves are in `l` -/
private def chkP (s : State) (n : Nat) (w : List Nat) (l : List State) : Bool :=
  let ts := unpackStream n w
  match runStep (okL l) ts.length s ts with
  | some [] => true
  | _ => false

private lemma chkP_sound {s : State} {n : Nat} {w : List Nat} {l : List State}
    (h : chkP s n w l = true) (hl : ∀ t ∈ l, CanRefute t) : CanRefute s := by
  unfold chkP at h; dsimp only at h
  have hok : ∀ t, okL l t = true → CanRefute t := by
    intro t ht
    obtain ⟨u, hu, he⟩ := List.any_eq_true.mp ht
    have he' : t = u := of_decide_eq_true he
    exact he' ▸ hl u hu
  cases hr : runStep (okL l) (unpackStream n w).length s (unpackStream n w) with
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

private lemma exists_orbits (m : Nat) : ∀ l : List (Nat × Nat), (∀ s ∈ l.map (fun o => mkBase m o.1 o.2), CanRefute s) →
    ∃ certs : List PackedStream, checkOrbits m l certs = true
  | [], _ => ⟨[], rfl⟩
  | o :: l, h => by
    obtain ⟨ps, hp⟩ := exists_stream (h (mkBase m o.1 o.2) (by simp))
    obtain ⟨cs, hc⟩ := exists_orbits m l fun t ht => h t (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ht)
    refine ⟨ps :: cs, ?_⟩
    unfold checkOrbits at hc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hp, hc.1, hc.2]

private def s0 : State := State.mk 3 4725826092289617023102 11157179742340254441579219321024099727191937 2604648981005097303292 197379 48989808566 58902407606 2379774100696608014392 1143492092887047 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 3), (0, 10, 4), (0, 11, 5)]
private def w0 : List Nat := [
  0x60108c00a300106c017440172a014ca010ca00eca00caa000060304c0104c012cb00c4b0122a00a0a0080a00007000060106c00830000060013100c0c0124b0122a00006001310084a0000600051,
  0x8c000250008c000200000100006000ac0003200006000330000600033000060023000c4b0008c00030001400108c000250108c000c0000060106c0302c0102c012cb00c4b0122a00a0a0080a00007,
  0x122a00a0a0080a00007000060106c00a30001600106c0002000160000060106c0102c0172b0164b0122a00a0a0080a00007000060008c00140000060104c0152b0144b0122a00a0a0080a0000700006,
  0x80a00007000060008c000250008c0002000033000060000100006000ac000320000600033000060023000c4b0008c000300106c017440152a016ca010ca00eca00caa000060302c0102c012cb00c4b,
  0x6001310080c00006001310000600131012aa0000600020001400106c0002000160000060102c0172b0164b0122a00a0a0080a00007000060008c00140000060106c0104c0152b0144b0122a00a0a,
  0x12ca012aa000060106c012c4012aa00c4b0080a0060a00007000060106c00a30001600106c000010130a012ea012ca012aa000060106c012c4012aa00c4b0080a0060a00007000060106c008300080c,
  0x7000060172a012ea012ca012aa000060104c0080c0000600e44000060081500c0a00a0a0080a0060a00007000060152a012ea012ca012aa000060102c0080c00020001400106c000010130a012ea,
  0x80a0060a00007000060008c000010008c000300304c0104c00c4b000060106c008300080c00006001310080c0000600120001200104c0102c0080c0000600e44000060081500c0a00a0a0080a0060a,
  0x104c0130a012ea012aa000060106c00020010540102c008150172b0130a012ea012aa0122a0080a0060a00007000060008c010740544c0104c01035008150152b0130a012ea014cb012aa0144b0122a,
  0x940544c0104c0302c01035008150152b0130a012ea012aa0122a0080a0060a00007000060008c000010008c000300302c0102c00c4b000060106c00a30001600106c00001000060080c0152a00006,
  0x80c0000600020001400106c00001000060080c0172a000060102c0130a012ea012aa000060106c00020010540102c008150172b0130a012ea016cb012aa0164b0122a0080a0060a00007000060008c,
  0x60080c0152a000060104c0130a012ea012ca000060106c012c400c4b00a0a0080a0060a00007000060106c008300080c00006001310080c000060013100006001200012000120001200104c0102c,
  0x120001200104c0102c0080c0000600020001400106c00001000060080c0172a000060102c0130a012ea012ca000060106c012c400c4b00a0a0080a0060a00007000060106c00a30001600106c00001,
  0x160000060104c0102c0080c0174a0172a000060304c0104c00c4b0162b0142b00a0a0080a0060a00007000060106c00830000060124a001200012000120000060104c0102c0080c000060012000120,
  0xac0000600001000ac000060023000c4b0008c00030001400108c000200148c0108c000250108c00001000060106c0302c0102c00c4b0162b0142b00a0a0080a0060a00007000060108c00a300106c,
  0x200016000006000b50106c0102c016cb0164b0142b00c0a00a0a0080a0060a0000700006000ac0000600140000060104c014cb0144b0162b00c0a00a0a0080a0060a0000700006000ac0000600020,
  0x106c0102c0164b0142b00a0a0080a0060a00007000060008c000e0000060008c0102c0150a014ea014ca014aa000060104c0144b0162b00a0a0080a0060a00007000060008c000200008c000250008c,
  0xc4b0008c000300106c00140000060104c0102c0080c0174a0152a000060302c0102c00c4b0162b0142b00a0a0080a0060a00007000060106c00a30001600106c000200146c0106c000200016000006,
  0x142b00c0a00a0a0080a0060a0000700006000ac000060014000006000b50106c0104c014cb0144b0162b00c0a00a0a0080a0060a0000700006000ac0000600020000ac0000600001000ac0000600230,
  0x60102c0164b0142b00a0a0080a0060a00007000060008c00140000060106c0104c0144b0162b00a0a0080a0060a00007000060008c000200008c000250008c0002000160000060102c016cb0164b,
  0x6c00070000a0000060284c0104c0282c0102c012ab00a4b0162b0142b0080a0000700006000b60000600020001400106c000200146c0106c00020000e0000060008c0104c0170a016ea016ca016aa,
  0x60104b0008c000c0000950304c0104c0302c0102c012cb00c4b000060008c00030000060080a000070000600e4a000f100e2a00006000f10006c000600046c0006c000600046c0006c000600046c,
  0x60104b0008c000000048c0388c0008c00230001600008c001400008c00100000060008c008150080c0130a012ca012aa000060104c0102c000f2000060008c00100000060104c0102c0130a010aa,
  0x60104b0008c000c000006000950304c0104c0302c0102c012cb00ecb00c4b000060008c00030000070000600020001600008c001400008c000f3000060008c00100000060104c0102c0130a010aa,
  0x8c000c000006000950304c0104c0302c0102c012eb012cb00ecb00c4b000060048c0008c00230001600008c001400008c001200104c0102c012eb000060008c00100000060104c0102c0130a010aa,
  0xec400eaa00c4b00e2a0080a00007000060108c00830000f100006000f10000600020001600008c001400008c001200104c0102c012eb000060008c00100000060104c0102c0130a010aa000060104b,
  0x20001400108c012e400eaa00e2a0080a00007000060108c000250108c00ec400eaa00c4b00e2a0080a00007000060108c00a30001600108c012e400eaa00e2a0080a00007000060108c000250108c,
  0x174b0172b0152b0164b0144b0000600c8c0080a000f200007000060104c0102c00006000e0001200000600c950174b0172b0152b0164b0144b0000600c8c0080a000f200007000060104c0102c00006,
  0xc2b0080a00007000060088c000a00088c0045000e4a000e0000e0000e000140000060174b0172b0152b0164b0144b0000600c8c0080a000f200007000060104c0102c00006000e0000e00012000c95,
  0x65000160000060080c016eb00e4a0162b0142b0080a00007000060088c00140000060080c014eb00e4a0162b0142b0080a00007000060088c001200088c00001000060080c00ecb00e4a0162b0142b,
  0x7000060088c000e00088c0080c0000600e4a0162b0142b0080a00007000060088c000250088c000e00088c0080c0102a0000600e4a0162b0142b00c2b0080a00007000060088c000a000c8c0088c,
  0x8c000010008c00c2a00006000c0000060304c0104c0302c0102c012cb00c4b000060048c0008c0102a00006000300162b0142b000070000600040000e00088c0080c0000600e4a0162b0142b0080a,
  0x8c000c0000060304c0104c0302c0102c012cb00c4b000060048c0008c0102a0000600230001600008c001400008c000e0000060008c008150080c0130a012ea012ca012aa000060104c0102c00006,
  0x102c0080c0000600020001600008c001400008c000e0000060008c008150080c0130a012ea012ca012aa000060104c0102c000060008c000010008c00c2a00006000e0000950104c0102c012eb00006,
  0xc2b000060008c000a00008c000500162b0142b000070000600131000e0000e0000e0000e00000600140000060174b0172b0152b0164b0144b0000600c8c0162b0142b0080a000f200007000060104c,
  0xe00006c0080c00e2b000060008c000c00080c016cb014cb00c2b000060008c000a00008c00250001600080c0174b000060008c001200008c000e00080c00e2b000060008c000c00080c016cb014cb,
  0x104c0102c0080c0174a0172a000060304c0104c012aa00c4b0162b0142b0080a00007000060108c008300000600040001600080c0174b000060008c001400080c0174b000060008c00006001200008c,
  0x10ac000e0000060108c0102c012aa0162b0142b00a0a0080a0000700006010ac00025010ac00001000060108c0302c0102c012aa00c4b0162b0142b0080a0000700006010ac00a300108c0016000006,
  0x6000cc0000600140000060104c0152b012aa0126a0144b0162b0080a0000700006000cc0000600025000cc000060002500c4b000cc0000600230000ac00025000ac0002500c4b000ac0003000140,
  0x12aa0162b0142b00a0a0080a00007000060108c0002000160000060108c0102c012aa0164b0142b0080a0000700006000ac00020000e0000060108c0102c0172b012aa0126a0164b0142b0080a00007,
  0x2500c4b000ac000300108c00140000060006c0104c0102c0080c0174a0152a000060302c0102c012aa00c4b0162b0142b0080a00007000060108c00a30001600108c01744016ca0164a000060104c,
  0x164b0142b0080a0000700006000cc00006000e0000060108c0104c0152b012aa0126a0144b0162b0080a0000700006000cc0000600025000cc000060002500c4b000cc0000600230000ac00025000ac,
  0x162b0142b00a0a0080a00007000060108c00020000a0000ac0104c0172a0170a016ea016ca016aa000060102c012aa0164b0142b0080a0000700006000ac0002000160000060102c0172b012aa0126a,
  0x2500c4b000ac000300108c012c40126a00c4b0162b0142b0080a00007000060108c008300080c00006001310080c00006001310080c0000600020001400108c01744014ca0144a000060102c012aa,
  0xc4b000ac002300014000006000ac010950108c010550102c008150152b012ea012ca0126a0164b0142b0080a0000700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac,
  0x142b0080a0000700006000ac0014000006000b5010950104c0152b012ea012ca0126a0144b0162b0080a0000700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac00025,
  0xa30001600108c015240144b00006010950104c0130a012ea012ca0162b0142b00c0a0080a00007000060108c000200014000006000ac010950108c010550102c008150152b012ea012ca0126a0164b,
  0x126a0164b0142b0080a0000700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac0002500c4b000ac000300108c012c40126a00c4b0162b0142b0080a00007000060108c,
  0x104c0102c0080c0000600020001400108c017240164b00006010950102c0130a012ea012ca0162b0142b00c0a0080a00007000060108c000200016000006000ac01095010550102c0172b012ea012ca,
  0x500162b0142b0000700006001310012000120015240164b0144b0162b0142b0080a00007000060104c0102c0080c0000600120001200012001524012ca0164b0144b0162b0142b0080a0000700006,
  0x8c000c00080c016cb014cb00c2b000060008c000a00008c00250001400080c0174b000060008c001200008c000e00080c00e2b000060008c000c00080c016cb014cb00c2b000060008c000a00008c,
  0x60304c0104c012aa00c4b0162b0142b0080a00007000060108c008300000600040001600080c0174b000060008c00006001400080c0174b000060008c001200008c000e00006c0080c00e2b00006,
  0x162b0142b00a0a0080a0000700006010ac00025010ac00001000060108c0302c0102c012aa00c4b0162b0142b0080a0000700006010ac00a300108c00160000060006c0104c0102c0080c0174a0172a,
  0x152b012aa0126a0144b0162b0080a0000700006000cc0000600025000cc000060002500c4b000cc0000600230000ac00025000ac0002500c4b000ac0003000140010ac000e0000060108c0102c012aa,
  0x152a0150a014ea014ca014aa000060104c012aa0144b0162b0080a0000700006000ac00020000e0000060108c0102c0172b012aa0126a0164b0142b0080a0000700006000cc0000600140000060104c,
  0x60302c0102c012aa00c4b0162b0142b0080a00007000060108c00a30001600108c01744016ca0164a000060104c012aa0162b0142b00a0a0080a00007000060108c00020000a0000ac0102c0172b,
  0x12aa0126a0144b0162b0080a0000700006000cc0000600025000cc000060002500c4b000cc0000600230000ac00025000ac0002500c4b000ac000300108c00140000060104c0102c0080c0174a0152a,
  0x108c0002000140000060108c0104c012aa0144b0162b0080a0000700006000ac0002000160000060102c0172b012aa0126a0164b0142b0080a0000700006000cc00006000e0000060108c0104c0152b,
  0x126a00c4b0162b0142b0080a00007000060108c008300080c00006001310080c00006001310080c0000600020001400108c01744014ca0144a000060102c012aa0162b0142b00a0a0080a0000700006,
  0x14000006000b5010950104c0152b012ea012ca0126a0144b0162b0080a0000700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac0002500c4b000ac000300108c012c4,
  0x6000ac0014000006000b5010950104c0152b012ea012ca0126a0144b0162b0080a0000700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac0002500c4b000ac00230,
  0x144b00006010950104c0130a012ea012ca0162b0142b00c0a0080a00007000060108c000200010000006000ac010950108c0006c010550102c008150152b012ea012ca0126a0164b0142b0080a00007,
  0x700006000ac012e4012ca00e4b0162b0142b0080a0000700006000ac00001000ac0002500c4b000ac000300108c012c40126a00c4b0162b0142b0080a00007000060108c00a30001600108c01524,
  0x1400108c017240164b00006010950102c0130a012ea012ca0162b0142b00c0a0080a00007000060108c000200014000006000b5010950108c0104c008150172b012ea012ca0126a0144b0162b0080a,
  0x600012000120015240164b0144b0162b0142b0080a00007000060104c0102c0080c0000600120001200012001524012ca0164b0144b0162b0142b0080a00007000060104c0102c0080c0000600020,
  0x160000060104c0102c0080c0174a0172a000060162b0142b00a0a0080a0060a00007000060304c0104c012ca00c4b000060106c008300080c00006001310080c00006001310080c000060013100006,
  0x12ca012aa000060106c00020000250106c0102c0164b000060008c000250104c0144b000060008c00001000060104c0130a012ea012ca012aa000060008c000010008c0002500c4b0008c000300106c,
  0x140000060104c0102c0080c0174a0152a000060162b0142b00a0a0080a0060a00007000060302c0102c012ca00c4b000060106c00a30001600106c00001000060080c0152a000060104c0130a012ea,
  0x12ca012aa000060106c00020000250102c0164b000060008c000250106c0104c0144b000060008c00001000060102c0130a012ea012ca012aa000060008c000010008c0002500c4b0008c000300106c,
  0x60172a0152a000060104c0102c0080c0000600120001200012000002000060172a0152a012ca000060104c0102c0080c0000600020001400106c00001000060080c0172a000060102c0130a012ea,
  0x106c008300000600c0c0122a00006001310104a000060005100e4a000060005100c4a000060012000120001200000600002000060172a0152a012ca000060104c0102c0080c00006001200012000002,
  0x300102c000060146c0106c000c0000060146c0106c00a30001600106c0002000001000060008c00001000060008c00001000060008c000c00008c000300104c000060146c0106c000c0000060146c,
  0x1000060008c000c00008c00030000060146c0106c000c0000060146c0106c0083000006001310000600020001400106c0002000001000060008c00001000060008c00001000060008c000c00008c,
  0x60106c0102c00e4a0142b00c0a00a0a0080a00007000060008c010340102c008150172b0152a014aa0148a000060008c000060104c00e4a0162b00c0a00a0a0080a00007000060008c000450008c,
  0x60146c0106c000c0000060146c0106c00a30001600106c00001000060104c0102c0174a016ca000060104c0128a0162b0142b00c0a00a0a0080a00007000060106c0002001074010550104c0172a,
  0xe4a0142b00c0a00a0a0080a00007000060008c010340102c008150172b0152a000060106c0104c00e4a0162b00c0a00a0a0080a00007000060008c000450008c00001000060008c000c00008c00030,
  0x600020001400106c00001000060104c0102c0174a014ca000060102c0128a0162b0142b00c0a00a0a0080a00007000060106c0002001074010550104c0172a016aa0168a000060008c000060102c,
  0x60146c0106c00a30001600106c00140000060080c0174b0152a000060104c0162b0142b00c0a00a0a0080a00007000060106c00045000060146c0106c000c0000060146c0106c00830000060080c,
  0xc0a00a0a0080a00007000060104c0102c0080c0000600020001400106c00160000060080c0174b0172a000060102c0162b0142b00c0a00a0a0080a00007000060106c00045000060146c0106c000c0,
  0xa30001600106c000450104c012aa0128a000060106c00025000060146c0106c000c0000060146c0106c00830000060080c00006001310000600131000060012000120015240104a00e4a0162b0142b,
  0x25000060146c0106c00045000060146c0106c000c0000060146c0106c008300080c0000600020001400106c000450102c012aa0128a000060106c00025000060146c0106c000c0000060146c0106c,
  0x172a000060102c012aa0128a000060106c00025000060146c0106c00045000060146c0106c000c0000060146c0106c00a30001600106c00001000060080c0152a000060104c012aa0128a000060106c,
  0xa30001600106c00001000060080c0152a000060104c0128a000060106c00045000060146c0106c000c0000060146c0106c00830000060080c00006001200012000020001400106c00001000060080c,
  0x6001200012000002000060172a0152a000060104c0102c0080c0000600020001400106c00001000060080c0172a000060102c0128a000060106c00045000060146c0106c000c0000060146c0106c,
  0x102b000060006c000800046c0006c000500162b0142b00c0a00a0a0080a0000700006001310122b000060124a000060012000120001200000600001000060172a0152a012ca000060104c0102c0080c,
  0x104c0170a016ea016ca000060174b0172b000060006c00100000060006c010350102c0150a014ea014ca000060174b0152b000060006c01054010350174b0172b0152b0170a0150a010ca000060080c,
  0x6c00030000060080c012ca00006001310002500006010ca00eca00006016cb014cb012cb0162b0142b00c2b00a0a0080a0060a0000700006000d60000600131000060004000100000060006c01055,
  0x172a0150a014aa0148a000060104c0162b00c0a00a0a0080a0060a00007000060006c000200006c000250006c000010102a00006000060162b0142b00c0a00a0a0080a0060a00007000060006c000c0,
  0x6000c00006c000300080c00006001310080c0000600020000800006c0104c0080c0152a0170a016aa0168a000060102c0142b00c0a00a0a0080a0060a00007000060006c000800006c0102c0080c,
  0xc0000060148c0108c0000600830001600008c001400008c0000003c8c0008c00001000060008c00c2a00006000c00048c0008c0000600230000060162b0142b00a0a0080a0060a00007000060006c,
  0x83000001000060008c00001000060008c000200008c00001000060008c00006000c00008c002300006c00020000200108c010550174b000f20000600020010950108c00001000060108c00c2a00006,
  0x80a0060a00007000060006c0000100006000750104c00e4a0162b00a0a0080a0060a00007000060006c000200006c00020001600108c000200108c00001000060148c0108c000c0000060148c0108c,
  0x80a0060a00007000060080c0172a0010000006010550104c016ca000060104c00e4a0162b00a0a0080a0060a00007000060080c0152a000060002000001000060006c010550102c00e4a0142b00a0a,
  0x7000060080c0172a00001000060104c016ca000060104c0162b00a0a0080a0060a00007000060080c0152a00006001310080c000060010000006010350102c014ca000060102c00e4a0142b00a0a,
  0x86c0002000c6c0486c0086c0002004c6c00c6c0486c0086c00450000060080c012ca000060012000002000060080c0172a0152a0000600001000060102c014ca000060102c0142b00a0a0080a0060a,
  0x10350174a0170a016ea000060142b00c0a00a0a0080a0060a00007000060486c0086c00100000060086c01055010350102c0174a0150a014ea000060162b00c0a00a0a0080a0060a00007000060486c,
  0x80a0060a00007000060086c0002000001000060008c00001000060008c000200008c000010000600001000c00008c000300086c000a000c6c0086c0008000c6c0086c0065000100000060086c0104c,
  0x86c004500080c000060004000140000060086c0104c0174a000060172b0162b0142b00c0a00a0a0080a0060a00007000060086c00160000060086c0102c0174a000060152b0162b0142b00c0a00a0a,
  0xa0a0080a0060a00007000060486c0086c001600000601055010350080c0174b0172a00e4a0162b00c0a00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c0002004c6c00c6c0486c,
  0x142b00c0a00a0a0080a0060a000070000600001000060008c00006000c00008c000300086c000a000c6c0086c0008000c6c0086c00650001400000601055010350080c0174b0152a00e4a0142b00c0a,
  0x60086c0016001055010350080c0172a000060152b00e4a0162b0142b00c0a00a0a0080a0060a00007000060086c0002000001000060008c00001000060008c000200008c000250000600e4a0162b,
  0x106c000200106c00930000060080c012ca00006001200012000002000060080c0172a0152a00006000400014001055010350080c0152a000060172b00e4a0162b0142b00c0a00a0a0080a0060a00007,
  0x106c0080c0172a0152a0000600160000060146c0106c0080c0172a0152a0000600160000060104c0102c0080c0174a0172a000060104c0162b0142b00c0a00a0a0060a00007000060106c0000600060,
  0x140000060104c0102c0080c0174a0152a000060102c0162b0142b00c0a00a0a0060a00007000060106c00006000600106c000200106c00b3000002000060106c0080c0152a0162b000060000100006,
  0x120001200000600002000060080c0172a0152a000060012000002000060106c0080c0172a0142b0000600001000060106c0080c0172a0152a0000600140000060146c0106c0080c0172a0152a00006,
  0xac00140000ac00025000ac0000100006000ac000c0000ac000300008c000800048c0008c000500080c0162b000060086c001200086c0008000c6c0086c004500142b000060142c0144a0000600120,
  0x80a0060a00007000060008c0002000020000ac00140000ac00025000ac00094010550080c0174b0170b0150b0144a00c0a00a0a0080a0060a00007000060000100006000ac000c0000ac0023000020,
  0xc0000ac000300122b000060008c000800048c0008c000500086c0008000c6c0086c0065000040000800008c0104c01035008150170a016ea016ca012ca000060174b0152b0144a0122b00c0a00a0a,
  0x80a0060a00007000060000100006000ac000c0000ac002300000100006000ac00140000ac000010000600875010350174b0152b0144a0162b00c0a00a0a0080a0060a00007000060000100006000ac,
  0x122b00006000ac000520000600080004ac000ac0005200006002500162b0008c000200000100006000ac00140000ac00020000ac00001000060008c00875010350174b0152b0144a0162b00c0a00a0a,
  0x300008c000800048c0008c000500162b000060086c00040000400002000160000cc00140000cc000010000600001000c0000cc0023000140000cc00020000cc000010000600001000c0000cc00030,
  0xac00025000ac000940086c0080c0174b0150b0144a00c0a00a0a0080a0060a00007000060000100006000ac000c0000ac0023000020000ac00140000ac00025000ac0000100006000ac000c0000ac,
  0x8000c6c0086c004500162b000060144c0164a0004000040000800008c0104c0080c012ca000060174b0172b0152b0144a0122b00c0a00a0a0080a0060a00007000060008c0002000020000ac00140,
  0x60a00007000060000100006000ac000c0000ac0023000160000ac00020000ac00025000ac0000100006000ac000c0000ac000300008c000800048c0008c000500080c0142b000060086c001200086c,
  0x14ca012ca000060174b0172b0164a0122b00c0a00a0a0080a0060a00007000060008c0002000160000ac00020000ac00025000ac0009401055010350080c0174b0170b0150b0164a00c0a00a0a0080a,
  0xc0a00a0a0080a0060a00007000060000100006000ac000c0000ac000300122b000060008c000800048c0008c000500086c0008000c6c0086c0065000040000800008c010550102c008150150a014ea,
  0x8c00875010550174b0172b0164a0142b00c0a00a0a0080a0060a00007000060000100006000ac000c0000ac0023000160000ac0000100006000ac000010000600875010550174b0172b0164a0142b,
  0xcc00020000cc000010000600001000c0000cc000300122b00006000ac000520000600080004ac000ac0005200006002500142b0008c0002000160000ac0000100006000ac00020000ac0000100006,
  0x20000ac00025000ac0000100006000ac000c0000ac000300008c000800048c0008c000500142b000060086c00040000400002000160000cc00140000cc000010000600001000c0000cc0023000160,
  0x80a0060a00007000060008c0002000160000ac00020000ac00025000ac000940086c0080c0174b0170b0164a00c0a00a0a0080a0060a00007000060000100006000ac000c0000ac0023000160000ac,
  0x80a0060a00007000060486c0086c0144c0164a000060002000c6c0486c0086c004500122b000060124a0004000040000800008c0102c0080c012ca000060174b0172b0152b0164a0122b00c0a00a0a,
  0x16ea016ca000060174b0152b0144a0142b00c0a00a0a0080a0060a00007000060486c0086c0142c0144a0000600120000060086c0102c0150a014ea014ca000060174b0172b0164a0162b00c0a00a0a,
  0x6000ac00c2a00006000c0004ac000ac0102a0000600230000060162b0142b00c0a00a0a0080a0060a0000700006000c00008c000300086c0008000c6c0086c0065000120000060086c0104c0170a,
  0x5c6c008750086c010550174b0172b000f20000600020014ac010ac0000100006010ac00c2a00006000c000006014ac010ac0102a00006008300016000006000ac0014000006000ac00020000ac00001,
  0x142b00c0a00a0a0080a0060a00007000060008c008740144c01055010350172b0164a000060104c0144b0162b00c0a00a0a0080a0060a00007000060008c000200008c000250008c0002000020010ac,
  0x120000060086c0102c014ca000060174b0172b0152b0164a0162b0142b00c0a00a0a0080a0060a00007000060086c0144c0164a000060002000874010550142c010350152b0144a000060102c0164b,
  0x4500162b0142b000060144c0142c0164a0144a000060004000120000060086c0104c016ca000060174b0172b0152b0144a0162b0142b00c0a00a0a0080a0060a00007000060086c0142c0144a00006,
  0x174b0172b0152b0164a0144a00c0a00a0a0080a0060a0000700006000c0000ac000300122b000060008c000010008c000800008c000500086c0008000c6c0086c00650001200086c0008000c6c0086c,
  0x20000ac00001000ac008740105501035008150174b0172b0152b0164a0144a00c0a00a0a0080a0060a0000700006000c0000ac0023000160000ac00140000ac00001000ac00874010550103500815,
  0x8c000200008c00001000060008c0003000c2b0046c0006c000800046c0006c000500122b000060124a00006000510104a000060005100e4a000060004000040000400002000160000ac00140000ac,
  0xc00008c00230010540102c014cb012cb0104a00e4a0142b00c0a00a0a0080a0060a00007000060008c000740544c0104c01035016cb012cb0104a00e4a0162b00c0a00a0a0080a0060a0000700006,
  0x12cb0104a00e4a0142b00c0a00a0a0080a0060a00007000060008c000740544c0104c01035016cb012cb0104a00e4a0162b00c0a00a0a0080a0060a00007000060008c000200008c000e00008c00006,
  0x152b00a0a0080a0060a00007000060488c0088c00140000060174b0152b014cb0162b00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c004500142b0006c00020010540102c014cb,
  0x162b00a0a0080a0060a00007000060088c00140000060174b0152b014cb012cb0162b00c2b00a0a0080a0060a00007000060088c0008000c8c0088c00650010340102c0150a014ea014ca000060174b,
  0x488c0088c00160000060174b0172b016cb0142b00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c004500162b0006c00040010340102c0150a014ea014ca000060174b0172b0152b,
  0x160000060174b0172b016cb012cb0142b00c2b00a0a0080a0060a00007000060088c0008000c8c0088c00650010340102c0150a014ea016ca014ca000060174b0172b00a0a0080a0060a0000700006,
  0x106c00830000060017100c0c0122a00006001310142b000060142c0144a000060004000040010340102c0170a016ea016ca014ca000060174b0172b0152b0142b00a0a0080a0060a00007000060088c,
  0x1600106c010740104c010350174b0144a00e4a00c0a00a0a0080a00007000060146c0106c000800080c012aa0128a000060104c0080c000060104c0174b012cb0144a0122a00a0a0080a0000700006,
  0x8c002500006c001200006c00001000060046c0006c000a00046c0006c000800046c0006c00050000060104c000060002000140000060146c0106c00001000060146c0106c000c00106c0000600a30,
  0x7000060104c0102c0080c0000600040000400012000c8c0088c000c00088c00006000a000c8c0088c0008000c8c0088c00450001200008c00001000060048c0008c000a00048c0008c000800048c,
  0x150a014ea000060080c000060080c0174b014cb0144a0162b00c2b00a0a0080a00007000060086c0008000c6c0086c00450000060016000160001600000601744016ca0144a00c0a00a0a0080a0060a,
  0x174b014cb0144a0162b00c2b00a0a0080a00007000060086c0008000c6c0086c00650010340080c0170a016ea016ca000060080c0174b0144a0162b00a0a0080a00007000060086c001200086c01034,
  0x8c00120000060086c0104c016ca000060104c000060008c000e00008c00006000c00008c000300080c000060174b0144a0162b00a0a0080a00007000060086c010340150a014ea000060080c00006,
  0x172a000060104c0174b0152b0144a0162b00a0a0080a0060a00007000060108c00830000060006c0004500c2b0046c0006c000800046c0006c000500000600131000060004000020000200008c00020,
  0xc2b000060088c0008000c8c0088c004500162b0006c0002000140000060148c0108c000200108c00001000060148c0108c000c00108c00a30001600108c000200108c000450108c000800104c0080c,
  0x1000060080c0172a000060102c000060106c00025000060146c0106c000c00106c0000600a300080c0000600040000400004500c2b000060088c0008000c8c0088c00650001200088c000450080c,
  0x8c00001000060008c00001000060008c000300106c000800104c0080c0172a000060174b0152b0144a0162b00a0a0080a0060a00007000060104c012ca000060106c0083000140000060146c0106c,
  0x162b00a0a0080a0060a00007000060104c0102c0080c0000600020001600106c00001000060080c000060104c012ca0128a000060106c012ca00020000250106c0102c000060008c001400008c00045,
  0xc0c0122a00006001310162b000060144c0164a0012000120001200000601524012ca0104a00e4a0162b00c0a00a0a0080a0060a00007000060104c0102c0080c000060012000120015240104a00e4a,
  0x80c012aa0128a000060102c0080c000060102c0174b012cb0164a0122a00a0a0080a00007000060106c00a3000160000060146c0106c00001000060146c0106c000c00106c00006008300000600151,
  0x6c00001000060046c0006c000a00046c0006c000800046c0006c00050000060102c0000600020001400106c01074010550102c0174b0164a00e4a00c0a00a0a0080a00007000060146c0106c00080,
  0x80c0000600040000400012000c8c0088c000c00088c00006000a000c8c0088c0008000c8c0088c00450001200008c00001000060048c0008c000a00048c0008c000800048c0008c002500006c00120,
  0x60080c0174b016cb0164a0142b00c2b00a0a0080a00007000060086c0008000c6c0086c00450000060014000140001400000601744014ca0164a00c0a00a0a0080a0060a00007000060104c0102c,
  0xa0a0080a00007000060086c0008000c6c0086c00650010340102c0080c0150a014ea014ca000060080c0174b0164a0142b00a0a0080a00007000060086c001200086c010540170a016ea000060080c,
  0x14ca000060102c000060008c000e00008c00006000c00008c000300080c000060174b0164a0142b00a0a0080a00007000060086c010540170a016ea000060080c000060174b016cb0164a0142b00c2b,
  0x200108c00001000060148c0108c000c00108c00830000060006c0004500c2b0046c0006c000800046c0006c000500000600131000060004000020000200008c000200008c00120000060086c0102c,
  0x88c004500142b0006c00020001400108c000200108c000450108c000800102c0080c0152a000060102c0174b0172b0164a0142b00a0a0080a0060a00007000060108c00a3000160000060148c0108c,
  0x104c000060106c00025000060146c0106c000c00106c00006008300080c0000600040000400004500c2b000060088c0008000c8c0088c00650001200088c000450080c00c2b000060088c0008000c8c,
  0x60008c000300106c000800102c0080c0152a000060174b0172b0164a0142b00a0a0080a0060a00007000060102c012ca000060106c00a3000160000060146c0106c00001000060080c0152a00006,
  0x60104c0102c0080c0000600020001400106c00001000060080c000060102c012ca0128a000060106c012ca00020001600008c000250106c0104c000060008c000450008c00001000060008c00001,
  0x122b000060124a0012000120001200000601524012ca0104a00e4a0142b00c0a00a0a0080a0060a00007000060104c0102c0080c000060012000120015240104a00e4a0142b00a0a0080a0060a00007,
  0x486c0086c0000100006010350102c0150a014ea000060174b0152b014cb0144a0162b00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c004500142b000060142c0144a0000600051,
  0x14cb012cb0144a0162b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c0065000100000060086c0104c010350170a016ea016ca000060174b0152b0144a00a0a0080a0060a0000700006,
  0x14ea014ca00112000060086c000060174b0152b0144a0162b00a0a0080a0060a000070000600001000060008c00001000060008c000300086c0000100006010350102c0150a014ea000060174b0152b,
  0x172b0152b0144a0162b00a0a0080a0060a00007000060086c00020000c0000950008c0506c008750086c000060102c0152b0144a00a0a0080a0060a00007000060008c001400008c000200008c01034,
  0x170a016ea000060174b0172b016cb0164a0142b00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c004500162b000060144c0164a0004000120000060086c0104c016ca000060174b,
  0x60a00007000060086c0008000c6c0086c0065000100000060086c01055010350102c0150a014ea014ca000060174b0172b0164a00a0a0080a0060a00007000060486c0086c0000100006010550104c,
  0x172b0164a0142b00a0a0080a0060a000070000600001000060008c00001000060008c000300086c0000100006010550104c0170a016ea000060174b0172b016cb012cb0164a0142b00c2b00a0a0080a,
  0x7000060086c00020001600008c000c0000950008c0586c008750086c000060104c0172b0164a00a0a0080a0060a00007000060008c000200008c01054016ea016ca00112000060086c000060174b,
  0xeca000060300c0080c016cb014cb00c2b00006000d60162b0142b000060144c0142c0164a0144a000060004000120000060086c0102c014ca000060174b0172b0152b0164a0142b00a0a0080a0060a,
  0x1600108c00001000060108c010550104c01035008150174b0164a0144a00a0a0080a0060a000f200007000060108c000010108c000c00108c00830000060006c000c00006c000300000100006010ca,
  0x1000060008c000c00008c002300006c00020001400108c00001000060108c01055010350102c008150174b0164a0144a00a0a0080a0060a000f200007000060108c000010108c000c00108c00a30,
  0x10ac0000600033000060003300006008300006c000060008c000c00008c002300006c00020001600108c000250104c000060108c000010108c000c00108c00830001600008c001400008c000450008c,
  0x1010ac00c2a0003200006000c0010ac0148c0102a000320000600a300108c000c00108c00830001600008c001400008c000450008c0002000140010ac000060003300006000330000600a3000160,
  0x102a00006002300006c000c00006c000300162b0142b0122b000060144c0142c0164a0144a0124a000060004000020001600006c001400006c00020001600108c000450108c0002000140010ac00006,
  0x6c001400006c000200006c00020001600108c000200108c000010108c00c2a00006000c00108c0102a0000600830001600008c001400008c000200008c000010008c00c2a00006000c00048c0008c,
  0x40000400002000160
]
private def s1 : State := State.mk 3 38690349747917413994319998 11157179742340254441588666359832848231706497 2604648980992212401404 197379 48989775798 58902407606 2379774100696608014392 1143492092887047 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 3), (0, 10, 4), (0, 11, 5)]
private def w1 : List Nat := [
  0x80a0060a00007000060108c00001000060104a00e4a0084a000060302c0102c0124b00c4b0080a0060a00007000060108c00a300284c0104c00a4b000060106c008300102a000060003100e2a00006,
  0x700006000ac000320000600033000060003300006002300124b0008c0004500c4b0048c0008c00030001400108c00160000060108c0080c0174b0172a0130a012ea012ca0128a000060102c0124b,
  0x102c0124b0080a0060a00007000060008c017240152a0150a014ea016ca014ca0148a000060104c014ab0144b0124b0080a0060a00007000060008c0002000160000060102c0172b012ab0080a0060a,
  0x80c0174b0152a0130a012ea012ca0128a000060282c0102c00a4b0080a0060a00007000060108c00a300104c0124b000060106c0002000120000060008c0104c0172a0170a016ea016ca0168a00006,
  0x7000060008c0002000160000060102c016ab012ab0164b00a0a0080a0060a0000700006000ac0003200006000330000600033000060023000a4b0048c0008c00030001400108c00140000060106c,
  0x1000060008c0104c0170a016ea016ca016aa0168a000060102c0164b0080a0060a00007000060008c000800008c0102c0080c0130a012ea012ca012aa0128a000060104c0152b0144b0080a0060a,
  0x600140000060104c0152b012ab0080a0060a0000700006000ac00032000060003300006002300124b0008c0004500c4b0048c0008c000300282c0102c00a4b000060106c00a30001600106c00020,
  0x14ca0168a000060102c016ab0164b0124b0080a0060a00007000060008c00120000060008c0102c0172b0152a0150a014ea014ca0148a000060104c0124b0080a0060a00007000060008c0002000033,
  0x14ab012ab0144b00a0a0080a0060a0000700006000ac000320000600033000060023000a4b0048c0008c000300102c0124b000060106c00020000800008c0104c0080c0172a0152a0170a016ea016ca,
  0x60102c0172b0164b0080a0060a00007000060008c00001000060008c0102c0150a014ea014ca014aa0148a000060104c0144b0080a0060a00007000060008c00020000330000600140000060104c,
  0x104c0102c000060284c0104c012ab00a4b0122a0080a00007000060106c00830000060013100c0c0124b0122a0000600020001400106c00020000800008c0104c0080c0130a012ea012ca012aa0128a,
  0x108c0486c0106c0104c0102c0174b016aa00eaa00caa00a8a000060106c0282c0102c012ab00a4b0122a0080a00007000060108c00a300106c017440170a016ca000060104c0102c0174a016ca00006,
  0x200016000006000b50106c0102c0172b016ab012ab0164b0122a00c0a00a0a0080a0000700006000ac0003200006000330000600033000060023000a4b0048c0008c00030001400108c0010000006,
  0x106c0102c0172b0164b0122a0080a00007000060008c000e0000060008c0486c010750106c0104c010350102c0150a014ea014ca014aa0148a000060104c0152b0144b0122a0080a00007000060008c,
  0xa4b0048c0008c000300106c017440150a014ca000060104c0102c0174a014ca000060104c0102c000060282c0102c012ab00a4b0122a0080a00007000060106c00a30001600106c000200016000006,
  0x104c0152b0144b0122a0080a00007000060008c0002000033000060014000006000b50106c0104c0152b014ab012ab0144b0122a00c0a00a0a0080a0000700006000ac0003200006000330000600230,
  0x128a0000600020001400106c00020000e0000060008c0486c010750106c010550104c0102c0170a016ea016ca016aa0168a000060102c0172b0164b0122a0080a00007000060008c00140000060106c,
  0x12aa0128a000060146c0104a001110106c012a40128a00a4b0060a00007000060106c00830000060013100025000060080c0130a012ea012ca000060104c0102c012aa0128a00006001360000600131,
  0x950106c0102c0172b012ca012aa0128a0164b00007000060008c00140000060104c0152b012ca012aa0128a0144b00007000060008c00025012aa00a4b0048c0008c0003000006000250104c012ca,
  0x60002000080000060008c0106c0104c016ea016ca016aa000060106c0102c0164b000060008c000450104c0144b000060008c00025012aa00a4b0048c0008c000300106c00006000200016000006,
  0x3000006000250102c012ca012aa0128a000060146c0104a001110106c012a40128a00a4b0060a00007000060106c00a30001600106c00100001000010000814012ca012aa0128a000060106c0104c,
  0x106c000060002000160000060102c0172b012ca012aa0128a0164b00007000060008c0014000006000950106c0104c0152b012ca012aa0128a0144b00007000060008c00025012aa00a4b0048c0008c,
  0x12aa0128a000060106c0102c0000600020000450102c0164b000060008c00080000060008c0106c0102c014ea014ca014aa000060106c0104c0144b000060008c00025012aa00a4b0048c0008c00030,
  0x300304c0104c00c4b000060106c012a40128a0144a00a4b00c0a0080a0060a00007000060106c008300142c0144a001510080c00006001310000600020001400106c00100001000010000814012ca,
  0x600a30001600106c000010130a012ea012aa0128a000060106c00020008140130a012ea012aa0128a0144a00a0a0080a0060a00007000060008c001400008c000010008c00001000060048c0008c,
  0x106c00830000060002000140000060146c0106c0002000001000060008c001400008c00001000060048c0008c00001000060048c0008c000300130a012ea000060106c000c00106c00006000a00106c,
  0x128a00c4b00007000060106c00002000060106c00a30001600106c0000100006008150130a012ea012aa0128a00007000060106c008140130a012ea012aa0128a00c4b00007000060106c0000200006,
  0xc4b000060106c0128400a8b00a4b0084b0080a0060a00007000060106c008300102c0000600020001400106c0000100006008150130a012ea012aa0128a00007000060106c008140130a012ea012aa,
  0xc4b000060106c012a40148a00a4b0084b0080a0060a00007000060106c00a30001600106c0000100006008150130a00a0a0060a00007000060130a012ea012aa0128a000060106c000450304c0104c,
  0x102c0080c0000600140001400000600140000060014000006000450174a000060104c0102c000060002000140000060106c000450130a012ea012aa000060106c00001000060104c0102c000060102c,
  0x80c000060081400e4b000060081500a0a0080a0060a00007000060172a012ea012aa0128a000060104c0080c0081400e4b000060081500a0a0080a0060a00007000060152a012ea012aa0128a00006,
  0x81500a0a0080a0060a00007000060172a0130a012aa0128a000060104c0080c001000102c0104b000060081500a0a0080a0060a00007000060152a0130a012aa0128a000060102c0080c0000600131,
  0x122a0060a00007000060008c000450008c0002500c4b0048c0008c000300284c0104c00a4b000060106c008300080c00006001310000600120001200104c0102c0080c00006001000104c0104b00006,
  0x104c0130a012ea0128a000060106c00020000940284c010550102c008150172b0130a012ea0128a0122a0060a00007000060008c000a000006000950104c008150152b0130a012ea014ab0128a0144b,
  0x128a0122a0060a00007000060008c000450008c0002500c4b0048c0008c000300282c0102c00a4b000060106c00a30001600106c0000100006008150130a0080a0060a00007000060080c0152a00006,
  0x172a000060102c0130a012ea0128a000060106c0002000094010550102c008150172b0130a012ea016ab0128a0164b0122a0060a00007000060008c0012000006000950104c008150152b0130a012ea,
  0x7000060106c008300000600131000060012000120001200104c0102c0080c0000600120001200104c0102c0080c0000600020001400106c0000100006008150130a0080a0060a00007000060080c,
  0x95010750104c008150130a0144b00c0a00a0a0080a0060a00007000060008c00001000060048c0008c000300130a012ea012ca012aa000060106c0013100006001310106c012a400a4b0080a0060a,
  0xa0a0080a0060a00007000060152a012ea012ca012aa000060102c0080c00020000e0000060008c010750106c010550102c008150130a0164b00c0a00a0a0080a0060a00007000060008c0000100006,
  0x60080c0152a000060104c0130a012ca012aa000060106c00001000060081500c0a00a0a0080a0060a00007000060486c0172a012ea012ca012aa000060104c0080c0000600001000060081500c0a,
  0x12ea012ca012aa000060106c0013100006001310106c012a400a4b0080a0060a00007000060106c00a30001600106c00120001200104c0102c0080c00006008140130a00c0a00a0a0080a0060a00007,
  0x8150130a0164b00c0a00a0a0080a0060a00007000060008c001400000600095010750106c0104c008150130a0144b00c0a00a0a0080a0060a00007000060008c00001000060048c0008c000300130a,
  0x172a012ea012ca012aa000060104c0080c0000600001000060081500c0a00a0a0080a0060a00007000060486c0152a012ea012ca012aa000060102c0080c00020000e0000060008c01075010550102c,
  0x120001200104c0102c0080c00006008140130a00c0a00a0a0080a0060a00007000060080c0172a000060102c0130a012ca012aa000060106c00001000060081500c0a00a0a0080a0060a0000700006,
  0x60a00007000060008c000450008c00045012aa00a4b0048c0008c000300304c0104c00c4b000060106c012a400a4b0080a0060a00007000060106c008300080c00006001310000600020001400106c,
  0x130a012ea012aa000060106c00020010540102c008150172b0130a012ea012aa0122a0080a0060a00007000060008c010740544c0104c01035008150152b0130a012ea014cb012aa0144b0122a0080a,
  0xa4b0048c0008c000300302c0102c00c4b000060106c012a400a4b0080a0060a00007000060106c00a30001600106c0000100006008150130a00a0a0080a0060a00007000060080c0152a000060104c,
  0x172b0130a012ea016cb012aa0164b0122a0080a0060a00007000060008c000940544c0104c0302c01035008150152b0130a012ea012aa0122a0080a0060a00007000060008c000450008c00045012aa,
  0x600120001200104c0102c0080c0000600020001400106c0000100006008150130a00a0a0080a0060a00007000060080c0172a000060102c0130a012ea012aa000060106c00020010540102c00815,
  0x60204c0104c0148b0128b0124b0084b0060a0000700006000960104c000060144b0142a000060012000120001200000600120000060104c0102c0080c000060012000120001200104c0102c0080c,
  0x8150080c012ea012ca012aa0128a000060102c0172b0130a000060106c000060506c0106c000a00506c0106c00a300124b000070000600151008140080c0172a016ca016aa0108a00e8a00c8a00a8a,
  0x8c002300104b0006c000800006c0104c008150080c0172a016ca010aa00eaa00caa00a8a000060284c0104c014ab012ab00a4b000060046c0006c00030000200106c0102c0172b000060008001075,
  0x8150080c0130a012ea012ca012aa0128a000060104c0152b000060006c00020001600008c00120000060104c0152b0130b000060008c000a0000060284c0104c014ab012ab010ab00a4b000060048c,
  0xa00106c00830017240152a012ca010aa00caa0164a000060080c016ab0124b0080a0060a0000700006000b60102c014aa0000600151000060102c0148a0000600020001600006c00100000060006c,
  0x3000120000060106c0080a0060a00007000060508c0108c00001000060508c0108c000200548c0508c0108c00a300106c00160000060304c0104c014cb0124b00c4b0080a0060a00007000060106c,
  0x80a0060a00007000060008c0002000120000060106c0172b0152b0164b0080a0060a0000700006000ac000320000600033000060003300006002300124b0008c000010048c0008c000a00048c0008c,
  0x30000060124b0080a0060a00007000060506c0106c000200546c0506c0106c00a30001600106c00120000060104c0152b0124b0080a0060a00007000060106c0002000160000060106c0164b0124b,
  0x70000600120000060102c0172b0130a000060106c000060124b0080a0000700006001110506c0106c00020001600008c00120000060104c0152b012cb000060008c000010008c000a00048c0008c,
  0x60002000160000060106c0080c0172a0130a012ea012ca000060080a0060a00007000060506c0106c00100001000010000006001000000600120000060102c0172b0130a000060106c0124b0060a,
  0x14aa0000600140001400000600020001600006c000200006c001000006c0000600160000060284c0104c00a4b000060046c0006c000300000600e2a0080a0060a00007000060102c0152a0150a014ea,
  0xa0a0060a00007000060508c0108c000200548c0508c0108c00a300106c017240152a0150a014ea016aa000060304c0104c014cb0124b00c4b00a0a0060a00007000060106c000a00106c008300102c,
  0x8c000a00048c0008c00030008140080c0172a0128a000060106c0102c0150a014ea014ca00a0a0060a00007000060508c0108c000e000006010750106c0102c008150172b0152a0150a014ea0124b,
  0x106c0164b0124b00a0a0060a00007000060008c0002000160000060106c0172b0152b0164b00a0a0060a0000700006000ac000320000600033000060003300006002300124b0008c0002500c4b0048c,
  0x106c00a30001600106c00001000060106c0102c0080c0130a012ea012ca0128a000060104c0152b0124b00a0a0060a00007000060106c0002000120000060008c0104c0172a016ea016ca0168a00006,
  0x106c0000600e2a00c0a00a0a0060a00007000060102c0152a014ea014ca000060506c0106c00120000060102c0172b0152a0150a014ea0124b00a0a0060a00007000060506c0106c000200546c0506c,
  0x162a00140001400000600140000060002000020001600008c001000008c0081500006000a00048c0008c00030000060102c0150a014ea014ca00a0a0060a00007000060506c0106c000010000601075,
  0x106c000a00586c0106c008300124b000070000600171008140080c0152a014ca014aa0108a00e8a00c8a00a8a000060202c0102c0168b0128b0124b0084b0060a0000700006000960102c000060164b,
  0xa8a000060282c0102c016ab012ab00a4b000060046c0006c00030000200106c0104c0152b000060008001075008150080c012ea012ca012aa0128a000060104c0152b0130a000060106c000060586c,
  0x8c00120000060102c0172b0130b000060008c000a0000060282c0102c016ab012ab010ab00a4b000060048c0008c002300104b0006c000800006c0102c008150080c0152a014ca010aa00eaa00caa,
  0x60a0000700006000b60104c016aa0000600171000060104c0168a0000600020001400006c00100000060006c008150080c0130a012ea012ca012aa0128a000060102c0172b000060006c0002000140,
  0x106c00140000060302c0102c016cb0124b00c4b0080a0060a00007000060106c000a00106c00a3000100000060104c010350102c0080c0172a012ca010aa00caa0144a000060080c014ab0124b0080a,
  0x33000060003300006002300124b0008c000010048c0008c000a00048c0008c0003000120000060106c0080a0060a00007000060588c0108c00001000060588c0108c0002005c8c0588c0108c00830,
  0x172b0124b0080a0060a00007000060106c0002000140000060106c0144b0124b0080a0060a00007000060008c0002000120000060106c0172b0152b0144b0080a0060a0000700006000ac0003200006,
  0x8c00120000060102c0172b012cb000060008c000010008c000a00048c0008c00030000060124b0080a0060a00007000060586c0106c0002005c6c0586c0106c00830001400106c00120000060102c,
  0x10000006001000000600120000060104c0152b0130a000060106c0124b0060a000070000600120000060104c0152b0130a000060106c000060124b0080a0000700006001110586c0106c0002000140,
  0x46c0006c000300000600e2a0080a0060a00007000060104c0172a0170a016ea000060002000140000060106c0080c0152a0130a012ea012ca000060080a0060a00007000060586c0106c0010000100,
  0x124b00a0a0060a00007000060586c0106c0002005c6c0586c0106c008300104c016aa0000600160001600000600020001400006c000200006c001000006c0000600140000060282c0102c00a4b00006,
  0x16ea016ca00a0a0060a00007000060586c0106c0000100006010750106c0000600e2a00c0a00a0a0060a00007000060104c0172a016ea016ca000060586c0106c00120000060104c0172a0170a016ea,
  0x152a0170a016ea014aa000060302c0102c016cb0124b00c4b00a0a0060a00007000060106c000a00106c00a3000020001400008c001000008c0081500006000a00048c0008c00030000060104c0170a,
  0x172b0152b0144b00a0a0060a0000700006000ac000320000600033000060003300006002300124b0008c0002500c4b0048c0008c000a00048c0008c000300106c00120000060104c0102c0080c0172a,
  0x60102c0172b0124b00a0a0060a00007000060106c0002000120000060008c0102c0172b0152a014ea014ca0148a000060106c0144b0124b00a0a0060a00007000060008c0002000140000060106c,
  0x1600016000006001600000600020001400106c00001000060106c0104c0080c0130a012ea012ca0128a
]
private def s2 : State := State.mk 3 77394870053202773338607742 11157179742340254441579219322150274914594689 2604648984342274309372 197379 48990070198 58902408630 2379774100696608014392 1143492092887047 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 3), (0, 10, 4), (0, 11, 5)]
private def w2 : List Nat := [
  0x162b00c0a00a0a0080a0060a00007000060008c00001000060008c000a00008c000300104c000060146c0106c000a0000060146c0106c008300000600c0c0122a001310104a000060005100e4a00006,
  0x102c000060146c0106c000a0000060146c0106c00a30001600106c00020010740106c010550102c00e4a0142b00c0a00a0a0080a0060a00007000060008c010740544c0104c01035008150152b00e4a,
  0x8150172b00e4a0142b00c0a00a0a0080a0060a00007000060008c000010000600095010750106c0104c00e4a0162b00c0a00a0a0080a0060a00007000060008c00001000060008c000a00008c00030,
  0x300104c0128a0126a000060106c00045000060146c0106c000c0000060146c0106c000a0000060146c0106c00830000060080c000060013100006001310000600020001400106c00020010540102c,
  0x106c0002000160000060102c0142b00c0a00a0a0080a0060a00007000060008c00140000060104c0152b0162b00c0a00a0a0080a0060a00007000060008c00001000060008c000c00008c000a00008c,
  0x80a0060a00007000060008c00001000060008c000c00008c000a00008c000300102c0128a0126a000060106c00045000060146c0106c000c0000060146c0106c000a0000060146c0106c00a3000160,
  0xa0000060146c0106c008300080c00006001310080c0000600020001400106c0002000140000060102c0172b0142b00c0a00a0a0080a0060a00007000060008c00140000060104c0162b00c0a00a0a,
  0x146c0106c000a0000060146c0106c00a30001600106c008140104a00e4a0162b0142b00c0a00a0a0080a0060a00007000060080c0152a000060104c0128a0126a000060106c00045000060146c0106c,
  0x60172a0152a000060104c0102c0080c0000600020001400106c008140104a00e4a0162b0142b00c0a00a0a0080a0060a00007000060080c0172a000060102c0128a0126a000060106c0004500006,
  0x300104c0126a000060106c00025000060146c0106c00025000060146c0106c000a0000060146c0106c008300080c0000600131000060080c0000600131000060080c0000600120001200012000002,
  0x142b00c0a00a0a0080a0060a00007000060008c010740544c0104c01035008150152b00e4a0162b00c0a00a0a0080a0060a00007000060008c00001000060008c00001000060008c00006000a00008c,
  0x8c00006000a00008c000300102c0126a000060106c00025000060146c0106c00025000060146c0106c000a0000060146c0106c00a30001600106c0002000100000060008c01075010550102c00e4a,
  0x20010540102c008150172b00e4a0142b00c0a00a0a0080a0060a00007000060008c0000100006000950104c00e4a0162b00c0a00a0a0080a0060a00007000060008c00001000060008c0000100006,
  0x106c00045000060146c0106c000c0000060146c0106c000a0000060146c0106c008300080c00006001200000100006008150172a0152a012ca012aa000060104c0102c0080c0000600020001400106c,
  0xc0000060146c0106c000a0000060146c0106c00a30001600106c008140104a00e4a0162b0142b00c0a00a0a0080a0060a00007000060080c0152a000060104c0126a000060106c00045000060146c,
  0x6001200012000020001400106c008140104a00e4a0162b0142b00c0a00a0a0080a0060a00007000060080c0172a000060102c0126a000060106c00045000060146c0106c00045000060146c0106c,
  0x80c0152a000060104c000060106c00045000060146c0106c000a0000060146c0106c00830000060080c0000600131000060080c00006001200012000002000060172a0152a000060104c0102c0080c,
  0x80a0060a00007000060080c0172a000060102c000060106c00045000060146c0106c000a0000060146c0106c00a30001600106c008140104a00e4a0162b0142b00c0a00a0a0080a0060a0000700006,
  0x6001310122b000060124a0000600120001200012000006001200012000002000060172a0152a012aa000060104c0102c0080c0000600020001400106c008140104a00e4a0162b0142b00c0a00a0a,
  0x10000600095010750104c00e4a0162b00c0a00a0a0080a0060a00007000060008c000200008c000010008c000c00008c00030000060146c0106c000c0000060146c0106c0083000a2a0000600031,
  0x1400108c000200148c0108c00001000060148c0108c000c0000060148c0108c00a300106c0002000001000060008c010750106c010550102c00e4a0142b00c0a00a0a0080a0060a00007000060008c,
  0x60008c0002000160000ac0000600020000ac000060003300006000330000600230000060104c0162b00c0a00a0a0080a0060a00007000060008c000200008c00001000060008c000c00008c00030,
  0x200008c000010008c000c00008c00030000060146c0106c000c0000060146c0106c00a30001600106c000200146c0106c000200000100006000950106c0102c0142b00c0a00a0a0080a0060a00007,
  0x106c0002000001000060008c01075010550102c00e4a0142b00c0a00a0a0080a0060a00007000060008c000010000600095010750106c0104c00e4a0162b00c0a00a0a0080a0060a00007000060008c,
  0x230000060102c0142b00c0a00a0a0080a0060a00007000060008c0000100006000950106c0104c0162b00c0a00a0a0080a0060a00007000060008c000200008c00001000060008c000c00008c00030,
  0x6000200008c000a00048c0008c002300006c000a00046c0006c0003000e2a0000600020001400106c000200146c0106c000200002000140000ac0000600020000ac0000600033000060003300006,
  0xc0a00a0a0080a0060a00007000060006c000200006c0002000160000060108c0142a00006000200148c0108c000a0000060148c0108c0083000002000060008c0142a0000600002000060008c0162a,
  0xa00046c0006c000300102a0000600020017040102a000060006c010550102c0142b00e2a00c0a00a0a0080a0060a00007000060006c001000006c0102c0150a0102a00006000750104c0162b00e2a,
  0x80c012aa000060002000002000060162a0142a000060002000002000060006c0142a0000600002000060006c0162a00006000200006c000200162b0142b00c0a00a0a0080a0060a00007000060006c,
  0x162b00c0a00a0a0080a0060a00007000060006c000200006c001450006c00020000060162b0142b00c0a00a0a0080a0060a00007000060006c000a00006c00030000060080c012ca000060013100006,
  0x60002000060000060006c0104c0080c0152a0170a0168a0166a000060102c0142b00c0a00a0a0080a0060a00007000060006c00060000060006c0102c0080c0172a0150a0148a0146a000060104c,
  0x142b00c0a00a0a0080a0060a00007000060486c0086c001600000601055010350080c0174b0172a00e4a0162b00c0a00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c004500080c,
  0x600e4a0162b0142b00c0a00a0a0080a0060a000070000600001000060008c00006000c00008c000a00008c000300086c0006000c6c0086c00650001400000601055010350080c0174b0152a00e4a,
  0x2000100000060008c010550102c00e4a0142b00c0a00a0a0080a0060a00007000060008c0010000006000950104c00e4a0162b00c0a00a0a0080a0060a00007000060008c000200008c0000100006,
  0x10350080c0152a000060172b00e4a0162b0142b00c0a00a0a0080a0060a00007000060086c0016001055010350080c0172a000060152b00e4a0162b0142b00c0a00a0a0080a0060a00007000060086c,
  0x6000c6c0086c0045000006001510142b000060142c0144a000060012000120001200000600002000060080c0172a0152a00006001200012000002000060080c0172a0152a00006000400014001055,
  0xac0000100006000ac000a0000ac002300008c0000100006010550174b0144a00c0a00a0a0080a0060a00007000060008c000a00008c000300080c0162b000060086c001200086c0008000c6c0086c,
  0x700006000ac000a0000ac002300008c0002000020010ac000450080c000060174b0144a00c0a00a0a0080a0060a0000700006010ac00001010ac000a0010ac0083000020000ac00140000ac00045,
  0x200014000006014ac010ac00045010ac0004500006014ac010ac000a000006014ac010ac00a3000020000ac00140000ac00045000ac00001000060008c010550174b0144a00c0a00a0a0080a0060a,
  0x60a00007000060000100006000ac000a0000ac000300122b000060008c000800048c0008c000600048c0008c000500086c0008000c6c0086c0006000c6c0086c0065000020000200008c001400008c,
  0x100006000ac000a0000ac002300103400815000060102c0152b0144a00c0a00a0a0080a0060a0000700006000ac00140000ac000010000600875010350174b0152b0144a0162b00c0a00a0a0080a,
  0x103400815000060102c0152b0144a00c0a00a0a0080a0060a0000700006000ac00140000ac00020000ac00001000060008c00875010350174b0152b0144a0162b00c0a00a0a0080a0060a0000700006,
  0x144a00c0a00a0a0080a0060a00007000060000100006000cc000a0000cc000300122b00006000ac000520000600080004ac000ac000520000600060004ac000ac0005200006002500162b0008c00020,
  0x2000160000cc00140000cc01034008150174b0172b0152b0144a00c0a00a0a0080a0060a00007000060000100006000cc000a0000cc0023000140000cc00020000cc01034008150174b0172b0152b,
  0x140000ac00045000ac0000100006000ac000a0000ac002300008c00001010350080c000060174b0144a00c0a00a0a0080a0060a00007000060008c000a00008c000300162b000060086c0004000040,
  0x80a0060a0000700006000ac000a0000ac002300008c0002000020010ac000450080c000060104c0174b0144a00c0a00a0a0080a0060a0000700006010ac00001010ac000a0010ac0083000020000ac,
  0x8c001400008c000200014000006014ac010ac00045010ac0004500006014ac010ac000a000006014ac010ac00a3000020000ac00140000ac00045000ac000f3000060008c0174b0144a00c0a00a0a,
  0x7000060008c000250008c000600048c0008c000500080c0162b000060086c001200086c0006000c6c0086c004500102c00006001510000600151014ca0000600151014aa00006000400002000020,
  0x8c000600048c0008c000500162b000060086c00025014ca014aa000060086c0006000c6c0086c006500004000120000060008c01055008150174b0152b014ea014ca014aa0144a0122b0080a0060a,
  0x60a0000700006010350152a014ca014aa000060102c0080c000400004000100000060008c0086c01055008150174b0172b0152b014ea014ca014aa0144a0122b0080a0060a00007000060008c00025,
  0x6000250104c0162b00c0a00a0a0080a0060a0000700006010350152a014ca014aa000060102c0080c001510102c0000601034010350174a0162b0102c00006010340162b00e2b00c0a00a0a0080a,
  0x40001400086c0174a0000601744014ca014aa0080a0060a00007000060086c0006000c6c0086c00650001400086c0080c0174a00006001200086c0006000c6c0086c00450010350174a0162b0102c,
  0x506c0086c004500104c0162b00c0a00a0a0080a0060a00007000060152a014aa000060102c0080c001510102c00006001510000600140010340174a0152a014ca014aa0162b000060102c0080c00006,
  0x6001200086c0006000c6c0086c004500174a0162b0102c0000600040000400086c000060103400815000060086c0006000c6c0086c00650000400086c00006000200546c0506c0086c0002000c6c,
  0x162b000060102c0080c0000600040001400086c0174a0000601054010350080c0150a00c0a00a0a0080a0060a00007000060174a014aa000060086c0006000c6c0086c00650001400086c0080c0174a,
  0x140001400000600002000060174a0152a0162b000060102c0080c0000600140001400000200006010350174a0152a014aa0162b000060102c0080c00006001400000200006010350174a0152a014aa,
  0x174b0164a00c0a00a0a0080a0060a00007000060008c000a00008c000300080c0142b000060086c001200086c0008000c6c0086c0006000c6c0086c0045000006001710162b000060144c0164a00140,
  0xc0a00a0a0080a0060a0000700006010ac0000100006014ac010ac000a000006014ac010ac0083000160000ac00020000ac00045000ac0000100006000ac000a0000ac002300008c000010000601035,
  0xac00020000ac00045000ac00001000060008c010350174b0164a00c0a00a0a0080a0060a0000700006000ac000a0000ac002300008c000200016000006014ac010ac00045000060104c0174b0164a,
  0x8c000500086c0008000c6c0086c0006000c6c0086c0065000020001600008c000200008c000200016000006014ac010ac00045010ac0004500006014ac010ac000a000006014ac010ac0083000160,
  0x60a0000700006000ac000010000600875010550174b0172b0164a0142b00c0a00a0a0080a0060a00007000060000100006000ac000a0000ac000300122b000060008c000800048c0008c000600048c,
  0x1000060008c00875010550174b0172b0164a0142b00c0a00a0a0080a0060a00007000060000100006000ac000a0000ac0023000160000ac0103400815000060104c0172b0164a00c0a00a0a0080a,
  0x600080004ac000ac000520000600060004ac000ac0005200006002500142b0008c0002000160000ac0103400815000060104c0172b0164a00c0a00a0a0080a0060a0000700006000ac00020000ac,
  0x100006000cc000a0000cc0023000160000cc00020000cc01054008150174b0172b0152b0164a00c0a00a0a0080a0060a00007000060000100006000cc000a0000cc000300122b00006000ac00052,
  0xc0a00a0a0080a0060a00007000060008c000a00008c000300142b000060086c00040000400002000160000cc00140000cc01054008150174b0172b0152b0164a00c0a00a0a0080a0060a0000700006,
  0x60a0000700006010ac0000100006014ac010ac000a000006014ac010ac0083000160000ac00020000ac00045000ac0000100006000ac000a0000ac002300008c00001010550080c000060174b0164a,
  0xac00045000ac000f3000060008c0174b0164a00c0a00a0a0080a0060a0000700006000ac000a0000ac002300008c000200016000006014ac010ac00045000060104c0174b0164a00c0a00a0a0080a,
  0x600171016ca0000600171016aa000060004000020001600008c000200008c000200016000006014ac010ac00045010ac0004500006014ac010ac000a000006014ac010ac0083000160000ac00020,
  0x8150174b0172b016ea016ca016aa0164a0122b0080a0060a00007000060008c000250008c000600048c0008c000500080c0142b000060086c001200086c0006000c6c0086c004500104c0000600171,
  0x16ca016aa0164a0122b0080a0060a00007000060008c000250008c000600048c0008c000500142b000060086c00025016ca016aa000060086c0006000c6c0086c006500004000120000060008c01035,
  0x142b0104c00006010540102c0142b00e2b00c0a00a0a0080a0060a0000700006010550172a016ca016aa000060104c0080c000400004000100000060008c0086c01035008150174b0172b0152b016ea,
  0x86c0006000c6c0086c00450010550174a0142b0104c00006000250102c0142b00c0a00a0a0080a0060a0000700006010550172a016ca016aa000060104c0080c001710104c0000601054010550174a,
  0x174a0172a016ca016aa0142b000060104c0080c0000600040001600086c0174a0000601744016ca016aa0080a0060a00007000060086c0006000c6c0086c00650001600086c0080c0174a0000600120,
  0x230000060006c000c00006c000a00006c00030000060102c0000601724016aa0122b00c0a0080a0060a00007000060104c0080c000060104c000060142a001510104c0000600171000060016001054,
  0x108c000a0000060148c0108c008300000003c8c0008c017240152a0170a016aa000060104c016aa0164a00c0a0080a0060a000f200007000060008c000450008c000010008c000c00008c000a00008c,
  0xc00008c000a00008c002300006c000450006c0002000160000060148c0108c0016000006010550104c0174b016aa0164a00c0a0080a0060a000f200007000060108c000010108c000c0000060148c,
  0x108c000250108c00045000060148c0108c000c0000060148c0108c000a0000060148c0108c00830001600008c00002000060104c0080c000060104c000060008c000250008c000450006c000060008c,
  0x80c014aa000060086c001200086c0006000c6c0086c004500000600020001600006c01724016aa0122b00c0a0080a0060a00007000060104c0080c000060104c000060006c0002000160000060148c,
  0xa2b00c0a00a0a0080a0060a000070000600001000060008c000c00008c000a00008c00030016aa000060086c0006000c6c0086c00650017440150a014ea014ca0164a00c0a0080a0060a0000700006,
  0x102c05c0c008150080c0152a0170a016ea014ca000060174b016ea0164a00c0a0080a0060a0000700006014aa000060086c00020000200008c00001000060008c000250008c000010000600875014aa,
  0x6001600000200006010550174a0172a016aa0142b000060104c0080c0000600140001400014000006001400000600002000060174a0152a014ca000060104c0102c0080c0000600040000000104c,
  0x16000160001600000600002000060174a0172a0142b000060104c0080c0000600160001600000200006010550174a0172a016aa0142b000060104c0080c
]
private def s3 : State := State.mk 3 77375980587271293684011134 11157179742340254441598108788081754569191297 2604649192149971959036 197379 48991905206 58902408630 2379774100696608014392 1143492092887047 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 3), (0, 10, 4), (0, 11, 5)]
private def w3 : List Nat := [
  0x74016cb014cb012cb0104a0162b0142b00c0a00a0a0080a0060a00007000060008c000a00008c0003000c2b0046c0006c000600046c0006c000500122b000060124a00006000510104a0000600051,
  0x10540102c014cb012cb0104a00e4a0142b00c0a00a0a0080a0060a00007000060008c000740544c0104c01035016cb012cb0104a00e4a0162b00c0a00a0a0080a0060a00007000060008c000200008c,
  0xa0a0080a0060a00007000060008c000740544c0104c01035016cb012cb0104a00e4a0162b00c0a00a0a0080a0060a00007000060008c000200008c000e00008c00006000c00008c000a00008c00230,
  0x102c0150a014ea014aa000060174b0152b014cb0162b00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c004500142b0006c00020010540102c014cb012cb0104a00e4a0142b00c0a,
  0x23000020000ac00020000ac000e0000ac00006010340102c0150a014ea014aa000060104c0102c00006000ac000a0000ac00030000060174b0152b00a0a0080a0060a00007000060488c0088c01034,
  0xa0a0080a0060a00007000060088c0006000c8c0088c006500002000020000ac00020000ac00020000ac000e0000ac00006010340102c0150a014ea014aa000060104c0102c00006000ac000a0000ac,
  0x14aa000060104c0102c00006000ac000a0000ac00030000060174b0172b0152b0162b00a0a0080a0060a00007000060088c010340102c0150a014ea014aa000060174b0152b014cb012cb0162b00c2b,
  0xac00020000ac00020000ac000e0000ac00006010340102c0150a014ea014aa000060104c0102c00006000ac000a0000ac0023000020000ac00020000ac000e0000ac00006010340102c0150a014ea,
  0x60a00007000060488c0088c010540104c0170a016ea016aa000060174b0172b016cb0142b00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c004500162b0006c000400002000020,
  0x102c00006000ac000a0000ac0023000020000ac00020000ac000e0000ac00006010340102c0150a014ea016aa014aa000060104c0102c00006000ac000a0000ac00030000060174b0172b00a0a0080a,
  0x16cb012cb0142b00c2b00a0a0080a0060a00007000060088c0006000c8c0088c006500002000020000ac00020000ac00020000ac000e0000ac00006010340102c0150a014ea016aa014aa000060104c,
  0x102c0170a016ea016aa014aa000060104c0102c00006000ac000a0000ac00030000060174b0172b0152b0142b00a0a0080a0060a00007000060088c010540104c0170a016ea016aa000060174b0172b,
  0x2000020000ac00020000ac00020000ac000e0000ac00006010340102c0170a016ea016aa014aa000060104c0102c00006000ac000a0000ac0023000020000ac00020000ac000e0000ac0000601034,
  0x1000060008c00001000060008c000a00008c000300102c000060146c0106c000c00106c00006000a0000060146c0106c00a300000600c0c0122a001310142b000060142c0144a000060004000040,
  0x60008c000a00008c000300104c000060106c000a00146c0106c0083000140000060146c0106c00020010340102c008150172b0144a00e4a00c0a00a0a0080a0060a00007000060008c001400008c,
  0x8c00001000060008c000a00008c000300104c000060146c0106c0002000120000060008c0104c0080c000060102c0172b012cb0144a0122a00a0a0080a0060a00007000060008c001400008c00001,
  0x86c0006000c6c0086c0045000c2a000060003100a2a00006000310000600020001600106c00020010340102c008150144a00e4a00c0a00a0a0080a0060a00007000060008c001400008c0000100006,
  0x7000060108c00001000060148c0108c00a30000200108c00160000060174b0126a0144a00c0a00a0a0080a0060a00007000060108c000010108c008300080c000060086c001200086c0008000c6c,
  0xa0a0080a0060a00007000060108c000010108c00830000060086c0008000c6c0086c0006000c6c0086c006500002000140000060148c0108c00160000060102c0174b0144a00c0a00a0a0080a0060a,
  0x140000060148c0108c008140150a014ea000060102c0174b0144a00c0a00a0a0080a0060a00007000060108c00001000060148c0108c00a30000200108c00160000060104c0174b0126a0144a00c0a,
  0x60148c0108c000c00108c00a30001600108c000200108c000010108c00001000060108c00830000060006c00001000060046c0006c000600046c0006c00050000060013100e2a000060004000020,
  0x106c000c00106c00a3000006000400004000001000060088c0006000c8c0088c00650001200088c00001000060088c0006000c8c0088c004500006c0002000140000060148c0108c000200108c00001,
  0x104c0174b0144a00e2a0080a0060a00007000060106c0083000140000060146c0106c008140080c0172a0150a014ca000060102c0174b0144a00e2a0080a0060a00007000060106c00001000060146c,
  0x88c00001000060088c0008000c8c0088c0006000c8c0088c0065000001000060088c001200088c00001000060088c0008000c8c0088c0006000c8c0088c004500106c01034008150080c0172a00006,
  0x60102c000060106c00001000060146c0106c000c00106c0000600a300080c0000600020001600106c00160000060104c0174b0126a0144a00e2a0080a0060a00007000060106c000400000100006,
  0x60106c012ca0002000001000060008c001400008c000010008c00001000060048c0008c000300106c00001000060104c012ca000060106c0083000140000060146c0106c00001000060080c0172a,
  0xc6c0086c004500102c000060162a00120001200012000006015240104a00e2a00a0a0080a0060a00007000060104c0102c0080c0000600020001600106c00001000060080c000060104c012ca0126a,
  0x8000c6c0086c0006000c6c0086c006500004000c6c0086c001200086c008140172a0150a014ea000060080c000060080c014cb0144a00a0a0080a0060a00007000060086c0008000c6c0086c00060,
  0x162b000060086c001200086c0008000c6c0086c0006000c6c0086c0045000c2a00006000400004000c6c0086c010340150a014ea000060080c00006014cb0144a00a0a0080a0060a00007000060086c,
  0x3000140000060148c0108c008140170a016ea016aa000060102c0174b0144a00c0a00a0a0080a0060a00007000060108c00001000060148c0108c0102a00006000a0000060148c0108c00a300080c,
  0xc6c0086c0006000c6c0086c0065000020000200008c001400008c0002000020000ac00140000ac0000100006000ac0102a00006000a0000ac002300008c00001000060008c0102a00006000a00008c,
  0x1010ac0102a00006000a0010ac0083000020000ac00140000ac0000100006000ac0102a00006000a0000ac002300008c00001000060008c0102a00006000a00008c000300162b000060086c00080,
  0x1000060048c0008c000a00048c0008c000300102c000060106c000c00106c000a0000060146c0106c00a300102a000060003100e2a000060004000020000200008c001400008c0002000020010ac,
  0xc8c0088c004500104c000060106c000a00106c0083000140000060146c0106c00020000940106c01055010350102c008150172b0144a0102a00e2a00a0a0080a0060a00007000060008c001400008c,
  0x60088c000400088c0008000c8c0088c0006000c8c0088c0065001054010350080c0174b0144a0102a00e2a00a0a0080a0060a00007000060088c001200088c000400088c0008000c8c0088c00060,
  0x80a0060a00007000060008c001400008c00001000060048c0008c000a00048c0008c000300104c0126a000060106c00040001200304c01055010350174b0144a0102a00e2a00a0a0080a0060a00007,
  0x14cb0144a00e2a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c004500102c000060162a00020001600106c000200009401055010350102c008150144a0102a00e2a00a0a,
  0x100006010350080c00006014cb0144a00e2a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c006500004000c6c0086c001200086c0000100006010350080c000060080c,
  0x60a00007000060080c0172a000060102c000060106c00045000060146c0106c000c00106c00006000a0000060146c0106c00a300080c0000600131000060080c0000600020000400004000c6c0086c,
  0x172a000060174b0152b012aa0144a0162b00a0a0080a0060a00007000060104c012ca000060106c000a00106c0083000140000060146c0106c008140174b0144a0104a00e4a0162b00c0a00a0a0080a,
  0x60104c012ca000060106c012ca00020000450106c0102c000060008c001400008c000450008c00001000060008c000010104c012ca000060008c000a00008c000300106c00140000060104c0080c,
  0x80c00006001200012001524012aa0104a00e4a0162b00a0a0080a0060a00007000060104c0102c0080c0000600020001600106c008140104a00e4a0162b00c0a00a0a0080a0060a00007000060080c,
  0x106c00006000a0000060146c0106c008300000600c0c0122a001310162b000060144c0164a0012000120001200000601524012ca0104a00e4a0162b00c0a00a0a0080a0060a00007000060104c0102c,
  0x60146c0106c00020001600008c01034008150152b0164a00e4a00c0a00a0a0080a0060a00007000060008c00001000060008c00001000060008c000a00008c000300104c000060146c0106c000c0,
  0x8c00120000060008c0102c0080c000060104c0152b012cb0164a0122a00a0a0080a0060a00007000060008c00001000060008c000a00008c000300102c000060106c000a00146c0106c00a3000160,
  0x20001400106c00020001600008c01034008150164a00e4a00c0a00a0a0080a0060a00007000060008c00001000060008c00001000060008c000a00008c000300102c000060146c0106c0002000160,
  0x164a00c0a00a0a0080a0060a00007000060108c00001000060148c0108c008300080c000060086c001200086c0008000c6c0086c0006000c6c0086c0045000c2a000060003100a2a000060003100006,
  0xc6c0086c0006000c6c0086c0065000020000200108c00140000060174b0126a0164a00c0a00a0a0080a0060a00007000060108c000010108c00a3000160000060148c0108c00140000060104c0174b,
  0x7000060108c000010108c00a3000160000060148c0108c008140170a016ea000060104c0174b0164a00c0a00a0a0080a0060a00007000060108c00001000060148c0108c00830000060086c00080,
  0x108c000c00108c00830000060006c00001000060046c0006c000600046c0006c00050000060013100e2a000060004000020000200108c00140000060102c0174b0126a0164a00c0a00a0a0080a0060a,
  0x88c00650001200088c00001000060088c0006000c8c0088c004500006c00020001400108c000200108c000010108c00001000060108c00a3000160000060148c0108c000200108c00001000060148c,
  0x106c008140080c0152a0170a016ca014ca000060104c0174b0164a00e2a0080a0060a00007000060106c00001000060146c0106c000c00106c0083000006000400004000001000060088c0006000c8c,
  0x1200088c00001000060088c0008000c8c0088c0006000c8c0088c004500106c010340102c008150080c0152a000060102c0174b0164a00e2a0080a0060a00007000060106c00a3000160000060146c,
  0x20001400106c00140000060102c0174b0126a0164a00e2a0080a0060a00007000060106c0004000001000060088c00001000060088c0008000c8c0088c0006000c8c0088c0065000001000060088c,
  0x8c000300106c00001000060102c012ca000060106c00a3000160000060146c0106c00001000060080c0152a000060104c000060106c00001000060146c0106c000c00106c00006008300080c00006,
  0x80a0060a00007000060104c0102c0080c0000600020001400106c00001000060080c000060102c012ca0126a000060106c012ca00020001600008c00001000060008c000010008c00001000060048c,
  0x170a016ea000060080c000060080c016cb0164a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c004500104c000060142a00120001200012000006015240104a00e2a00a0a,
  0x400004000c6c0086c010540170a016ea000060080c00006016cb0164a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c006500004000c6c0086c001200086c008140152a,
  0xa0a0080a0060a00007000060108c00001000060148c0108c0102a00006000a0000060148c0108c008300080c0142b000060086c001200086c0008000c6c0086c0006000c6c0086c0045000c2a00006,
  0x20000ac0000100006000ac0102a00006000a0000ac002300008c00001000060008c0102a00006000a00008c0003000160000060148c0108c008140150a014ea014aa000060104c0174b0164a00c0a,
  0x102a00006000a0000ac002300008c00001000060008c0102a00006000a00008c000300142b000060086c0008000c6c0086c0006000c6c0086c0065000020001600008c000200008c0002000160000ac,
  0x3100e2a000060004000020001600008c000200008c000200016000006014ac010ac0000100006014ac010ac0102a00006000a000006014ac010ac0083000160000ac00020000ac0000100006000ac,
  0x1035008150152b0164a0102a00e2a00a0a0080a0060a00007000060008c00001000060048c0008c000a00048c0008c000300104c000060106c000c00106c000a0000060146c0106c008300102a00006,
  0x60a00007000060088c001200088c000400088c0008000c8c0088c0006000c8c0088c004500102c000060106c000a00106c00a3000160000060146c0106c00020001600008c000940106c010550104c,
  0x4000120010550302c010350174b0164a0102a00e2a00a0a0080a0060a00007000060088c000400088c0008000c8c0088c0006000c8c0088c00650010340080c0174b0164a0102a00e2a00a0a0080a,
  0x20001400106c00020001600008c00094010550104c01035008150164a0102a00e2a00a0a0080a0060a00007000060008c00001000060048c0008c000a00048c0008c000300102c0126a000060106c,
  0x86c006500004000c6c0086c001200086c0000100006010550080c000060080c016cb0164a00e2a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c004500104c000060142a,
  0x106c008300080c0000600131000060080c0000600020000400004000c6c0086c0000100006010550080c00006016cb0164a00e2a00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c,
  0x160000060146c0106c008140174b0164a0104a00e4a0142b00c0a00a0a0080a0060a00007000060080c0152a000060104c000060106c00045000060146c0106c000c00106c00006000a0000060146c,
  0x10102c012ca000060008c000a00008c000300106c00140000060102c0080c0152a000060174b0172b012aa0164a0142b00a0a0080a0060a00007000060102c012ca000060106c000a00106c00a30,
  0x1400106c008140104a00e4a0142b00c0a00a0a0080a0060a00007000060080c000060102c012ca000060106c012ca00020001600008c000450106c0104c000060008c000450008c00001000060008c,
  0x1524012ca0104a00e4a0142b00c0a00a0a0080a0060a00007000060104c0102c0080c00006001200012001524012aa0104a00e4a0142b00a0a0080a0060a00007000060104c0102c0080c0000600020,
  0x7000060486c0086c0002000c6c0486c0086c0002004c6c00c6c0486c0086c0045000a2a000060003100006001310142b000060142c0144a00006000510122b000060124a00120001200012000006,
  0x86c0104c010350170a016ea016ca000060174b0152b0144a00a0a0080a0060a00007000060486c0086c0000100006010350102c0150a014ea000060174b0152b014cb0144a0162b00a0a0080a0060a,
  0x60008c000300086c0000100006010350102c0150a014ea000060174b0152b014cb012cb0144a0162b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c0065000060,
  0x152b0144a00a0a0080a0060a00007000060008c001400008c000200008c01034014ea014ca00112000060086c000060174b0152b0144a0162b00a0a0080a0060a000070000600001000060008c00001,
  0x6c000a00006c0003000c2a0000600040000600086c0104c016ca000060174b0172b0152b0144a0162b00a0a0080a0060a00007000060086c00020000c0000950008c0506c008750086c000060102c,
  0x83000001000060008c00e2a00006001400008c000200008c00001000060008c0162a00006000a00008c002300006c0000100006010350174b0152b0144a0162b00c0a00a0a0080a0060a0000700006,
  0xa00008c00230000060102c0152b0144a00c0a00a0a0080a0060a00007000060006c001400006c000200006c00020001600108c00e2a00006000200108c001600148c0108c0162a00006000a00108c,
  0xe2a00006010940006c0105501035000060148c0108c0102a00006000a00108c00830000200008c000200008c001000008c0006c010550103500e2a00006000e00008c0006c01055010350102a00006,
  0x162a0000600001000060104c010350174b0152b0144a0162b00e2a00a0a0080a0060a00007000060106c000a00106c0083000e2a000060002000020000200108c0002005c8c0108c0006c0105501035,
  0x106c00a30001600106c0102a00006000200106c00020000200008c000200008c000c00048c0008c000a00048c0008c00030000060106c0102c0152b0144a00e2a00a0a0080a0060a00007000060106c,
  0x146c0106c00020000200008c000200008c000c00048c0008c000a00048c0008c00030000060102c0152b0144a00e2a00a0a0080a0060a00007000060106c0162a00006000c00106c000a0000060146c,
  0x200006c000200006c000e00006c00006000c00046c0006c000a00046c0006c00030000060102c0152b0144a00a0a0080a0060a00007000060162a0102a000060002000140000060146c0106c00020,
  0x601055010350102c0080c0172a0150a014ea000060174b0152b014cb0144a0162b00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c00450000060080c012aa000060002000020,
  0x162b00c2b00a0a0080a0060a00007000060086c0006000c6c0086c0065000100000060104c010350170a016ea016ca012ca000060174b0152b0144a00a0a0080a0060a00007000060486c0086c00160,
  0x144a0162b00a0a0080a0060a000070000600001000060008c00001000060008c000a00008c000300086c001600000601055010350102c0080c0172a0150a014ea000060174b0152b014cb012cb0144a,
  0x86c00020000c000006000950008c0506c008750086c000060102c0152b0144a00a0a0080a0060a00007000060008c001400008c000200008c0103400e2a00c2a00112000060086c000060174b0152b,
  0x144a0162b00c0a00a0a0080a00007000060106c000200106c00930000060080c012ca000060004000140000060104c0080c012ca000060174b0172b0152b0144a0162b00a0a0080a0060a0000700006,
  0x146c0106c0080c0172a0152a0000600160000060146c0080c0172a000060174b0152b014ab0144a0162b00a2b00c0a0080a0060a00007000060106c00160000060080c0172a000060104c0174b0152b,
  0x162b00a2b00c0a0080a0060a00007000060146c0106c000600106c00006000200146c0106c00b3000140000060106c0080c0152a0162b0000600140000060106c0080c0172a0152a000060014000006,
  0x2000060146c0106c0080c0172a0000600140000060106c0080c0172a0152a0000600140000060146c0106c0080c0172a0152a0000600160000060146c0080c0172a000060174b0152b014ab0144a,
  0x486c0086c0002000c6c0486c0086c0002004c6c00c6c0486c0086c0045000a2a000060003100006001310162b000060144c0164a0012000120001200000600140000060080c0172a0152a0000600120,
  0x102c0150a014ea014ca000060174b0172b0164a00a0a0080a0060a00007000060486c0086c0000100006010550104c0170a016ea000060174b0172b016cb0164a0142b00a0a0080a0060a0000700006,
  0x86c0000100006010550104c0170a016ea000060174b0172b016cb012cb0164a0142b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c00650000600086c0105501035,
  0x164a00a0a0080a0060a00007000060008c000200008c01054016ea016ca00112000060086c000060174b0172b0164a0142b00a0a0080a0060a000070000600001000060008c00001000060008c00030,
  0x3000c2a0000600040000600086c0102c014ca000060174b0172b0152b0164a0142b00a0a0080a0060a00007000060086c00020001600008c000c0000950008c0586c008750086c000060104c0172b,
  0x1000060008c00e2a00006000200008c00001000060008c0142a00006000a00008c002300006c0000100006010550174b0172b0164a0142b00c0a00a0a0080a0060a00007000060006c000a00006c,
  0x172b0164a00c0a00a0a0080a0060a00007000060006c000200006c0002000160000060148c0108c000200148c0108c00001000060148c0108c0142a00006000a0000060148c0108c00830001600008c,
  0x148c0108c0102a00006000a0000060148c0108c00830000200008c000200008c001000008c0006c010550103500e2a00006000e00008c0006c01055010350102a00006000a00008c00230000060104c,
  0x60106c0142a00006000c00106c000a0000060146c0106c0083000e2a0000600020001600006c00020000200148c0108c000200148c0108c001000108c0006c010550103500e2a000060000100006,
  0x106c000a00106c00a3000160000060146c0106c000200146c0106c00020000200008c000200008c000c00048c0008c000a00048c0008c00030000060104c0172b0164a00e2a00a0a0080a0060a00007,
  0xa00048c0008c00030000060106c0104c0172b0164a00e2a00a0a0080a0060a00007000060106c0142a000060000100006010550102c0174b0172b0164a0142b00e2a00a0a0080a0060a0000700006,
  0x6c000a00046c0006c00030000060104c0172b0164a00a0a0080a0060a00007000060142a0102a0000600020001400106c0102a00006000200106c00020000200008c000200008c000c00048c0008c,
  0x174b0172b016cb0164a0142b00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c00450000060080c012aa000060002000020000200006c000200006c000e00006c00006000c00046c,
  0xc6c0086c00650001000000601055010350102c0150a014ea014ca012ca000060174b0172b0164a00a0a0080a0060a00007000060486c0086c00140000060104c010350080c0152a0170a016ea00006,
  0x60008c00001000060008c000a00008c000300086c00140000060104c010350080c0152a0170a016ea000060174b0172b016cb012cb0164a0142b00c2b00a0a0080a0060a00007000060086c00060,
  0x586c008750086c000060104c0172b0164a00a0a0080a0060a00007000060008c000200008c0105400e2a00c2a00112000060086c000060174b0172b0164a0142b00a0a0080a0060a000070000600001,
  0x146c0106c00930000060080c012ca000060004000160000060102c0080c012ca000060174b0172b0152b0164a0142b00a0a0080a0060a00007000060086c00020001600008c000c000006000950008c,
  0x600160000060146c0106c0080c0172a0152a0000600140000060146c0080c0152a000060174b0172b016ab0164a0142b00a2b00c0a0080a0060a00007000060146c0106c000600106c0000600020,
  0x140000060080c0152a000060102c0174b0172b0164a0142b00c0a00a0a0080a00007000060106c000200106c00b3000002000060146c0106c0080c0152a0000600160000060106c0080c0172a0152a,
  0x60106c0080c0172a0152a0000600140000060146c0106c0080c0172a0152a0000600140000060146c0080c0152a000060174b0172b016ab0164a0142b00a2b00c0a0080a0060a00007000060106c,
  0x16cb014cb00c2b00006000d60162b0142b000060144c0142c0164a0144a000060012000120001200000600160000060080c0172a0152a000060012000160000060106c0080c0172a0142b0000600160,
  0x174b0164a0144a00a0a0080a0060a000f200007000060108c000010108c000c00108c000a00108c00830000060006c000c00006c000a00006c000300000100006010ca00eca00caa000060300c0080c,
  0x60108c01055010350102c008150174b0164a0144a00a0a0080a0060a000f200007000060108c000010108c000c00108c000a00108c00a30001600108c00001000060108c010550104c0103500815,
  0x1600108c000450104c000060108c000250108c000c00108c000a00108c00830001600008c001400008c000650008c00001000060008c000c00008c000a00008c002300006c00020001400108c00001,
  0x8c0002000140010ac0000600033000060003300006000330000600a3000160010ac00006000330000600033000060003300006008300006c000060008c000c00008c000a00008c002300006c00020,
  0x10ac00c2a00a2a0003200006000c0010ac0148c0102a00a2a0003200006000a0014ac010ac0148c0102a00c2a000320000600a300108c000c00108c000a00108c00830001600008c001400008c00065,
  0x4000020001600006c001400006c00020001600108c000650108c0002000140010ac0000600001
]
private def s4 : State := State.mk 3 4723519686055437586558 11157179742340254441579219321024099727191937 2604648980991995346172 197379 48989770678 58902408630 2379774100696608014392 1143492092887047 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 3), (0, 10, 4), (0, 11, 5)]
private def w4 : List Nat := [
  0x80c0142b000060088c001200088c000c00088c000a00088c000800088c0045000a4b0006c0003000c0c0124b0122a000180001800a2a00006000310064a00006000510082a00006000310062a00006,
  0x80a0060a00007000060144b0142a000060080c0162b000060088c008140150a0130a014ea012ea012ca0128a000060102c0172b016ab012ab0122a00a0a0080a0060a00007000060164b0162a00006,
  0x200006000ac0164b0162a0000600025000ac00020000ac00230000060088c000a00088c000800088c00650008140170a0130a016ea012ea012ca0128a000060104c0152b014ab012ab0122a00a0a,
  0x122a00a0a0080a0060a00007000060164b0162a000060142b000060088c000650088c000200016000006010ac0144b0142a0000600025010ac00020010ac008300000200006000ac0144b0142a00006,
  0x14ca0148a000060104c0152b014ab012ab0122a00a0a0080a0060a00007000060144b0142a000060162b000060088c000a0000060104c0102c0170a016ea016ca0168a000060102c0172b016ab012ab,
  0xc0a00a0a0080a0060a0000700006000ac0164b0162a00032000060002500a4b000ac00006002300108c000650284c0104c00a4b000060108c008300006c00040000a0000060104c0102c0150a014ea,
  0x108c0102c008150172b0152b012eb0164b00e4b0122a00c0a00a0a0080a0060a0000700006000ac0144b0142a000320000600100000060588c0108c0102c008150172b0152b012eb0144b00e4b0122a,
  0x650282c0102c00a4b000060108c00a3000160000060108c0144b0142a000060002000140010ac0164b0162a0003200006000250108c0282c0102c00a4b00006010ac0000600a30000e000006000b5,
  0x142a0003200006000e000006000b50108c0102c008150172b0152b012eb0144b00e4b0122a00c0a00a0a0080a0060a0000700006000ac0164b0162a00032000060002500a4b000ac00006002300108c,
  0x60006c0164b0162a0000600020001400108c0164b0162a000060002000100000060508c0108c0102c008150172b0152b012eb0164b00e4b0122a00c0a00a0a0080a0060a0000700006000ac0144b,
  0x60102c0172b0152b0164b0122a0080a0060a00007000060006c0144b0142a0000600001000060006c0102c0150a014ea014ca014aa0148a000060102c0172b0152b0144b0122a0080a0060a00007,
  0x60106c014ea000060586c0106c000a00586c0106c00830000060102c0124b0080a0060a00007000060164b0144b0162a0142a000060002000001000060006c0104c0170a016ea016ca016aa0168a,
  0x12ca012aa0128a000060102c0172b000060106c016ea000060506c0106c000a00506c0106c00a30000200106c0104c0152b0000601074008150080c0170a0130a012ca012aa0128a000060104c0152b,
  0x60148c0108c00a300106c000a0000060146c0106c008300122b000060124a000180005100c4a000060005100a4a000060002000020000200106c0102c0172b0000601074008150080c0150a0130a,
  0x600230000060144c0172b0164a000060104c0144b0162b00c0a00a0a0080a0060a00007000060008c000200008c000650008c000a00008c00030001400108c000200148c0108c000650108c000a0,
  0x2000100000060008c0104c0142c0152b0170a0144a00006000950106c0102c0164b0142b00c0a00a0a0080a0060a00007000060008c0002000020000ac0000600020000ac00006000330000600033,
  0x164a00006000950106c0104c0144b0162b00c0a00a0a0080a0060a00007000060008c000200008c000650008c000a00008c000300106c000a0000060146c0106c00a30001600106c000200146c0106c,
  0xac0000600020000ac000060003300006000330000600230000060142c0152b0144a000060102c0164b0142b00c0a00a0a0080a0060a00007000060008c00100000060008c0144c0102c0172b0150a,
  0x8c000600008c000500086c0006000c6c0086c00650001200086c0006000c6c0086c004500162b0142b000060144c0142c0164a0144a0000600020001400106c000200146c0106c000200002000020,
  0x6000a0000ac0023000160000ac00140000ac00001000ac008740105501035008150174b0172b0152b0164a0144a00c0a00a0a0080a0060a0000700006000a0000ac000300122b000060008c00001,
  0x144a0124a000060001800e4a000060004000040000400002000160000ac00140000ac00020000ac00001000ac008740105501035008150174b0172b0152b0164a0144a00c0a00a0a0080a0060a00007,
  0x8c000010008c00c2a00a2a00006000c00048c0008c0102a00a2a00006000a00048c0008c0102a00c2a00006002300006c000c00006c000a00006c000300162b0142b0122b000060144c0142c0164a,
  0x6c001400006c000200006c00020001600108c000200108c000010108c00c2a00a2a00006000c00108c0102a00a2a00006000a00148c0108c0102a00c2a0000600830001600008c001400008c00020,
  0x60008c0003000c2b0046c0006c000600046c0006c000500142b000060142c0144a00006000510122b000060124a0005100a2a00006000310104a000060005100e4a0000600040000400002000160,
  0x60008c001400008c000200008c000e00008c00006000c00008c00230010340102c0152b014cb012cb0144a0104a00e4a00c0a00a0a0080a0060a00007000060008c001400008c000200008c00001,
  0x10340170a016ea000060104c0174b0172b0152b0144a00a0a0080a0060a00007000060008c002300162b0006c00020010340102c0152b014cb012cb0144a0104a00e4a00c0a00a0a0080a0060a00007,
  0x200148c0108c00045000060148c0108c000c00108c00a30001600008c001400008c000200008c010340170a016ca000f2000060006c0174b0172b0152b0144a00a0a0080a0060a00007000060008c,
  0x104a00e4a00c0a00a0a0080a0060a00007000060008c000200008c00001000060008c0003000c2b0046c0006c000600046c0006c000500162b000060144c0164a000400002000140000060148c0108c,
  0x20001600008c010340172b016cb012cb0164a0104a00e4a00c0a00a0a0080a0060a00007000060008c000200008c000e00008c00006000c00008c00230001600008c010340172b016cb012cb0164a,
  0xf2000060006c0174b0172b0152b0164a00a0a0080a0060a00007000060008c010340102c0150a014ea000060102c0174b0172b0152b0164a00a0a0080a0060a00007000060008c002300142b0006c,
  0x60144c0142c0164a0144a00006000400002000160000060148c0108c000200148c0108c00045000060148c0108c000c00108c00830001600008c001400008c000200008c010340102c0150a014ca,
  0x2300006c00020001600108c00001000060108c000010108c000c00108c00830001600008c001400008c000250008c00001000060008c000c00008c00230000060006c000c00006c000300162b0142b,
  0x106c008300122b000060124a0005100e2a000060004000020001600006c001400006c00020001600108c000450108c000c00108c00830001600008c001400008c000250006c000060008c000c00008c,
  0xa0a0080a0060a00007000060048c0008c000600048c0008c00050000060146c0106c00001000060142c010350174b0152b0144a0102a000060284c0104c0162b0142b00e2a0080a0060a0000700006,
  0x60106c00a30001600106c000200146c0106c00040000200162b0142b0008c0142c0144a00006000200162b0142b000060008c0144c0164a000060002000095016ab014ab012ab0162b0142b00e2a,
  0xe2a00a0a0080a0060a00007000060048c0008c000600048c0008c00050000060146c0106c00001000060144c010550174b0172b0164a0102a000060282c0102c0162b0142b00e2a0080a0060a00007,
  0x164a0144a0000600020001400106c000200146c0106c00040000200162b0142b000060008c0142c0144a00006000200162b0142b0008c0144c0164a000060002000095016ab014ab012ab0162b0142b,
  0x20001600108c000a00108c00830001600008c001400008c000a00048c0008c002300006c0102a0000600001000060006c00c0c0122a00006000a00046c0006c000300162b0142b000060144c0142c,
  0x60144c0142c0164a0144a0124a0000600020000400164b0144b0162a0142a00006000200162b0142b000060144c0142c0164a0144a0000600c0c0124b0122a0004000020001600006c001400006c,
  0x4000020001600006c001400006c000200006c000650006c000010000601055010350174b0172b0152b0164a0144a00c0a00a0a0080a0060a00007000060006c000a00006c000300162b0142b0122b,
  0x128b0144b0122a0060a00007000060008c0006500a4b0048c0008c000300204c0104c0084b000060106c0083000c0c0124b0122a00006000310102a000060003100e2a0000600040000400004000040,
  0x60008c0104c0102c0170a016ea016ca016aa0166a000060102c0172b0128b0122a0060a00007000060008c00160000060008c0104c0102c0150a014ea014ca014aa0146a000060104c0152b0148b,
  0x8c0104c0102c0150a014ea014ca014aa0146a000060104c0152b0128b0122a0060a00007000060008c0006500a4b0048c0008c000300202c0102c0084b000060106c00a30001600106c0002000001,
  0x104c000060144b0142a0000600020001400106c0002000140000060008c0104c0102c0170a016ea016ca016aa0166a000060102c0172b0168b0128b0164b0122a0060a00007000060008c0000100006,
  0x128a000060104c0152b0124b0060a00007000060106c00001000060104c0080c0172a016ca016aa000060204c0104c0148b0124b0084b0060a00007000060106c00830000060102c0146a0000600151,
  0x128b000060008c000400284c0104c014ab012ab00a8b00a4b000060048c0008c00030000060124b0060a00007000060506c0106c00a30001600106c00814000060106c0080c0130a012ea012ca012aa,
  0x8c008140080c0172a016ca016aa0104a00e4a00c4a00a4a000060204c0104c0148b0128b0084b000060048c0008c00030000060060a00007000060506c0106c00020001600008c001200104c0152b,
  0x8c000800048c0008c000300104c0152b0124b00c0a00a0a0080a0060a00007000060106c000800106c008300102c014ca00006001510102c014aa00006001510102c0148a00006000200002000160,
  0x102c0150a00006001510102c014ea000060002000020001600008c000800048c0008c0003000c0a00a0a0080a0060a00007000060506c0106c000200546c0506c0106c00a30001600106c0002000160,
  0x7000060106c00020001600008c0107404c4c0104c00815012cb000060008c000800048c0008c000300304c0104c0124b00c4b0102a00e2a00a0a0080a0060a00007000060106c000800106c00830,
  0x8c000800048c0008c002300124b0006c0002500c4b000060046c0006c000800046c0006c00030001600106c000c00106c0080c016cb012ca00c4b010750104c0124b0102a00e2a00a0a0080a0060a,
  0x8c000800048c0008c002300164b0124b0102a00e2a00a0a0080a0060a00007000060006c0002000094010550172b0164b0102a00e2a00a0a0080a0060a00007000060008c0002500c4b000060048c,
  0xc4b000060046c0006c000800046c0006c0003000e2a00a0a0080a0060a00007000060102c0152a00020000200007401055008150172b000060008c000940304c01055016cb012cb00c4b000060048c,
  0x284c0104c00a4b000060046c0006c000800046c0006c000300102a00e2a0080a0060a00007000060102c0152a0150a014ea000060014000020001600006c000200006c0000100006000750304c0104c,
  0x14aa000060202c0102c0168b0124b0084b0060a00007000060106c00a30000060104c0166a00006001710102c000060164b0162a0014000140000060014000020001600006c000200006c0000100075,
  0x124b0060a00007000060586c0106c00830001400106c00814000060106c0080c0130a012ea012ca012aa0128a000060102c0172b0124b0060a00007000060106c00001000060102c0080c0152a014ca,
  0x84b000060048c0008c00030000060060a00007000060586c0106c00020001400008c001200102c0172b0128b000060008c000400282c0102c016ab012ab00a8b00a4b000060048c0008c0003000006,
  0x586c0106c008300104c016ca00006001710104c016aa00006001710104c0168a000060002000020001400008c008140080c0152a014ca014aa0104a00e4a00c4a00a4a000060202c0102c0168b0128b,
  0x8c000300102c0172b0124b00c0a00a0a0080a0060a00007000060106c000800106c00a3000020001400008c000800048c0008c0003000c0a00a0a0080a0060a00007000060586c0106c0002005c6c,
  0x8c000300302c0102c0124b00c4b0102a00e2a00a0a0080a0060a00007000060106c000800106c00a300104c0170a00006001710104c016ea0000600020001400106c00020001400008c000800048c,
  0x30001400106c000c00106c0080c014cb012ca00c4b010750102c0124b0102a00e2a00a0a0080a0060a00007000060106c00020001400008c0107404c2c0102c00815012cb000060008c000800048c,
  0x2000094010350152b0144b0102a00e2a00a0a0080a0060a00007000060008c0002500c4b000060048c0008c000800048c0008c002300124b0006c0002500c4b000060046c0006c000800046c0006c,
  0x172a00020000200007401035008150152b000060008c000940302c01035014cb012cb00c4b000060048c0008c000800048c0008c002300144b0124b0102a00e2a00a0a0080a0060a00007000060006c,
  0x60104c0172a0170a016ea000060016000020001400006c000200006c0000100006000750302c0102c00c4b000060046c0006c000800046c0006c0003000e2a00a0a0080a0060a00007000060104c,
  0x142a000060003100c0c0124b0122a0016000160000060016000020001400006c000200006c00001000750282c0102c00a4b000060046c0006c000800046c0006c000300102a00e2a0080a0060a00007,
  0x106c0000004c4c0104c0102c0080c0172a016ca016aa0108a00e8a00c8a00a8a000060204c0104c0152b0148b0128b0084b0122a0060a00007000060106c008300064a00006000510104c000060144b,
  0x700006000ac00032000060003300006002300084b0048c0008c00030008140150a014ea014ca014aa0168a00e8a00c8a00a8a000060106c0152b0128b0122a0060a00007000060508c0108c00a30,
  0x106c00a30001600106c0002000160000060106c0172b0152b0164b0122a0060a00007000060008c000200016000006000b50106c0172b0152b0168b0148b0128b0164b0122a00c0a00a0a0080a0060a,
  0x164b0122a0060a00007000060008c000650084b0048c0008c000300506c0106c0010000006008150080c000060104c0102c0150a014ea014ca014aa000060152b0128b0122a0060a00007000060506c,
  0x7000060106c000800146c0106c00830000060102c0146a000060015100a4a00006000510084a000060002000020008140130a016ea014ea016ca014ca016aa014aa0168a0148a000060172b0152b,
  0x80a0060a00007000060008c000010048c0008c000800048c0008c000300106c010540104c01035008150080c0172a0104a00e4a000060304c0104c0152b014cb012cb00c4b0122a00a0a0080a0060a,
  0x80c0130a012ea000060104c000060152b012cb0122a00a0a0080a0060a00007000060506c0106c000200146c0506c0106c00a30001600106c0002000160000060106c0172b0152b0164b0122a00a0a,
  0x106c00830000060002000020008140130a00e4a00c4a000060172b0152b0164b0122a00a0a0080a0060a00007000060008c000010048c0008c000800048c0008c000300506c0106c001000000600815,
  0x8c000800048c0008c000300106c00001000060104c0104a00e4a000060304c0104c0152b014cb012cb00c4b0122a00a0a0080a0060a00007000060106c000a0000060146c0106c00080000060146c,
  0xa30001600106c00020000e0000060008c0486c0106c010550104c016ea016ca0166a000060106c0172b0152b0164b0122a00a0a0080a0060a00007000060008c0002500c4b0048c0008c000a00048c,
  0x8c000300506c0106c000010000600815000060104c0102c0150a014ea000060152b012cb0122a00a0a0080a0060a00007000060506c0106c000200146c0506c0106c000200546c0146c0506c0106c,
  0x8c04c6c0106c010550081500e4a00c4a000060172b0152b0164b0122a00a0a0080a0060a00007000060008c00001000060144c0164a00e4a0000600c4b0048c0008c000a00048c0008c000800048c,
  0x80a0060a00007000060046c0006c000800046c0006c00030000060144c0164a0104a00e4a00006001400014000006001400000600120000060102c0152a0150a014ea014ca00006000200002000020,
  0x164b0162a000400004000040000400004000020001600006c008140152b0164a0122a00e2a00c0a00a0a0080a0060a00007000060006c01054010350102c008150152b012ab0164a0122a00e2a00c0a,
  0x84b0048c0008c000300586c0106c0010000006008150080c000060104c0102c0170a016ea016ca016aa000060172b0128b0122a0060a00007000060586c0106c008300064a00006000510102c00006,
  0x102c0172b0168b0128b0084b0122a0060a00007000060106c00a3000020008140130a016ea014ea016ca014ca016aa014aa0168a0148a000060172b0152b0144b0122a0060a00007000060008c00065,
  0x122a00c0a00a0a0080a0060a0000700006000ac00032000060003300006002300084b0048c0008c000300106c000000104c04c2c0102c0080c0152a014ca014aa0108a00e8a00c8a00a8a000060202c,
  0x17100a4a00006000510084a0000600020001400106c0002000140000060106c0172b0152b0144b0122a0060a00007000060008c000200014000006000b50106c0172b0152b0168b0148b0128b0144b,
  0x8c000300586c0106c0010000006008150080c0130a012ea000060102c000060172b012cb0122a00a0a0080a0060a00007000060586c0106c000200146c0586c0106c00830000060104c0166a00006,
  0x122a00a0a0080a0060a00007000060106c000800146c0106c00a3000020008140130a00e4a00c4a000060172b0152b0144b0122a00a0a0080a0060a00007000060008c000010048c0008c000800048c,
  0x172b0152b0144b0122a00a0a0080a0060a00007000060008c000010048c0008c000800048c0008c000300106c010340102c008150080c0152a0104a00e4a000060302c0102c0172b016cb012cb00c4b,
  0x102c0170a016ea000060172b012cb0122a00a0a0080a0060a00007000060586c0106c000200146c0586c0106c0002005c6c0146c0586c0106c008300000600020001400106c0002000140000060106c,
  0x152b0144b0122a00a0a0080a0060a00007000060008c00001000060142c0144a00e4a0000600c4b0048c0008c000a00048c0008c000800048c0008c000300586c0106c000010000600815000060104c,
  0x102c0172b016cb012cb00c4b0122a00a0a0080a0060a00007000060106c000a0000060146c0106c00080000060146c0106c00a3000020000200008c04c6c0106c010350081500e4a00c4a000060172b,
  0x146a000060106c0172b0152b0144b0122a00a0a0080a0060a00007000060008c0002500c4b0048c0008c000a00048c0008c000800048c0008c000300106c00001000060102c0104a00e4a000060302c,
  0x60142c0144a0104a00e4a00006001600016000006001600000600120000060104c0172a0170a016ea016ca0000600020001400106c00020000e0000060008c0486c0106c010350102c014ea014ca,
  0x1400006c008140172b0144a0122a00e2a00c0a00a0a0080a0060a00007000060006c01034008150172b012ab0144a0122a00e2a00c0a0080a0060a00007000060046c0006c000800046c0006c00030,
  0x60106c0168b0148b0128b0084b000060048c0008c000300586c0106c000800586c0106c008300102c0124b0060a00007000060164b0144b0162a0142a00006000400004000040000400004000020,
  0x800506c0106c00a30000200106c0104c0152b0000600020008140080c0150a012ea012ca012aa0128a0126a000060106c0172b0152b000060008c00094010750106c0150a00e4a00c4a00a4a0064a,
  0x170a012ea012ca012aa0128a0126a000060106c0172b0152b000060008c00094010750106c0170a00e4a00c4a00a4a0064a000060106c0168b0148b0128b0084b000060048c0008c000300506c0106c,
  0x106c000800486c0106c0000600830000060102c0172b0152b0122a0060a000070000600c0c0164b0144b0124b0162a0142a0122a000060002000020000200106c0102c0172b0000600020008140080c,
  0x2000020000200107400815000060106c016ea000060486c0106c000800486c0106c0000600a300107400815000060106c014ea000060486c
]
private def s5 : State := State.mk 3 4725826092289617023102 11157179742340254441579219321024099727191937 2595356981850483260668 197379 48989808566 58902407606 2370478671065715310636 4573968371548179 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 2), (0, 10, 3), (0, 11, 5)]
private def w5 : List Nat := [
  0x60106c017440172a014ca010ca00eca00caa000060304c0104c0152b012cb0144b00c4b0122a00a0a0080a00007000060106c00830000060013100c0c0124b0122a00006001310084a0000600051,
  0x500106c00140000060104c0082c0174a014ca014aa000060152b012cb0144b00c4b0122a00a0a0080a00007000060106c00a30001600106c00140000060104c0152b0144b0122a00a0a0080a00007,
  0x10008c010740106c010550104c0082c008150174a014ca014aa000060152b0144b0122a00a0a0080a000070000600140000060082c0152b0144b0122a00a0a0080a00007000060008c000a00008c,
  0x80c000060144b00e4a00a0a0080a00007000060146c000f10008c0000003c8c000950008c0486c010750106c0104c0082c0174a0150a000060080c0122a00a0a0080a00007000060008c001200008c,
  0xe0000e0000e00000600001000060008c0106c00006010740106c010550104c05c2c0082c008150080c0174a014ca014aa000060152b00e8a0144b0122a00a0a000070000600160000060008c0082c,
  0x106c008300080c00006001310080c00006001310000600131012aa000060002000160000060106c0104c0082c0174a014ca014aa000060152b0144b0122a00a0a0080a00007000060106c00040000e0,
  0x60088c000400088c000450088c00140000060082c0152b012aa0122a0080a0060a00007000060088c000a00088c004500104c0144b000060106c012c4012aa0144b00c4b0080a0060a0000700006,
  0x4000140000060080c0152b012ca012aa0122a0080a0060a00007000060088c001200088c000250088c000c00088c012ca000a00088c0065000140000060152b012ca012aa0122a0080a0060a00007,
  0x82c0152b012aa0122a0080a0060a00007000060088c000a00088c004500144b000060106c00025012ca012aa000060106c012c4012aa0144b00c4b0080a0060a00007000060106c00a30001600106c,
  0x60a00007000060088c001200088c000250088c000c00088c012ca000a00088c0065000140000060082c0152b012ca012aa0122a0080a0060a00007000060088c000400088c000450088c0014000006,
  0x106c00a30001600106c001200106c0104c0152a00006012c4012aa00c4b0080a0060a00007000060106c00830000060152a0144b0080c000200004000140000060080c0152b012ca012aa0122a0080a,
  0x250011200006000010008c00001000060008c000a00008c000500106c00814012ea00c0a00a0a0080a0060a00007000060152a012ca012aa000060106c012c4012aa00c4b0080a0060a0000700006,
  0x80c0000600140000060082c008150144b00c0a00a0a0080a0060a00007000060172a012ca012aa000060104c0080c0000600020001200106c0152a0000600040000450008c001400008c001200008c,
  0x106c0104c0152a00006000450304c0104c00c4b000060106c00830000060152a0144b0080c001310080c00006001310080c00006001200000200006008150172a0152a012ca012aa0144b000060104c,
  0x815012ea00a0a0080a0060a00007000060152a012aa000060106c00040000450008c001400008c001200008c000010008c000400008c000a00008c0005000c4b000060106c00a30001600106c00120,
  0x172a0152a012aa0144b000060104c0080c0000600140000060082c0144b00a0a0080a0060a00007000060172a012aa000060104c0080c0000600020001200106c0152a0000600140000060106c0104c,
  0x1200106c0104c0152a00006012c400c4b00a0a0080a0060a00007000060106c00830000060152a0144b0080c001310080c00006001310080c000060013100006001200012000120000020000600815,
  0x1200106c0152a000060014000006010750106c0104c00815012ea00c0a00a0a0080a0060a00007000060152a012ca000060106c012c400c4b00a0a0080a0060a00007000060106c00a30001600106c,
  0x80c0000600120001200012000002000060172a0152a012ca0144b000060104c0080c0000600140000060082c0144b00c0a00a0a0080a0060a00007000060172a012ca000060104c0080c0000600020,
  0x60106c000200146c0106c017440172a000060304c0104c0144b00c4b0162b00a0a0080a0060a00007000060106c008300082c000060124a001200012000002000060172a0152a0144b000060104c,
  0x200008c000e0000950106c0104c00e4b000060008c00030000060144b00c4b0162b00a0a0080a0060a00007000060106c00a30001600106c00140000060104c0144b0162b00a0a0080a0060a00007,
  0x200000100006000ac00006000250144b000ac0000600020000ac0000600001000ac000060023000c4b0008c000300106c00020001600008c00140000060008c0104c0082c0174a014ca014aa00006,
  0x7000060008c0002000140000060174b0164b00a0a0080a0060a0000700006000ac0000600020000ac0000600001000ac000060002500c4b000ac00006002300144b0008c000200008c000010008c,
  0x14ca014aa000060144b0162b00a0a0080a0060a00007000060106c000200146c0106c00020000a000006000950008c010750104c0174a016ca016aa000060008c000060164b0144b00a0a0080a0060a,
  0x302c0082c0144b0162b00c2b0080a00007000060086c000a00086c00450000a0000060284c0104c014ab012ab0144b00a4b0162b0080a0000700006000b6000060002000160000060106c0082c0174a,
  0x1055008350174b0172b0152b016ca014ca010ca00e2a000060086c0080c0144b0162b00c2b0080a00007000060088c000a00088c006500086c00140000060104c0082c0080c0174a0152a014aa00006,
  0x16cb0144b0162b00c0a0080a0000700006000ac0003000c2b0008c000a00008c0005000160000060086c0080c0144b0162b0080a00007000060088c001200088c000250088c00120000060088c00875,
  0xc0a0080a0000700006000ac000c0000ac0023000001000060164b0144b00c0a0080a0000700006000ac000250144b000ac00025000ac00001000ac00020000950346c0086c0302c0082c0080c00006,
  0x82c0144b0162b0080a00007000060008c000250008c0002000001000060164b0144b00c0a0080a0000700006000ac000250144b000ac00025000ac00001000ac000e0000060008c016cb0144b0162b,
  0xc4b00006000ac0023000160000ac000e000006000ac0086c0104c0082c0174a014ca014aa000060000100006000ac012e400eca0000600001000060304c0104c014cb00c4b00006000ac0003000006,
  0x162b0142b0080a00007000060008c0002000160000ac000e000006000ac0086c0104c0082c0174a014ca014aa0000600020000ac0000100006000ac012e400eca0000600001000060304c0104c014cb,
  0x174a0170a0130a012ea016ca012ca000060082c0172b0144b0080a0000700006000ac0000600025000ac000060002500c2b000ac00006000a0000ac00006002500162b0008c00140000060086c0080c,
  0x16ea016ca000060082c0144b0162b0080a00007000060086c001400086c000400004000140000060086c0080c0174b0142b0080a0000700006000ac00006008740086c0104c05c2c008350082c00815,
  0x8c001200104c0152b000060008c000e00104c00e4b000060008c000200008c00030000060080c0144b0162b00c2b0080a00007000060086c000a00086c0065000120000060086c0104c0172a0170a,
  0xac00020000950346c0086c0302c0082c0080c00006016cb0144b0162b00c0a0080a0000700006000ac0003000c2b0008c000a00008c000500086c00020001600008c00140000060104c0152b00006,
  0xac00001000ac000e0000060008c016cb0144b0162b00c0a0080a0000700006000ac000c0000ac0023000001000060164b0144b00c0a0080a0000700006000ac000250144b000ac00025000ac00001,
  0x8c0080c0174b0172a0130a012ca00e2a000060086c0082c0144b0162b0080a00007000060008c000250008c0002000001000060164b0144b00c0a0080a0000700006000ac000250144b000ac00025,
  0x600025000ac000060002500c2b000ac00006000a0000ac00006002500162b0008c000e0000060008c0082c0174a0150a014ea014ca000060080c0162b0142b0080a00007000060008c0014000006,
  0x60080c0144b0162b0080a00007000060086c001200086c000400004000140000060080c0174b0142b0080a0000700006000ac0000600120000060086c0082c0172b0144b0080a0000700006000ac,
  0x80a0060a00007000060106c00830000060152a012aa0144b0082c0080c001310080c00006001310080c00006001310080c0000600131000060004000140000060086c0104c0174a0170a016ea016ca,
  0x60106c012c4012aa00c4b0162b0080a0060a00007000060106c00a30001600106c001200106c0104c0152a0000600140000060106c0152a0130a012ea012ca012aa00006012c4012aa00c4b0162b,
  0x60172a012ca012aa000060086c000c00086c000a00086c006500172a0104c0080c0000600020001200106c0152a0000600140000060106c0152a012ca012aa0000600001000060152a012ca012aa,
  0x6c01724016cb012aa0164b0144b0162b00a0a0080a0060a00007000060302c0082c012ca00c2b000060006c000a00006c00050000400086c0172a00006000400086c0172a012ca012aa0000600001,
  0x80a0060a00007000060008c000250008c0002500c4b0008c000300142b000060006c008140130a012ea0164b0144b00c0a00a0a0080a0060a00007000060172a0130a012ea012ca000060006c00025,
  0x12ca012aa0164b0162b00a0a0080a0060a00007000060008c000250008c0002500c4b0008c0023001724012ca012aa0164b00a0a0080a0060a00007000060008c01724012ca012aa0164b0162b00a0a,
  0x16ca014ca014aa0142a00006012ca012aa0144b00a0a0080a0060a00007000060082c0172a0162b000060006c0002001724012ca012aa0164b00a0a0080a0060a00007000060008c000200008c01724,
  0x60172a0152a012aa0144b000060104c0082c0080c0000600120001200012000002000060172a0152a012ca012aa0144b000060104c0082c0080c0000600040000a0000060006c0104c0170a016ea,
  0x60124a00006000510086c0008000c6c0086c0045000e4a000060005100c4a000060012000120001200000600002000060172a0152a012ca0144b000060104c0082c0080c00006001200012000002,
  0x7000060008c000800048c0008c00050000e0000060088c010550104c0174a016ea016ca000060086c00c0a00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c006500082c0122b,
  0x142b00c0a00a0a0080a0060a0000700006000ac00052000060005300006002500162b0008c000e0000060008c01055008350082c0174a014ea014ca000060086c0162b0142b00c0a00a0a0080a0060a,
  0x12aa0128a000060104c0162b00c0a00a0a0080a0060a00007000060108c000c0000060148c0108c008300506c0086c0080c0142b000060144a0000600040000400014000006000b50086c0174b0172b,
  0x600ccc014ac0086c00112000060162b00c0a00a0a0080a0060a0011200007000060008c00001000060008c000c00008c00030001600108c000200148c0108c010940108c008750086c008150080c,
  0x60172b00c0a00a0a0080a0060a0000700006000ac00020000ac0010000006000b50008c0162b00c0a00a0a0080a0060a001120000700006000ac0000100006000ac000c0000ac002300008c00120,
  0x1200088c0008000c8c0088c006500162b000060144c0164a0002000001000060008c008750086c0000600c0a00a0a0080a0060a00007000060008c000200008c0002001054008150080c012aa0128a,
  0x142b000060008c000400014000006000b50086c0174b0172b0164a0142b00c0a00a0a0080a0060a0000700006000ac00052000060005300006002500082c0122b000060008c000800048c0008c00050,
  0x86c001400086c000400004000140000060008c0086c01055008350174b0172b0164a0122b00c0a00a0a0080a0060a0000700006000ac000520000600080004ac000ac0005200006002500086c0080c,
  0x12aa0128a000060104c000060080c0142b0102b00c0a00a0a0080a0060a00007000060144a000060124b000ac0000100006000ac000c0000ac000300008c000800048c0008c000500082c0162b00006,
  0xac0023000020000ac01054008350170a016ea016ca014aa0148a000060082c0122b0102b00c0a00a0a0080a0060a00007000060172b0124a000060144b000ac01054008150080c0170a016ea016ca,
  0x144b000ac01054008150080c0170a016ea016ca012aa0128a000060104c000060080c0142b0102b00c0a00a0a0080a0060a00007000060144a000060124b000ac00100000ac0000100006000ac000c0,
  0x144b0122b00c0a00a0a0080a0060a00007000060008c0002000020000ac01054008350170a016ea016ca014aa0148a000060082c0122b0102b00c0a00a0a0080a0060a00007000060172b0124a00006,
  0x4000001000060008c0082c0150a014ea014ca0104a000060080c0124b0142b00c0a00a0a0080a0060a00007000060008c000c0000060008c0104c0080c0130a012ea012ca0104a000060082c0172b,
  0x162b0142b00c0a00a0a0080a0060a0000700006000ac0144c0164a000520000600080004ac000ac00006002500086c0082c0122b000060008c000800048c0008c000500086c0008000c6c0086c00650,
  0x80c0142b000060008c0004000120000060008c008150174b0172b0162b0142b00c0a00a0a0080a0060a0000700006000ac0144a000520000600120000060008c0086c01055008150174b0172b0164a,
  0x60a0000700006000ac0124a00052000060012000006000b50086c0174b0172b0164a0162b0122b00c0a00a0a0080a0060a0000700006000ac0144c0164a000520000600080004ac000ac0000600250,
  0x80a0060a0000700006000ac0144a000520000600080004ac000ac00006002500162b0008c00040008340150a014ea012ea014ca012ca000060486c0086c0174b0172b0162b0122b00c0a00a0a0080a,
  0x12ea014ca012ca000060486c0086c0080c0174b0172b0142b0122b00c0a00a0a0080a0060a0000700006000ac0124a00052000060012000006000b50086c0080c0174b0172b0142b0122b00c0a00a0a,
  0xa0a0080a0060a00007000060174b0144a000060124b000ac0000100006000ac000c0000ac000300008c000800048c0008c000500080c0162b000060086c001200086c0004000040008340150a014ea,
  0x16ea016ca014aa0148a000060104c000060082c0122b0102b00c0a00a0a0080a0060a00007000060124a000060144b000ac01054008150170a016ea016ca012aa0128a000060080c0142b0102b00c0a,
  0x16ca012aa0128a000060080c0142b0102b00c0a00a0a0080a0060a00007000060174b0144a000060124b000ac00100000ac0000100006000ac000c0000ac0023000020000ac01054008350082c0170a,
  0x8c0002000020000ac01054008350082c0170a016ea016ca014aa0148a000060104c000060082c0122b0102b00c0a00a0a0080a0060a00007000060124a000060144b000ac01054008150170a016ea,
  0x14ca0104a000060080c0174b0124b0142b00c0a00a0a0080a0060a00007000060008c00001000060008c0080c0130a012ea012ca0104a000060082c0144b0122b00c0a00a0a0080a0060a0000700006,
  0x60104c0144b0162b00c0a00a0a0080a0060a00007000060106c000200146c0106c000c0000060146c0106c008300082c0122b000060124a0004000040000c0000060008c0104c0082c0150a014ea,
  0x164a000060144b0162b00c0a00a0a0080a0060a000f20000700006000800008c000500106c000c0000060146c0106c00a30001600106c00120000060106c0082c0172b0150a014ea014aa0148a0164a,
  0x8350082c0150a014ca000060174b0172b0164a0162b0142b00c0a00a0a0080a0060a00007000060008c0144c0164a00006000250008c010740106c010550174b0142b000f200006010750144c0172b,
  0xc0a00a0a0080a0060a00007000060106c000200146c0106c0004001074010550104c0170a016ca000060174b0172b0162b0142b00c0a00a0a0080a0060a00007000060008c0144a000060107401055,
  0x7000060106c000c0000060146c0106c008300080c0162b0142b000060144c0164a0144a000060002000120000060106c0082c014aa0148a000060082c000060144c0172b0164a000060144b0162b,
  0x60a000f20000700006000800008c000500106c000c00106c00a3000160000060146c0106c000200146c0106c00140000060106c0080c0130a012ea000060104c0174b0164a00c0a00a0a0080a0060a,
  0x1055008150080c0130a012ca000060174b0172b0164a0122b00c0a00a0a0080a0060a00007000060008c000010008c010740106c010550172b0122b000f200006010750174b0164a00c0a00a0a0080a,
  0x124a00006000510104a000060005100e4a000060004000020000200106c00140000060106c0080c012aa0128a000060080c000060174b0164a00c0a00a0a0080a0060a00007000060106c0004001074,
  0x60a00007000060086c001400086c00001000060104c0082c0174a014aa0148a000060302c0082c012cb0162b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c004500082c0122b00006,
  0xe00008c000200008c00030000060162b00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c0065000001000060086c0104c0170a016ea016ca000060082c0172b0162b00a0a0080a,
  0x174a0170a016ea000060104c014cb000060008c000300000600a0a0080a0060a00007000060486c0086c00020001600008c00120000060008c0082c014aa0148a000060104c000060008c000200008c,
  0x86c006500080c0142b000060144a000060004000020000200008c000800008c0082c0170a016ea016ca014ca014aa0148a000060104c000060008c000200008c000e00008c00140000060086c0104c,
  0x80c0174b0162b00a0a0080a0060a00007000060086c001200086c00001000060104c0080c0172a012aa0128a000060300c0080c014cb0162b00c2b00a0a0080a0060a00007000060086c0008000c6c,
  0x128a000060104c000060008c000e00008c000200008c00030000060162b00a0a0080a0060a00007000060506c0086c0002000c6c0506c0086c0045000001000060086c0104c0170a016ea016ca00006,
  0x8c00120000060086c0104c0172a0170a016ea000060104c012cb000060008c000300000600a0a0080a0060a00007000060506c0086c00020001600008c000200008c00140000060008c0080c012aa,
  0x82c00c2b000060086c0008000c6c0086c004500162b000060144c0164a0004000020000200008c000200008c000800008c0080c0170a016ea016ca012ca012aa0128a000060104c000060008c000e0,
  0x152a000060104c016cb0164a00a0a0080a0060a00007000060108c008140080c0152a0170a016ea000060082c000060104c016cb0164a00a0a0080a0060a00007000060108c000200108c008300302c,
  0x108c008140080c0152a0170a016ea000060082c0080c00006016cb0164a00a0a0080a0060a00007000060108c000250108c000200108c00a3000160000060148c0108c000c0000060108c0082c0172b,
  0x200108c008300300c0080c00c2b000060086c0008000c6c0086c00650001400086c00020008140152a0170a016ea014aa0148a000060082c0080c00006016cb0164a00a0a0080a0060a0000700006,
  0x8140152a0170a016ea000060080c000060104c016cb0164a00a0a0080a0060a00007000060108c000c0000060108c0080c0174b0152a000060104c016cb0164a00a0a0080a0060a00007000060108c,
  0x60a00007000060108c008140080c0152a0170a016ea012aa0128a000060082c0080c00006016cb0164a00a0a0080a0060a00007000060108c000250108c000200108c00a3000160000060148c0108c,
  0x162b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c004500082c0122b000060124a00040001200086c00020008140152a0170a016ea000060082c0080c00006016cb0164a00a0a0080a,
  0x108c000200148c0108c000400304c0104c0144b0162b00a0a0080a0060a00007000060108c008300086c00160000060144c0104c0082c0172b016cb014aa0148a0164a000060302c0082c012cb0144b,
  0x172b0164a000060144b0162b00a0a0080a0060a00007000060108c00a30001600108c00120000060108c0082c0172b014ca014aa0148a0164a000060104c0144b0162b00a0a0080a0060a0000700006,
  0x60086c0174b0172b0164a0162b0142b00a0a0080a0060a0000700006000ac0144c0164a000060002500c2b004ac000ac00080004ac000ac000500108c00025000060148c0108c00001000060144c,
  0x162b00a0a0080a0060a00007000060108c000200148c0108c00040010540104c016ea014ea016ca014ca000060086c0174b0172b0162b0142b00a0a0080a0060a0000700006000ac0144a0000600140,
  0x486c0086c0065000002000060086c0144a0000600140000060086c0144c0164a0000600020008340130a016ea016ca014ca014aa0148a000060586c0086c0082c000060144c0172b0164a000060144b,
  0xa0a0080a0060a00007000060108c008300486c0086c00001000060082c0080c0130a012ea000060144c0172b016cb0164a000060144b0162b00a0a0080a0060a00007000060486c0086c0002000c6c,
  0x108c00a30001600108c000800108c008750086c0082c0172b014ca014aa0148a0164a000060104c0144b0162b00a0a0080a0060a00007000060108c000200148c0108c000400304c0104c0144b0162b,
  0xac0144c0164a000060002500c2b004ac000ac00080004ac000ac000500108c00025000060148c0108c0016000006008750086c0144c0172b0164a000060144b0162b00a0a0080a0060a0000700006,
  0x12ea016ca012ca000060174b0172b0162b0142b00a0a0080a0060a0000700006000ac0144a0000600834014ea012ea014ca012ca000060174b0172b0164a0162b0142b00a0a0080a0060a0000700006,
  0x60004000002000060486c0086c0144a0000600020000c000006008750086c0144c0172b0164a000060144b0162b00a0a0080a0060a00007000060108c000200148c0108c00040010540104c016ea,
  0x500506c0086c00001000060082c0080c0150a014ea000060174b016cb0164a00a0a0080a0060a00007000060506c0086c0002000c6c0506c0086c004500080c0162b0142b000060144c0164a0144a,
  0x60a00007000060086c0008000c6c0086c0065000040008140130a014ea012ea014ca012ca000060174b0172b0164a0122b00a0a0080a0060a00007000060008c000010048c0008c000800048c0008c,
  0xa0a0080a0060a00007000060008c000010048c0008c000800048c0008c000500086c000000104c0082c05c0c0080c0172a010ca00eca000060300c0080c0174b016cb014cb0164a00c2b00a0a0080a,
  0x6c00030000060080c0174b0172b0164a0162b0142b0122b00a0a0080a0060a00007000060144c0164a0144a0124a000060004000040001200086c0004000120000060086c0174b0172b0164a0122b,
  0x400004000020000200006c000200006c000200006c0000100006000750104c000060006c000c0
]
private def s6 : State := State.mk 3 158495015378276592601083269246 11168071437186753149568093608451097430994817 2595360412313877019900 197379 49008650166 58902407606 2370478671065715310636 4573968371548179 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 2), (0, 10, 3), (0, 11, 5)]
private def w6 : List Nat := [
  0x60104c0144b0080a0060a00007000060106c000200106c017440172a014ca014aa000060284c0104c0144b00a4b0080a0060a00007000060106c008300082c000060124a001310084a0000600051,
  0x174a014ca014aa000060144b0080a0060a00007000060106c000200146c0106c008340082c0174a0150a014ea014ca014aa000060144b00a4b0080a0060a00007000060106c00a30001600106c00140,
  0x104c0082c0080c0174a0152a000060082c0144b0080a00007000060086c00450000a0000060082c0080c016ab0144b0080a0000700006000b600a4a0000600051000060002000160000060106c0082c,
  0x8c00001000060008c000010008c0005000160000060086c0080c0144b00e2a00a0a0080a00007000060088c001200088c000010000600c8c0088c00001000060088c0065000c6c0086c0014000006,
  0x6010ac0000100006010ac000a0010ac008300008c00140000060086c0080c00e2a00a0a0080a00007000060008c008340082c008150174a014ca000060082c0144b00e2a00a0a0080a0000700006,
  0x10ac00a3000160010ac017240152a0150a016ca014ca016aa000060104c0144b00e2a00a0a0080a0000700006010ac008340082c008150174a016ca016aa000060104c0144b00e2a00a0a0080a00007,
  0x2000160000060086c0082c0080c000060144b00e2a00a0a0080a0000700006010ac00160000060086c0082c0080c000060144b00e2a00a0a0080a0000700006010ac0000100006010ac000a0014ac,
  0x8c000a00048c0008c00030000060080c0144b0080a00007000060086c00650000a00086c0104c0080c0172a0152a016ca014ca016aa000060082c0144b0080a00007000060086c001400086c00040,
  0x82c0144b00e2a00a0a0080a00007000060008c00001000060008c000010008c0005000c6c0086c00020001600008c00140000060104c0152b000060008c001200104c0152b000060008c000200048c,
  0x80a0000700006010ac0000100006010ac000a0010ac008300008c0000003c8c0008c0082c0174a014ca014aa000060080c00e2a00a0a0080a00007000060008c017440172a014ca012ca000060086c,
  0xa0014ac010ac00a3000160010ac017240152a0150a016ca014ca016aa000060104c0144b00e2a00a0a0080a0000700006010ac008340082c008150174a016ca016aa000060104c0144b00e2a00a0a,
  0x86c000400002000160000060086c0082c0080c000060144b00e2a00a0a0080a0000700006010ac00160000060086c0082c0080c000060144b00e2a00a0a0080a0000700006010ac0000100006010ac,
  0x750284c0104c014ab012ab000060046c0006c000300144b00e2a00007000060013100e4a000060004000140000060086c0104c0174a016ca016aa000060080c0144b0080a00007000060086c00120,
  0x80a00007000060046c0006c000500080c00006001310080c0000600020001600006c001400104c0152b000060006c008340082c008150174a014ca014aa000060104c0152b000060006c000a000006,
  0x14aa000060082c012ca012aa0144b00e2a0080a00007000060006c00001000060144c0164a00006012ca012aa0144b00e2a0080a00007000060006c00140000060082c0152b012ca012aa0144b00e2a,
  0x60108c012a40126a0144b00e2a0080a00007000060108c008300006c00100000060006c008350082c0174a000060080c012ca012aa00e2a0080a00007000060006c008340082c008150174a014ca,
  0x108c00a30001600108c017240152a016ca014ca016aa014aa0104a000060104c012ca012aa0144b00e2a0080a00007000060108c00001000060104c012ca012aa0144b00e2a00c0a00a0a0080a00007,
  0x8350082c0080c0104a00006012ca012aa0144b00e2a0080a00007000060108c0000100006012ca012aa0144b00e2a00c0a00a0a0080a00007000060108c012a40126a0144b00e2a0080a0000700006,
  0x144b00e2a0080a00007000060006c00025000060046c0006c00120000060104c0082c008150152b0130a012aa0144b00e2a0080a00007000060046c0006c00050000060013100006000400002001054,
  0x174a0172a014ca000060080c012aa00e2a0080a00007000060006c01724014ca014aa0164b00006000750082c012aa0144b0102a00e2a0080a00007000060006c00001000060144c0164a00006012aa,
  0x6010950104c0130a012aa0144b00e2a00a0a0080a00007000060108c00001000060108c012a40126a0144b00e2a0080a00007000060108c008300006c000c0000060006c0104c008350082c00815,
  0x108c00001000060108c012a40126a0144b00e2a0080a00007000060108c00a30001600108c017240152a016ca014ca016aa014aa0104a000060104c012aa0144b00e2a0080a00007000060108c00001,
  0x82c0080c00006000400002000074010550082c0080c0104a00006012aa0144b00e2a0080a00007000060108c00074010550082c008150080c00006012aa0144b0102a00e2a00a0a0080a0000700006,
  0xe2a0080a00007000060104c0082c0080c00006001200012001524012aa0164b0144b00e2a0080a00007000060104c0082c0080c000060012001524012aa0164b0144b00e2a0080a00007000060104c,
  0x80c00006001310080c000060004000001000060104c000060082c0080c014ca014aa000060080c0174b0164a0080a00007000060144c0164a0144a0000600120001200012000006015240164b0144b,
  0x152a000060104c0130a012ea012ca012aa000060106c017440172a014ca014aa000060082c012ca0144b0080a0060a00007000060284c0104c012aa00a4b000060106c0083000006001310000600131,
  0x12ca012aa0080a0060a00007000060088c000400088c000450088c008340082c008150152b0130a012ea012ca012aa0080a0060a00007000060088c004500104c0144b000060106c001400106c0080c,
  0x60106c00a30001600106c0004000160000060080c012ca012aa0080a0060a00007000060088c001200088c000250088c000a00088c00650017240152a0150a014ea016ca014ca016aa014aa00006,
  0x12ca012aa0080a0060a00007000060088c004500144b000060106c00025012ca012aa000060106c017440172a0150a014ea014ca014aa000060082c012ca0144b0080a0060a0000700006012aa00a4b,
  0xa00088c00650017240152a016ca014ca016aa014aa000060082c012ca012aa0080a0060a00007000060088c000400088c000450088c00120000060104c0282c008350082c008150152b0130a012ea,
  0x172a0152a012ca012aa0144b000060104c0082c0080c00006000200004000120000060088c0106c0104c0082c0152a000060080c012ca012aa0080a0060a00007000060088c001200088c000250088c,
  0xa0000060146c0106c0083000c4a000060005100a4a0000600120001200012000006001200012000002000060172a0152a012aa0144b000060104c0082c0080c000060012000120001200000200006,
  0x3300006002300144b0008c000a00048c0008c00030008140080c0130a012ea0128a000060144b00c0a00a0a0080a0060a00007000060108c000a0000060148c0108c00a300104c0124b000060106c,
  0x600230000060164b0144b00c0a00a0a0080a0060a00007000060008c00020008140080c0130a012ea0148a0128a000060174b0152b0164b00c0a00a0a0080a0060a0000700006000ac0003200006,
  0x7000060108c000a0000060148c0108c00a300104c0144b000060106c0002000020008140080c0130a012ea0148a0128a000060174b0152b00006000ac0003200006000a0004ac000ac0174b00032,
  0x152b0164b00c0a00a0a0080a0060a0000700006000ac00032000060003300006002300124b0008c000a00048c0008c00030008340082c008150150a014ea0148a000060124b00c0a00a0a0080a0060a,
  0x60172b0152b00006000ac0003200006000a0004ac000ac0172b000320000600230000060164b0124b00c0a00a0a0080a0060a00007000060008c00020008140080c0130a012ea0128a000060172b,
  0xac0003200006000a0004ac000ac0003200006002300144b0008c000a00048c0008c000300124b000060106c000a0000060146c0106c00a30001600106c0002000020008140080c0130a012ea0128a,
  0x320000600230000060172b0164b0144b00c0a00a0a0080a0060a00007000060008c00020008140080c0150a014ea0148a0128a000060174b0172b0152b0164b00c0a00a0a0080a0060a0000700006,
  0x4ac000ac0003200006002300124b0008c000a00048c0008c000300144b000060106c0002000020008140080c0150a014ea0148a0128a000060174b0152b00006000ac0003200006000a0004ac000ac,
  0x60174b0164b0124b00c0a00a0a0080a0060a00007000060008c00020008140080c0130a012ea0128a000060174b0172b0152b0164b00c0a00a0a0080a0060a0000700006000ac0003200006000a0,
  0x600151000060015100006001310104a000060005100e4a00006000200002000020008140080c0130a012ea0128a000060172b0152b00006000ac0003200006000a0004ac000ac000320000600230,
  0x60008c00001000060048c0008c000a00048c0008c000300082c0148a0102a00e2a00a0a0080a00007000060086c00140000060086c0148a00001000060086c0008000c6c0086c00450000060082c,
  0x80c0148a0102a00e2a00a0a0080a00007000060086c001200086c00001000060086c000800086c0065000020000200008c00094008350152b0148a000060008c000940086c010550104c008150152b,
  0x8000c6c0086c004500082c000060004000020000200008c000940086c010550104c008350152b0148a000060008c00094008150152b000060008c00001000060048c0008c000a00048c0008c00030,
  0x152b014ca0148a0102a00e2a00a0a0080a00007000060086c0008000c6c0086c006500152400006010550082c014ca0148a0102a00e2a00a0a0080a00007000060086c001400086c0148a000c00086c,
  0x102a00e2a00a0a0080a00007000060104c0082c0080c000060004001524014ca0148a00006010550080c014ca0148a0102a00e2a00a0a0080a00007000060086c001200086c001400104c008350080c,
  0x80a00007000060086c00140000060086c008140080c0174a0152a000060082c0102a00e2a00a0a0080a00007000060086c0008000c6c0086c00450000060082c000060014000140015240148a0126a,
  0x7000060006c008140174a014ca000060082c0102a00e2a00a0a0080a00007000060006c00001000060046c0006c000800046c0006c00050008140080c0152a014ca000060082c0102a00e2a00a0a,
  0x82c000060104c0102a00e2a00a0a0080a00007000060108c00001000060108c000a0000060148c0108c008300006c000740006c008350082c0174a014ca000060080c014aa0102a00e2a00a0a0080a,
  0x80a00007000060108c00001000060108c000a0000060148c0108c00a30001600108c00074010550082c008150172b0152a014ca000060104c0102a00e2a00a0a0080a00007000060108c0007401055,
  0x102a00e2a00a0a0080a00007000060104c0082c0080c00006000400002000074010550082c0080c000060102a00e2a00a0a0080a00007000060108c00074010550082c0080c000060102a00e2a00a0a,
  0x106c000010104c012ca0128a000060106c00001000060106c000a0000060146c0106c0083000006001310080c0000600131000060080c0000600131000060014000140001400000601524014ca0126a,
  0x128a000c00088c0008000c8c0088c0065000120000060106c0105500835012ca0128a0102a00e2a00a0a0080a0060a00007000060088c000400088c00001000060088c000800088c004500104c00006,
  0x1012ca0128a000060106c00001000060106c000a0000060146c0106c00a30001600106c0004001054008350080c012ca0128a0102a00e2a00a0a0080a0060a00007000060088c00120000060088c,
  0xc00088c0008000c8c0088c0065000120000060106c01055008350082c012ca0128a0102a00e2a00a0a0080a0060a00007000060088c000400088c00001000060088c000800088c00450000060106c,
  0x1200000100006008150172a0152a012ca0128a000060104c0082c0080c00006000200004001054008350080c012ca0128a0102a00e2a00a0a0080a0060a00007000060088c00120000060088c0128a,
  0xe2a00a0a0080a0060a00007000060008c00001000060008c00001000060048c0008c000800048c0008c000500082c000060086c001400086c00001000060086c000800086c00450000060013100006,
  0x1000060108c000a00148c0108c008300152a0128a0082c0080c000060080c000060086c00120000060086c0128a00001000060086c0008000c6c0086c006500004000094008350080c0128a0102a,
  0x128a0102a00e2a00a0a0060a000070000600001000060108c000a00148c0108c00a30000200108c015240128a0102a00e2a00a0a0060a0000700006015240128a0102a00e2a00a0a0060a0000700006,
  0x830000060013100006001310080c000060012000120001200000100006008150172a0152a0128a000060104c0082c0080c000060004000020015240128a0102a00e2a00a0a0060a000070000601524,
  0xa0a0080a0060a00007000060088c000400088c00001000060088c0008000c8c0088c004500104c000060106c00001000060104c012ca0128a000060106c00001000060106c000a0000060146c0106c,
  0x4001054008350080c012ca0128a0102a00e2a00a0a0080a0060a00007000060088c001200088c0128a000c00088c0008000c8c0088c0065000120000060106c0105500835012ca0128a0102a00e2a,
  0xa0a0080a0060a00007000060088c000400088c00001000060088c0008000c8c0088c00450000060106c00001012ca0128a000060106c00001000060106c000a0000060146c0106c00a30001600106c,
  0x1054008350080c012ca0128a0102a00e2a00a0a0080a0060a00007000060088c001200088c0128a000c00088c0008000c8c0088c0065000120000060106c01055008350082c012ca0128a0102a00e2a,
  0x131000060080c00006001200012000002000060172a0152a0128a000060104c0082c0080c0000600120001200012000001000060172a0152a012ca0128a000060104c0082c0080c000060002000040,
  0x60a00007000060108c00001000060108c00001000060108c000a0000060148c0108c008300082c000060086c001400086c00001000060086c000800086c00450000060013100006001310080c00006,
  0x12ca0102a00e2a00a0a0080a0060a00007000060108c00001000060108c00001000060108c000a0000060148c0108c00a30000200108c00120000060108c0105500835012ca0102a00e2a00a0a0080a,
  0x100006000010000600001000a0000060148c0108c008300152a0082c0080c000060080c000060086c00120000060086c000c00086c0008000c6c0086c006500002000120000060108c0105500835,
  0x60104c0082c0080c0000600120001200012000001000060172a0152a012ca000060104c0082c0080c0000600040000200000100006000010000600001000a0000060148c0108c00a30000200108c,
  0x104c0148b00e2a00a0a0060a0000700006000960082c000060124a000060012000120001200000600001000060172a0152a012ca000060104c0082c0080c00006001200012000002000060172a0152a,
  0x60104c00e2a0060a00007000060106c000a00146c0106c0083002834008350082c0174a014ca00caa0148a000060082c016ab012ab00e2a0060a0000700006000b6008340082c0174a014ca00006,
  0x106c008350082c0150a014ca0148a000060104c00e2a0060a00007000060106c000200146c0106c00020001600008c0014000006000950104c014cb000060008c000200008c000a00048c0008c00030,
  0x146c0106c00020001600008c0014000006000950104c014cb000060008c000200008c000a00048c0008c000300000600e2a0060a00007000060106c000a00146c0106c00a30001600106c000c000006,
  0x60a0000700006000960080c000060144a000060002000020001600008c000200008c000940104c00835014cb000060048c0008c000a00048c0008c000300000600e2a0060a00007000060106c00020,
  0x7000060106c000a00146c0106c0083002814008150080c0172a012ca00caa0128a000060080c016ab014ab00e2a0060a0000700006000b6008140080c0172a012ca000060104c0128b00e2a00a0a,
  0x8150080c0130a012ca0128a000060104c00e2a0060a00007000060106c00020001600008c000200008c0012000006000950104c012cb000060008c000a00048c0008c00030000060104c00e2a0060a,
  0x8c000200008c0012000006000950104c012cb000060008c000a00048c0008c000300000600e2a0060a00007000060106c000a00146c0106c00a30001600106c000200146c0106c000c0000060106c,
  0x131000060144c0164a00020000200146c0106c00020001600008c000200008c000940104c00815012cb000060048c0008c000a00048c0008c000300000600e2a0060a00007000060106c0002000160,
  0x10000600075010550082c0080c000060104c016cb0164a00e2a00c0a00a0a0080a00007000060108c000c00108c000a0000060148c0108c00830000060046c0006c000800046c0006c0005000006,
  0xa0a0080a00007000060108c000c00108c000a00148c0108c00a3000160000060148c0108c000010000600075010550082c0080c000060104c016cb0164a00e2a00c0a00a0a0080a00007000060108c,
  0x80a00007000060006c00020000010000600075010550082c0080c00006016cb0164a00e2a00c0a00a0a0080a00007000060108c000010000600075010550082c0080c00006016cb0164a00e2a00c0a,
  0xe2a00a0a0080a00007000060006c008340082c00815014ca000060082c000060082c0172b0164a00e2a00a0a0080a00007000060006c0000100006010550082c0080c00112000060164a00e2a00a0a,
  0x8000c8c0088c004500006c00001000060046c0006c000a00046c0006c00030000060080c0000600131000060004000100000060006c01055008350082c0080c014ca014aa000060080c0174b0164a,
  0x1000060088c0008000c8c0088c004500006c0004000120000060088c000010000600c8c0088c00001000060088c0008000c8c0088c00650001400088c000010000600c8c0088c00001000060088c,
  0x86c000060008000c6c0086c006500080c0000600020001600006c0004000120000060088c000010000600c8c0088c00001000060088c0008000c8c0088c00650001400088c000010000600c8c0088c,
  0x104c016cb0164a00e2a00a0a0080a0060a0000700006000200108c000a0000060148c0108c008300082c012ca000060086c0008000c6c0086c0045000120000060086c000010000600c6c0086c000c0,
  0x86c0002000001000060108c0000100006016cb0128a0164a00e2a00a0a0080a0060a0000700006000200108c000a00148c0108c00a3000160000060148c0108c00001000060108c00001000060108c,
  0x800046c0006c000500080c0000600131000060080c0000600120001200012000006015240128a00e2a00a0a0080a0060a00007000060104c0082c0080c0000600040001400086c000010000600c6c,
  0x82c0080c000060004000001000060104c0080c000060080c000060006c00160000060006c0080c0172a000060082c012ca012aa000060006c00001000060006c000010082c012ca000060046c0006c,
  0x124a00120001200012000006001200000601524012ca00e2a00c0a00a0a0080a0060a00007000060104c0082c0080c00006001200012000120000060152400e2a00a0a0080a0060a00007000060104c,
  0x14ca0148a0164a000060104c0144b00a0a0080a0060a00007000060106c000200146c0106c000400304c0104c0144b00a0a0080a0060a00007000060106c000a0000060146c0106c008300082c00006,
  0x14ea014ca000060082c000060144c0172b0164a000060144b00a0a0080a0060a00007000060106c000a0000060146c0106c00a30001600106c000c0000060106c01055008350082c0172b0150a014ea,
  0x60144c0164a0144a000060002000001000060106c0082c014ca0148a000060082c000060144c0172b0164a000060144b00a0a0080a0060a00007000060106c000200146c0106c008340082c0150a,
  0x60146c0106c000200146c0106c000c0000060106c01055008150080c0130a012ea000060104c0174b0164a00a0a0080a0060a00007000060106c000c00106c000a0000060146c0106c008300080c,
  0x60080c000060174b0164a00a0a0080a0060a00007000060106c008140080c0130a012ea012ca000060080c000060174b0164a00a0a0080a0060a00007000060106c000a00146c0106c00a3000160,
  0x12ab0102a00e2a0080a0060a00007000060086c000800086c004500082c000060124a00006000510104a000060005100e4a000060004000020000200146c0106c00001000060106c0080c012ca0128a,
  0x60086c0002000c6c0486c0086c0065000834016ca014ca016aa014aa0148a000060082c0172b0102a00e2a0080a0060a00007000060086c001400086c008340082c0174a014ca0148a000060082c,
  0x102a00e2a0080a0060a00007000060086c00020001600008c0000100006000950104c000060008c000200008c00001000060048c0008c000200048c0008c00030000060102a00e2a0080a0060a00007,
  0x6500080c000060144a000060004000020000200008c008340082c016ca014ca016aa014aa0148a000060104c000060008c000200008c0000100006000950104c014ab000060048c0008c0003000006,
  0x16aa012aa0128a000060080c0174b0102a00e2a0080a0060a00007000060086c001200086c008140080c0172a012ca0128a000060080c014ab0102a00e2a0080a0060a00007000060086c000800086c,
  0x200008c0000100006000950104c000060008c00001000060048c0008c000200048c0008c00030000060102a00e2a0080a0060a00007000060086c0002000c6c0506c0086c0045000814016ca012ca,
  0x8c008140080c016ca012ca016aa012aa0128a000060104c000060008c0000100006000950104c012ab000060048c0008c00030000060102a00e2a0080a0060a00007000060086c00020001600008c,
  0x82c000060104c016ab0164a0102a00e2a0080a0060a00007000060108c000c00108c000200108c008300082c000060086c0008000c6c0086c00450000060144c0164a0004000020000200008c00020,
  0x1000060108c000200108c00a3000160000060148c0108c000c0000060108c010550082c008150172b0152a000060104c016ab0164a0102a00e2a0080a0060a00007000060108c000010000601055,
  0x86c000200000100006010550082c0080c00006016ab0164a0102a00e2a0080a0060a00007000060108c0000100006010550082c0080c00006016ab0164a0102a00e2a0080a0060a00007000060108c,
  0x60108c0105500835008150080c0174b0152a000060104c016ab0164a0102a00e2a0080a0060a00007000060108c000c00108c000200108c008300080c000060086c0008000c6c0086c0065000140,
  0xe2a0080a0060a00007000060108c00001000060108c000200108c00a3000160000060148c0108c0000100006010550080c000060104c016ab0164a0102a00e2a0080a0060a00007000060108c000c0,
  0x8300082c000060124a00040001200086c000200000100006010550082c0080c00006016ab0164a0102a00e2a0080a0060a00007000060108c0000100006010550082c0080c00006016ab0164a0102a,
  0x1000060106c0082c0172b0150a014ca014aa0148a0164a000060104c0144b00e2a0080a0060a00007000060106c000200146c0106c000400284c0104c0144b00e2a0080a0060a00007000060106c,
  0x144b00e2a0080a0060a00007000060106c000200146c0106c008340082c0150a014ca014aa000060082c000060144c0172b0164a000060144b00e2a0080a0060a00007000060106c00a30001600106c,
  0xe2a0080a0060a00007000060106c000a00106c008300080c000060144c0164a0144a000060002000100000060106c01055008350082c014ca014aa0148a000060082c000060144c0172b0164a00006,
  0x80c0130a012ca012aa000060080c000060174b0164a00e2a0080a0060a00007000060106c00a3000160000060146c0106c000200146c0106c00001000060106c0080c0130a000060104c0174b0164a,
  0x144c0164a0144a0124a000060004000020000200146c0106c00100000060106c0105500835008150080c012ca012aa0128a000060080c000060174b0164a00e2a0080a0060a00007000060106c00814,
  0x400004000020000200006c000200006c000200006c000a00046c0006c00030000060080c0174b0172b0164a0080a0060a0000700006
]
private def s7 : State := State.mk 3 38690349747917413994319998 11157179742340254441588666359832848231706497 2595357034614156492028 197379 48991872950 58902407606 2370478671065715310636 4573968371548179 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 2), (0, 10, 3), (0, 11, 5)]
private def w7 : List Nat := [
  0x7000060106c00830008140174a0108a00e8a00c8a00a8a000060204c0104c0152b0148b0128b0144b0084b0122a000070000600096000060013100c0c0124b0122a00006000180102a0000600031,
  0x150a014ea014ca014aa0148a000060104c0152b0144b0122a00007000060106c017440170a016ca0168a000060104c0082c0174a016ca000060104c000060284c0104c0152b012ab0144b00a4b0122a,
  0x6000950304c0104c00815014cb012cb00cab00c4b000060048c0008c000300104c000060152b012ab0144b00a4b0122a00007000060106c00a30001600106c00001000060106c0104c008350082c,
  0x320000600001004ac000ac0003200006002300144b0008c0004500a4b0048c0008c000300106c00020001600008c001400104c014ab000060008c001000106c0104c0130b0104b000060008c000c0,
  0x106c00020001000008c0486c0106c000060172b0152b0164b0144b0122a00007000060008c0002000814014ea014ca014aa0148a000060174b0172b0152b0164b0122a00c0a00a0a0000700006000ac,
  0x106c0104c0130b0104b000060008c000800008c0082c008150174a010aa00eaa00caa00a8a000060284c0104c014ab012ab00a4b000060048c0008c000300104c000060152b0144b0122a0000700006,
  0x152b012ca012aa0128a0122a0000700006001510104c0144b000060106c012a40128a0144b00a4b0060a00007000060106c00830000060013100006001310128a000060002000020001600008c00100,
  0x600100000060104c008350082c0150a014ea012ca012aa000060152b012ca012aa0122a0060a00007000060106c0148a0000600100000060104c008350082c0150a014ea012ca012aa0128a00006,
  0x12ca012aa0128a000060146c001110106c012a40128a0144b00a4b0060a00007000060106c00a30001600106c001400014000006001400000600120000060106c0082c0152a0150a014ea014ca014aa,
  0x6000450106c0000600020001400000601075008150172b0152b012ca012aa0128a0106a0164b0144b0122a00007000060008c000450144b0008c00025012aa00a4b0048c0008c000300000600025,
  0x128a0122a0060a00007000060008c00140000060082c0152b012ca0128a0122a0060a00007000060008c000800008c000500144b000060106c00100001000010000814012ca012aa0128a000060106c,
  0x400002000045000ac00065012aa00a4b004ac000ac000300008c000400008c001200008c000650008c000e0000060106c010550104c0082c008150174a012ca012aa0128a000060152b012ca012aa,
  0x12ea012aa0128a00c4b0060a00007000060106c00002000060106c00830000060144a0015100006001400080c0152a000060104c0130a012ea012aa0128a00006001360080c00006001310000600020,
  0x130a012aa0128a0060a00007000060106c000010000600815012ea012aa0128a00c4b0060a00007000060106c00002000060106c00a30001600106c000200146c0106c00160000060304c0104c00815,
  0x104c00815012ea012aa0128a00007000060106c00160000060304c0104c00815012ea012aa0128a00c4b00007000060106c00002000060106c008300000600020000200146c0106c000010000600815,
  0x82c0170a012ea012aa0128a0104a0000600815012ea012aa0128a00c4b00007000060106c00002000060106c00a30001600106c01704012ea016ca014ca010ca016aa012aa0128a0164a0104a00006,
  0x106c008300000600020010540082c0170a012ea010ca012aa0128a0104a0000600815012ea012aa0128a00007000060106c0000100006008150130a012aa0128a00007000060106c001000000601055,
  0x100000060106c0082c008150150a014ea012ea014ca014aa012aa0060a00007000060104c0148a000060106c000450304c0104c00c4b000060106c012a40148a0128a00a4b0084b0060a0000700006,
  0x12840164b0084b0060a00007000060008c000450008c000010008c00025012aa00a4b0048c0008c0003000c4b000060106c012a40148a0128a00a4b0084b0060a00007000060106c00a30001600106c,
  0x6000450174a012aa000060104c0082c0000600020010540082c0170a012ea010ca012aa0104a0000600815012ea012aa0060a00007000060148a000060106c00045012aa0128a000060106c00020,
  0x106c01524012ea012aa0128a000070000601524012ea014cb012aa0128a00c4b00007000060106c00002000060106c008300000600151000060152a0144b0080c001400014000006001400000600140,
  0x12aa0128a00112000070000600001000060008c00001000060008c00001000060008c000800008c000500106c01524012ea014cb012aa0128a00c4b00007000060106c00002000060106c00a3000160,
  0x84b0060a00007000060106c00830014ca0082c000060081400815012aa0082c0000600151000060002001524012ea012aa0128a000070000600040000450008c001400008c001200008c01524012ea,
  0x7000060106c014840128a00a4b0084b0060a00007000060106c00a30001600106c00120000060106c0104c0152a014ca0148a000060128400c4b0084b0060a00007000060106c014840128a00a4b,
  0x60081400815012aa0082c0000600140001400000600002000060174a0152a0148a000060104c0082c000060002000120000060106c0152a014ca0148a00006000450106c0128400c4b0084b0060a,
  0x14ea014ca00e4b000060082c008150144b00a0a0080a0060a00007000060172a012aa0128a000060104c0080c00006001400014000006001400000600002000060174a0152a014ca000060104c0082c,
  0x60106c00a30001600106c001200106c0104c0152a00006000650304c0104c00c4b000060106c012a40128a00a4b0060a00007000060106c00830000060152a0144b0080c001310080c0000600814,
  0x1200008c000250008c01524014cb012aa0128a0060a00007000060008c000400008c01524014cb0128a0060a00007000060008c000800008c0005000c4b000060106c012a40128a00a4b0060a00007,
  0x60a00007000060172a012aa0128a000060104c0080c0000600020001200106c0152a00006008140130a00a0a0080a0060a00007000060152a012aa0128a000060106c00040000450008c001400008c,
  0x60152a0144b0080c001310080c000060013100006001200000200006008150172a0152a012aa0128a0144b000060104c0080c0000600001000060082c014ca000060082c008150144b00a0a0080a,
  0x8c01524012ea014ab0128a0060a00007000060008c000400008c000800008c0005000a4b000060106c00a30001600106c001200106c0104c0152a00006000650284c0104c00a4b000060106c00830,
  0x106c0152a0000600001000060106c0104c008150130a0080a0060a00007000060152a0128a000060106c00040000450008c001400008c001200008c000250008c01524014ab0128a0060a0000700006,
  0x104c0080c0000600001000060104c014ca014aa000060204c014ca014aa0148a000060082c014ca014aa000060082c0144b0080a0060a00007000060172a0128a000060104c0080c000060002000120,
  0x6001360080c0000600131000060013100006001310000600120001200000200006008150172a0152a0128a0144b000060104c0080c00006001200000200006008150172a0152a0128a0144b00006,
  0x83500815012ea012ca012aa0080a0000700006001510104c0144b000060106c012a40144b00a4b0080a0060a00007000060106c0083000006001400080c0152a000060104c0130a012ea012ca012aa,
  0xa4b0080a0060a00007000060106c00a30001600106c00140000060014000006001400000600001000060106c0082c0150a014ea014ca014aa0148a00006001000082c0130a012ea012ca012aa00006,
  0x144b000060106c00020000010000601075008150130a0164b0144b00c0a00a0a0080a0060a00007000060008c000450144b0008c00001000060048c0008c00030012ca012aa000060106c012a40144b,
  0x815012ca012aa0080a0060a00007000060008c0010000006000950106c010550082c0174a0130a012ea012ca0148a000060082c00815012ea012ca0080a0060a00007000060008c000800008c00050,
  0x7000060106c00830000060152a0144b0080c00020000400002000045000ac00045012aa00a4b004ac000ac000300008c000400008c001200008c000450008c00001000060130a012ca012aa00006,
  0x1120000600025000060008c000250082c000060008c000800008c000500106c012a400a4b0080a0060a00007000060106c00a30001600106c001200106c0104c0152a00006012a400a4b0080a0060a,
  0x148a00e4b000060082c008150144b00c0a00a0a0080a0060a00007000060172a012ca012aa000060104c0080c0000600020001200106c0152a0000600040000650008c001400008c001200008c00045,
  0x12a400a4b0080a0060a00007000060106c00a30001600106c001200106c0104c0152a00006012a400a4b0080a0060a00007000060106c00830000060152a0144b0080c001310080c0000600814014ea,
  0x144b00c0a00a0a0080a0060a00007000060172a012ca012aa000060104c0080c0000600020001200106c0152a00006008140130a00c0a00a0a0080a0060a00007000060152a012ca012aa000060106c,
  0x7000060106c00830000060152a0144b0080c001310080c0000600131000060012000002000060172a0152a012ca012aa0144b000060104c0080c0000600001000060082c0148a000060082c00815,
  0x8c000800008c0005000c4b000060106c012a400a4b0080a0060a00007000060106c00a30001600106c001200106c0104c0152a00006000650304c0104c00c4b000060106c012a400a4b0080a0060a,
  0x7000060152a012aa000060106c00040000450008c001400008c001200008c000250008c01524014cb012aa0080a0060a00007000060008c000400008c01524012ea014cb0080a0060a0000700006,
  0x60082c014ca0148a000060082c0144b00a0a0080a0060a00007000060172a012aa000060104c0080c0000600020001200106c0152a0000600001000060106c0104c008150130a00a0a0080a0060a,
  0x172a0152a0144b000060104c0080c00006001200012000002000060172a0152a012aa0144b000060104c0080c000060012000002000060172a0152a012aa0144b000060104c0080c0000600025014ca,
  0x830008140080c0172a0108a00e8a00c8a00a8a000060204c0104c0152b0148b0128b0124b0084b0142a000070000600096000060015100c2c0144b0142a00006001200012000120000060000200006,
  0x12aa0128a000060104c0152b0124b0142a00007000060106c017240170a016ca0168a000060104c0080c0172a016ca000060104c000060284c0104c0152b014ab0124b00a4b0142a00007000060106c,
  0x104c00835014cb012cb00cab00c4b000060048c0008c000300104c000060152b014ab0124b00a4b0142a00007000060106c00a30001600106c00001000060106c0104c008150080c0130a012ea012ca,
  0x4ac000ac0003200006002300124b0008c0004500a4b0048c0008c000300106c00020001600008c001200104c012ab000060008c001000106c0104c0150b0104b000060008c000c000006000950304c,
  0x506c0106c000060174b0152b0164b0124b0142a00007000060008c00020008140080c012ea012ca012aa0128a000060174b0172b0152b0164b0142a00c0a00a0a0000700006000ac000320000600001,
  0x8c000800008c00835008150080c0172a010aa00eaa00caa00a8a000060284c0104c014ab012ab00a4b000060048c0008c000300104c000060152b0124b0142a00007000060106c00020001000008c,
  0x700006001310104c0124b000060106c014a40148a0124b00a4b0060a00007000060106c00830000060015100006001510148a000060002000020001600008c001000106c0104c0150b0104b00006,
  0x12ca014aa012aa000060152b014ca014aa0142a0060a00007000060106c0128a0000600100000060104c008150080c0130a012ea014ca012ca014aa012aa0148a000060152b014ca014aa0148a0142a,
  0x124b00a4b0060a00007000060106c00a30001600106c001200012000006001200000600140000060106c0080c0152a0130a012ea012ca012aa0000600100000060104c008150080c0130a012ea014ca,
  0x174b0152b014ca014aa0148a0106a0164b0124b0142a00007000060008c000450124b0008c00025014aa00a4b0048c0008c000300000600025014ca014aa0148a000060146c001110106c014a40148a,
  0x152b014ca0148a0142a0060a00007000060008c000800008c000500124b000060106c00100001000010000834014ca014aa0148a000060106c00006000450106c000060002000120000060107500835,
  0x8c000400008c000650008c000e0000060106c010550104c00835008150080c0172a014ca012ca014aa012aa0148a000060152b014ca014aa0148a0142a0060a00007000060008c00120000060080c,
  0x60124a0013100006001200082c0152a000060104c0150a014ea014aa0148a00006001560082c00006001510000600020000400002000045000ac00065014aa00a4b004ac000ac000300008c00140,
  0x148a00c4b0060a00007000060106c00002000060106c00a30001600106c000200146c0106c00160000060304c0104c00835014ea014aa0148a00c4b0060a00007000060106c00002000060106c00830,
  0x835014ea014aa0148a00c4b00007000060106c00002000060106c008300000600020000200146c0106c0000100006008350150a014aa0148a0060a00007000060106c000010000600835014ea014aa,
  0x60106c00002000060106c00a30001600106c01704012ea016ca012ca010ca016aa014aa012aa0148a0164a0104a000060104c00835014ea014aa0148a00007000060106c00160000060304c0104c,
  0x835014ea014aa0148a00007000060106c0000100006008350150a014aa0148a00007000060106c0010000006010550080c0170a014ea014aa0148a0104a0000600835014ea014aa0148a00c4b00007,
  0x60104c0128a000060106c000450304c0104c00c4b000060106c014a40148a0128a00a4b0084b0060a00007000060106c008300000600020010540080c0170a014ea010ca014aa0148a0104a00006,
  0x14aa00a4b0048c0008c0003000c4b000060106c014a40148a0128a00a4b0084b0060a00007000060106c00a30001600106c00100000060106c008150080c0130a012ea012ca014aa012aa0060a00007,
  0x10ca014aa0104a0000600835014ea014aa0060a00007000060128a000060106c00045014aa0148a000060106c00020014840128a0164b0084b0060a00007000060008c000450008c000010008c00025,
  0x7000060106c00002000060106c008300000600131000060152a0124b0082c00120001200000600120000060012000006000450172a014aa000060104c0080c0000600020010540080c0170a014ea,
  0x8c000800008c000500106c01524014ea012cb014aa0148a00c4b00007000060106c00002000060106c00a30001600106c01524014ea014aa0148a000070000601524014ea012cb014aa0148a00c4b,
  0x600131000060002001524014ea014aa0148a000070000600040000450008c001400008c001200008c01524014ea014aa0148a00112000070000600001000060008c00001000060008c0000100006,
  0x106c00140000060106c0104c0152a012ca0128a00006014840128a00c4b0084b0060a00007000060106c0128400a4b0084b0060a00007000060106c00830012ca0080c000060083400835012aa0080c,
  0x128a000060104c0080c000060002000140000060106c0152a012ca0128a00006000450106c014840128a00c4b0084b0060a00007000060106c0128400a4b0084b0060a00007000060106c00a3000160,
  0x14aa0148a000060104c0082c00006001200012000006001200000600002000060172a0152a012ca000060104c0080c000060083400835012aa0080c0000600120001200000600002000060172a0152a,
  0x14a4012ab0148a00a4b0060a00007000060106c00830000060152a0124b0082c001510082c0000600834008150080c012ea012ca00e4b00006008350080c0124b00a0a0080a0060a00007000060174a,
  0x60a00007000060008c000800008c0005000c4b000060106c014a4012ab0148a00a4b0060a00007000060106c00a30001600106c001400106c0104c0152a00006000650304c0104c00c4b000060106c,
  0xa0a0080a0060a00007000060152a014aa0148a000060106c00040000450008c001400008c001200008c000250008c01524012cb014aa0148a0060a00007000060008c000400008c01524012cb0148a,
  0x124b000060104c0082c0000600001000060080c012ca00006008350080c0124b00a0a0080a0060a00007000060174a014aa0148a000060104c0082c0000600020001400106c0152a00006008340150a,
  0xa30001600106c001400106c0104c0152a00006000650284c0104c00a4b000060106c00830000060152a0124b0082c001510082c000060015100006001400000200006008350174a0152a014aa0148a,
  0x40000450008c001400008c001200008c000250008c01524012ab0148a0060a00007000060008c01524014ea012ab0148a0060a00007000060008c000400008c000800008c0005000a4b000060106c,
  0x60080c0124b0080a0060a00007000060174a0148a000060104c0082c0000600020001400106c0152a0000600001000060106c0104c008350150a0080a0060a00007000060152a0148a000060106c,
  0x148a0124b000060104c0082c00006001400000200006008350174a0152a0148a0124b000060104c0082c0000600001000060104c012ca012aa000060204c012ca012aa0128a000060080c012ca012aa,
  0x60a00007000060106c0083000006001200082c0152a000060104c0150a014ea014ca014aa00006001560082c0000600151000060015100006001510000600140001400000200006008350174a0152a,
  0x60106c0080c0130a012ea012ca012aa0128a00006001000080c0130a014ea014ca014aa0000600815014ea014ca014aa0080a0000700006001310104c0124b000060106c014a40124b00a4b0080a,
  0x60008c000450124b0008c00001000060048c0008c00030014ca014aa000060106c014a40124b00a4b0080a0060a00007000060106c00a30001600106c00120000060012000006001200000600001,
  0x14ca012ca0128a00006008350080c014ea014ca0080a0060a00007000060008c000800008c000500124b000060106c00020000010000601075008350150a0164b0124b00c0a00a0a0080a0060a00007,
  0xac000300008c001400008c000400008c000450008c00001000060150a014ca014aa0000600835014ca014aa0080a0060a00007000060008c0010000006000950106c010550080c0172a0150a014ea,
  0x60106c00a30001600106c001400106c0104c0152a00006014a4012ab00a4b0080a0060a00007000060106c00830000060152a0124b0082c00020000400002000045000ac00045014aa00a4b004ac,
  0x20001400106c0152a0000600040000650008c001400008c001200008c00045001120000600025000060008c000250080c000060008c000800008c000500106c014a4012ab00a4b0080a0060a00007,
  0x106c00830000060152a0124b0082c001510082c0000600834008150080c012ea0128a00e4b00006008350080c0124b00c0a00a0a0080a0060a00007000060174a014ca014aa000060104c0082c00006,
  0x80a0060a00007000060152a014ca014aa000060106c014a4012ab00a4b0080a0060a00007000060106c00a30001600106c001400106c0104c0152a00006014a4012ab00a4b0080a0060a0000700006,
  0x82c0000600001000060080c0128a00006008350080c0124b00c0a00a0a0080a0060a00007000060174a014ca014aa000060104c0082c0000600020001400106c0152a00006008340150a00c0a00a0a,
  0x104c00c4b000060106c014a4012ab00a4b0080a0060a00007000060106c00830000060152a0124b0082c001510082c0000600151000060014000002000060174a0152a014ca014aa0124b000060104c,
  0x1524014ea012cb0080a0060a00007000060008c000800008c0005000c4b000060106c014a4012ab00a4b0080a0060a00007000060106c00a30001600106c001400106c0104c0152a00006000650304c,
  0x106c0104c008350150a00a0a0080a0060a00007000060152a014aa000060106c00040000450008c001400008c001200008c000250008c01524012cb014aa0080a0060a00007000060008c000400008c,
  0x124b000060104c0082c0000600025012ca000060080c012ca0128a000060080c0124b00a0a0080a0060a00007000060174a014aa000060104c0082c0000600020001400106c0152a000060000100006,
  0x162a0014000140001400000600002000060174a0152a0124b000060104c0082c00006001400014000002000060174a0152a014aa0124b000060104c0082c000060014000002000060174a0152a014aa,
  0x12ab00a4b000060046c0006c00030000060144b0080a000070000600140000060104c0082c0174a014ca014aa000060082c0144b0080a0060a00007000060124a001310084a0000600051000060164b,
  0x600020001400174b0152b000060006c00100000060006c0104c0082c008150080c0174a0130a012ea012ca012aa000060172b0152b000060006c001000104c0104b000060006c000a0016ab014ab,
  0x60106c00835008150080c0174b0152a0130a012ea012ca012aa0144b00c0a00a0a0080a0060a00007000060106c012a40144b0080a0060a00007000060586c0106c008300080c00006001310080c,
  0x500106c012a40144b00a4b0080a0060a00007000060106c00a3000100000060106c0082c008150172b0152a0150a014ea014ca014aa00006012ca012aa0080a0060a00007000060586c0106c00140,
  0x60a00007000060008c00001000060082c012ca012aa0144b0080a0060a00007000060008c00001000060106c00006012ca012aa0144b0080a0060a000070000600001000060008c00001000060008c,
  0x7000060106c00140000060106c0080c0152a000060172b012ca012aa0144b00c0a00a0a0080a0060a00007000060106c00040000400008c008340082c008150172a000060080c012ca012aa0080a,
  0x12000120001200000600120000060012000120001200000600120000060104c0082c0080c0172a000060002000120000060106c0082c0152a014ca014aa000060174b012ca012aa0144b0080a0060a,
  0x60006c008140174b0172b0152b0150a0130a0108a00e4a000060104c0104b000060006c000a00046c0006c000300144b0124b00c0a00a0a0080a00007000060017100c4a000060005100a4a00006,
  0x586c0106c00830000060104c0168a000060002000100000060006c008350082c0150a014ea0148a000060174b0152b000060006c00100000060006c008150080c0130a012ea0128a000060172b0152b,
  0x60124b00c0a00a0a0080a0060a00007000060586c0106c00140000060106c00835008150080c0174b0152a0130a012ea000060144b00c0a00a0a0080a0060a00007000060586c0106c000200146c,
  0x60008c00001000060144b0124b00c0a00a0a0080a0060a000070000600001000060008c000800008c000500106c000a00146c0106c00a3000120000060106c0082c008150172b0152a0150a014ea,
  0x144b0124b00c0a00a0a0080a0060a00007000060106c00140000060106c0080c0152a000060172b0144b0124b00c0a00a0a0080a0060a00007000060106c00040000400008c00001000060008c00001,
  0x2005c8c0148c0588c0108c008300124b0006c00001000060006c000a00046c0006c000300104c00006001710104c00006001710000600171000060002000120000060106c0082c0152a000060174b,
  0x6008350152b0144b00e2a00c0a00a0a0080a0060a00007000060108c000010108c000a0000060148c0108c00a300000100006008350152b00e2a00c0a00a0a0080a0060a00007000060588c0108c,
  0x60108c000010108c000a0000060148c0108c00a300000100006008150152b00e2a00c0a00a0a0080a0060a00007000060588c0108c0002005c8c0148c0588c0108c008300144b0006c0002000001,
  0x174a0010000006008350082c0148a000060082c0144b00e2a00c0a00a0a0080a0060a00007000060104c0172a0000600020000200000100006008150152b0124b00e2a00c0a00a0a0080a0060a00007,
  0x148a000060082c0144b00c0a00a0a0080a0060a00007000060104c0172a00006001710104c000060010000006008150080c0128a000060080c0124b00e2a00c0a00a0a0080a0060a00007000060104c,
  0x5c6c0146c0586c0106c008300104c000060016000002000060104c0174a0172a0000600001000060080c0128a000060080c0124b00c0a00a0a0080a0060a00007000060104c0174a00001000060082c,
  0x172a0124b00e2a00c0a00a0a0080a0060a00007000060586c0106c00140000060104c00835008150174a0144b00e2a00c0a00a0a0080a0060a00007000060586c0106c000200146c0586c0106c00020,
  0x60144b0124b00e2a00c0a00a0a0080a0060a000070000600001000060008c00006000800008c000500106c000c0000060146c0106c000a0000060146c0106c00a3000120000060104c0083500815,
  0x80a0060a00007000060106c001400104c00835008150174a000060172b0144b0124b00e2a00c0a00a0a0080a0060a00007000060106c00040000400008c00001000060008c00001000060008c00001,
  0x60016000160001600000600002000060104c0174a0172a00006001600016000002000060104c0174a0172a0000600020001200104c00835008150172a000060174b0144b0124b00e2a00c0a00a0a,
  0x8c008150172b0152b000060008c001000008c000200048c0008c000a00048c0008c00030000060082c00e2a00a0a0080a0060a00007000060086c0008000c6c0086c004500104a000060005100e4a,
  0x48c0008c00030000060080c00e2a00a0a0080a0060a00007000060086c0008000c6c0086c006500004000c6c0086c001400086c00020001000008c0302c008350174b0152b000060008c0000100006,
  0x60124a00006000400004000c6c0086c001200086c0002000001000060008c008350174b0152b000060008c001000008c0300c008150172b0152b000060008c001000008c000200048c0008c000a0,
  0x6c000200006c00074008350174b0150a010ca0108a000060104c000060006c000010000600075016cb014cb000060046c0006c000a00046c0006c00030000060082c00e2a00a0a0080a0060a00007,
  0x600075016cb012cb000060046c0006c000a00046c0006c00030000060080c00e2a00a0a0080a0060a00007000060144a0002000100000060006c008350082c0150a014ca0148a000060174b00006,
  0x146c0586c0106c008300104a0000600020000200006c00100000060006c008150080c0130a012ca0128a000060172b000060006c00074008150172b0130a010ca0108a000060104c000060006c00001,
  0x46c0006c000a00046c0006c000300124400a0a0080a0060a00007000060586c0106c0144400a0a0080a0060a00007000060586c0106c000400144b0124b00a0a0080a0060a00007000060106c00020,
  0x60a00007000060124a000060144b0008c0012000006000750080c0172b016cb012cb00e2a00c0a00a0a0080a0060a00007000060144a000060124b0008c00001000060008c000a00048c0008c00230,
  0x80c0172b00a0a0080a0060a00007000060144a000060124b0006c000400144b0124b00a0a0080a0060a00007000060006c000200014000006000750082c0174b016cb014cb00e2a00c0a00a0a0080a,
  0x2000100000060006c01055008350082c014ea014ca0148a000060082c0174b00a0a0080a0060a00007000060124a000060144b0006c00100000060006c01055008150080c012ea012ca0128a00006,
  0x60086c0124a0104a0000600002000060086c0144a0124a00006000400082c0144b0124b00e2a0080a0060a00007000060086c000800086c0045000e4a000060004000002000060144a0124a00006,
  0x104a0000600040000400086c001200086c0144a0104a0000600002000060086c0144a0124a00006000400080c0144b0124b00e2a0080a0060a00007000060086c000800086c00650000400086c00140,
  0x400004000002000060144a0124a
]
private def s8 : State := State.mk 3 4728131935024355332222 11157179742340254441579219322150274914594689 2595356981889125383420 197379 48989808054 58902408630 2370478671065715310636 4573968371548179 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 2), (0, 10, 3), (0, 11, 5)]
private def w8 : List Nat := [
  0x200108c000a0000060148c0108c008300000600c6c0102a00111000060013100006001310082c0122b000060124a00006000510086c0006000c6c0086c0045000e4a000060005100c4a0000600051,
  0x80a0060a00007000060108c000200108c00001000060148c0108c000a0000060148c0108c00a30001600108c000010000601095008750104c0162b0102a00c0a00a0a0080a0060a00007000060108c,
  0x1600108c000650104c0162b00c0a00a0a0080a0060a00007000060108c000200108c000a0000060148c0108c008300000600020008740086c008350174b0172b00006008750162b0102a00c0a00a0a,
  0x108c008750166b0106a00c0a00a0a0080a0060a0000700006000ac00045000ac00020000ac0000100006000ac000a0000ac00030000060108c00001000060148c0108c000a0000060148c0108c00a30,
  0xa0000060148c0108c00830000060080c012aa0000600100001000010000025000060086c0130a0000600020000650162b00c0a00a0a0080a0060a00007000060108c000200108c000200014000006,
  0x60148c0108c000a0000060148c0108c00a30001600108c000600108c0082c0148a0146a000060104c0162b00c0a00a0a0080a0060a00007000060108c000200148c0108c000c0000060148c0108c,
  0x200014000006000ac0108c008750000600c0a00a0a0080a0060a0000700006000ac00165000ac00020000ac0000100006000ac000c0000ac000a0000ac000300108c00001000060148c0108c000c0,
  0x10550174b0142b00006008750130a00e4a00c0a00a0a0080a0060a00007000060080c0172a0130a012ea000060002000065000060162b00c0a00a0a0080a0060a00007000060108c000200148c0108c,
  0x48c0008c000500016000006008750086c0080c0130a012ea012ca00c0a00a0a0080a0060a00007000060488c0088c0002000c8c0488c0088c00650000060080c012aa000060012000120008740086c,
  0x60a0000700006000ac00052000060005300006002500162b0008c000e0000060008c01055008350082c0174a014ea014ca000060086c0162b0142b00c0a00a0a0080a0060a00007000060008c00060,
  0x8000c8c0088c0006000c8c0088c0065000006001110506c0086c0080c0142b000060144a000060012000120001200000600040000400014000006000b50086c0174b0172b0142b00c0a00a0a0080a,
  0x60a00007000060008c000800048c0008c000600048c0008c00050010540104c016ea016ca016aa00e2b00006008950086c0080c0174b0162b00c0a00a0a0080a0060a00007000060088c001200088c,
  0xe2a00c2a000060023000160000ac00020000ac00020000ac0506c008750130b00006000e000006000ac00c2a00a2a00006000a0004ac000ac00e2a00c2a00006000300162b0122b00c0a00a0a0080a,
  0x520000600060004ac000ac0005200006002500162b0008c0002000160000ac00020000ac00020000ac00020000ac0506c008750130b00006000e000006000ac00c2a00a2a00006000a0004ac000ac,
  0x60144c0164a001000010000100000060004000040016e4016ca016aa00e2b00006000950086c000060174b0172b0122b00c0a00a0a0080a0060a0000700006000ac000520000600080004ac000ac,
  0x86c0174b0172b0164a0142b00c0a00a0a0080a0060a0000700006000ac00052000060005300006002500082c0122b000060008c000600048c0008c00050001200088c0006000c8c0088c006500162b,
  0x8c0086c01055008350174b0172b0164a0122b00c0a00a0a0080a0060a0000700006000ac000520000600060004ac000ac0005200006002500086c0080c0142b000060008c000400000100006000b5,
  0x7000060008c000250008c000600048c0008c00050000060086c016aa0000600171000060104c0000600171000060104c00006001710082c0162b000060086c001400086c00040000400016000006,
  0x150a014ea014ca0104a000060080c0124b0142b00c0a00a0a0080a0060a00007000060008c00140000060008c0080c0130a012ea012ca0104a000060082c0172b0144b0122b00c0a00a0a0080a0060a,
  0x88c00650000060086c016aa0000600160001600000601054008150170a0144b0124b00e4a00c0a00a0a0080a0060a00007000060086c0104c0172a0170a016ea000060004000120000060008c0082c,
  0x6000ac000c0000ac000a0000ac000300008c000800048c0008c000600048c0008c00050001200088c00001000060086c0104c0172a016ea016ca000060088c0008000c8c0088c0002005c8c00c8c,
  0x16ca0122b0102b00c0a00a0a0080a0060a00007000060172b0124a000060144b000ac00001000060104c000060080c0142b0102b00c0a00a0a0080a0060a00007000060144a000060124b000ac00001,
  0x142b0102b00c0a00a0a0080a0060a00007000060144a000060124b000ac00100000ac0000100006000ac000c0000ac000a0000ac0023000020000ac000e000006000950086c010550082c0170a016ea,
  0x8c0002000020000ac000e000006000ac000950086c010550082c0170a016ea016ca0122b0102b00c0a00a0a0080a0060a00007000060172b0124a000060144b000ac00001000060104c000060080c,
  0x14ca0104a000060080c0124b0142b00c0a00a0a0080a0060a00007000060008c000c0000060008c0080c0130a012ea012ca0104a000060082c0172b0144b0122b00c0a00a0a0080a0060a0000700006,
  0x1054008150170a0144b0124b00e4a00c0a00a0a0080a0060a00007000060086c0104c0172a0170a016ea016ca016aa0000600160001600000600160000060004000001000060008c0082c0150a014ea,
  0x60a0000700006000ac0144c0164a000520000600060004ac000ac00006002500086c0082c0122b000060008c000600048c0008c000500086c0006000c6c0086c006500016000160000060016000006,
  0xe2b000060008c008150174b0172b0162b0142b00c0a00a0a0080a0060a0000700006000ac0144a000520000600160000060008c0086c01055008150174b0172b0164a0162b0142b00c0a00a0a0080a,
  0x6000b50086c0174b0172b0164a0162b0122b00c0a00a0a0080a0060a0000700006000ac0144c0164a000520000600060004ac000ac00006002500080c0142b000060008c00040012e4012ca012aa,
  0x4ac000ac00006002500162b0008c00040016e4016ca016aa00e2b00006000b50086c000060486c0086c0174b0172b0162b0122b00c0a00a0a0080a0060a0000700006000ac0124a000520000600001,
  0x6000ac0124a0005200006010540080c016eb014eb012ea012ca012aa00e2b00006000b50086c0080c0174b0172b0142b0122b00c0a00a0a0080a0060a0000700006000ac0144a000520000600060,
  0x60104c00006001710080c0162b000060086c001200086c0004000040016e4016ca016aa00e2b00006000950086c000060486c0086c0080c0174b0172b0142b0122b00c0a00a0a0080a0060a00007,
  0x8c0080c0130a012ea012ca0104a000060082c0144b0122b00c0a00a0a0080a0060a00007000060008c000250008c000600048c0008c00050000060086c016aa0000600171000060104c0000600171,
  0x60a00007000060086c0104c0174a0170a016ea000060004000120000060008c0082c0150a014ea014ca0104a000060080c0174b0124b0142b00c0a00a0a0080a0060a00007000060008c0014000006,
  0x100006000ac000c0000ac000a0000ac000300008c000800048c0008c000600048c0008c00050000060086c016aa0000600160001600000601054008350170a0144b0124b00e4a00c0a00a0a0080a,
  0xc0a00a0a0080a0060a00007000060124a000060144b000ac000e000006000950086c010550080c0170a016ea016ca0142b0102b00c0a00a0a0080a0060a00007000060174b0144a000060124b000ac,
  0x142b0102b00c0a00a0a0080a0060a00007000060174b0144a000060124b000ac00100000ac0000100006000ac000c0000ac000a0000ac0023000020000ac00001000060104c000060082c0122b0102b,
  0x60008c0002000020000ac00001000060104c000060082c0122b0102b00c0a00a0a0080a0060a00007000060124a000060144b000ac000e000006000ac000950086c010550080c0170a016ea016ca,
  0x14ea014ca0104a000060080c0174b0124b0142b00c0a00a0a0080a0060a00007000060008c00001000060008c0080c0130a012ea012ca0104a000060082c0144b0122b00c0a00a0a0080a0060a00007,
  0x601054008350170a0144b0124b00e4a00c0a00a0a0080a0060a00007000060086c0104c0174a0170a016ea016ca016aa00006001600016000006001600000600040000c0000060008c0082c0150a,
  0x60144b0162b0102b00c0a00a0a0080a0060a0000700006000ac000a0000ac000300008c000600008c000500086c0006000c6c0086c004500082c0122b000060124a0004000160001600000600160,
  0xa0000ac00230000400164b0144b0102b00c0a00a0a0080a0060a0000700006000ac000250162b000060144c0164a000060144b000ac00020000ac0000100006008750144c010550172b0170b0164a,
  0xac000250162b000060144c0164a000060144b000ac00020000ac00100000ac0000100006008750144c010550172b0170b0164a000060144b0162b0102b00c0a00a0a0080a0060a0000700006000ac,
  0x150a014ca014aa00006000950086c0174b0172b0164a0162b0142b00c0a00a0a0080a0060a00007000060008c0144c0164a0000600020000400164b0144b0102b00c0a00a0a0080a0060a0000700006,
  0x40008740104c0170a012ea016ca016aa00006000950086c000060506c0086c0174b0172b0162b0142b00c0a00a0a0080a0060a00007000060008c0144a00006000e0000060008c0586c0086c0082c,
  0xa0a0080a0060a00007000060108c000200148c0108c000a0000060148c0108c008300486c0086c0002000c6c0486c0086c0065000002000060086c0144a0000600140000060086c0144c0164a00006,
  0x164a000060144b0162b00c0a00a0a0080a0060a000f200007000060008c000a00008c00030001600108c008740086c0105500835000060086c000060144c0172b0164a000060104c0144b0162b00c0a,
  0xc0a00a0a0080a0060a000f20000700006000ac000a0004ac000ac0102a00c2a00006002300162b000060144c0164a000060144b0008c000200008c000450008c0014000006014ac008750144c0172b,
  0x60486c0086c0144a0000600020000400164b0144b00c0a00a0a0080a0060a00007000060008c0002000160000ac00020000ac00001000ac00c2a00a2a00006000b403c8c0008c008750172b0164a,
  0x172b0164a0122b00c0a00a0a0080a0060a00007000060008c000250008c000600008c000500506c0086c0002000c6c0506c0086c004500080c0162b0142b000060144c0164a0144a000060004000002,
  0x86c0174b0172b0164a0122b00c0a00a0a0080a0060a00007000060008c000250008c000600008c000500086c0006000c6c0086c0065000040008740086c0105500815012ea000060086c000060174b,
  0xc6c0086c0045000006001310082c0122b000060124a00006000510104a000060005100e4a000060004000040001200086c00040000e0000060008c0586c0086c0080c0130a012ca012aa0000600095,
  0x200008c000e0000060008c0102a00a2a00006000200008c000a00048c0008c0102a00e2a00006000300302c0082c012cb0162b00c2b00a0a0080a0060a00007000060086c0008000c6c0086c00060,
  0x48c0008c000800048c0008c000600048c0008c000500082c0172b0162b00a0a0080a0060a00007000060086c001400086c00020001600008c000600008c0082c0148a0146a000060104c000060008c,
  0x80a0060a00007000060486c0086c0002000c6c0486c0086c0002004c6c00c6c0486c0086c0065000040001400008c008340170a016ea016aa0148a0146a000060302c0082c016cb012cb00c2b00006,
  0x148c0108c000200108c000a0000060148c0108c00a30000200108c0082c0172b016cb00006000200108c0104c014cb00006000200148c0108c000200108c000a0000060148c0108c008300162b00a0a,
  0x200108c0174b00006000200148c0108c000c00108c000a0000060148c0108c0083000a0a0080a0060a00007000060486c0086c00020000200108c0174b014cb00006000200148c0108c0002500006,
  0xb5010950104c00006000ac00020000ac00100000ac0000100006000b5010950104c014cb00006000ac000a0000ac00030000060148c0108c000c00108c000a0000060148c0108c00a30000200108c,
  0x82c012cb0162b00c2b00a0a0080a0060a00007000060086c0006000c6c0086c00450000060080c012aa000060004000020000200108c0174b00006000200148c0108c0002000020000ac0000100006,
  0x2000c6c0486c0086c0065000001000060104c0080c0130a012ea012ca000060082c0172b0162b00a0a0080a0060a00007000060086c001400086c017440172a0130a012ea0148a0146a000060302c,
  0x40017440142b0000601055000060080c0130a012ea012ca00a0a0080a0060a00007000060486c0086c00160000060080c0174b0172a0130a012ea0162b00a0a0080a0060a00007000060486c0086c,
  0x1055008340174b000060006c000200006c000e00006c00006014c40142b00006000750006c000a00006c000300104a00e4a00c0a00a0a0080a0060a00007000060080c0172a0130a012ea012ca00006,
  0x1200000600c6c0086c000c00086c0008000c6c0086c0006000c6c0086c006500126a00006001310000600c0c0122a001310080c0142b000060144a0000600120001200000600020017440142b00006,
  0x80a00007000060506c0086c0002000c6c0506c0086c0002000c6c0506c0086c0045000001000060086c0104c0170a016ea0126a000060080c0174b0126a0162b0122a00a0a0080a00007000060086c,
  0x16aa000060104c0126a000060126a0122a00a0a0080a00007000060506c0086c00020001600008c000200008c000e00008c000200008c000a00008c000300104c0126a000060126a0162b0122a00a0a,
  0x106c0000004c4c0104c0080c0174b0172a000060104c012cb0162b0122a00a0a0080a0060a00007000060106c000a0000060146c0106c00830000060004000001000060086c0104c0170a016ea016ca,
  0xa0a0080a0060a00007000060146c0106c0000004c4c0104c0080c0174b0172a00006012cb0162b0122a00a0a0080a0060a00007000060106c000a0000060146c0106c00a30001600106c000200146c,
  0x601724012ca0162b00a0a0080a0060a00007000060104c0080c0000600020000200146c0106c00020001600008c000200008c001000008c00001000060008c000a00008c000300000600e4a0162b,
  0x128a000060080c014cb0126a0162b00c2b00a0a0080a00007000060086c0008000c6c0086c0006000c6c0086c0065000a2a0000600031012640162b00a0a0080a000070000600076000060012000120,
  0x86c0002000c6c0506c0086c0045000140000060086c0104c0170a016ea016ca012ca0128a000060080c0174b0126a0162b00a0a0080a00007000060086c001200086c00001000060104c0080c0172a,
  0x8c000200008c017440150a014ea016ca0128a000060104c0126a000060008c000e00008c0102a00006000200008c00030000060126a0162b00a0a0080a00007000060506c0086c0002000c6c0506c,
  0x160000060104c0126a000060008c000e00008c000c0000060104c0080c0172a0170a016ea0128a000060104c012cb000060008c00030000060126a00a0a0080a00007000060506c0086c0002000160,
  0xe00008c0102a00006000a00008c000300126a00c0a00a0a0080a00007000060506c0086c0002000c6c0506c0086c0002000c6c0506c0086c0045000c2a000060004000020000200008c000200008c,
  0xc0a00a0a0080a00007000060086c001200086c0008000c6c0086c0006000c6c0086c0065000020000200008c000200008c00001000060086c0104c0170a016ea016aa000060104c0126a000060008c,
  0xe2a000060004000020000200008c000200008c00001000060086c0104c0170a016ea016aa000060126a000060008c000e00008c0086c010550102a00006000a00008c000300080c0174b0126a0162b,
  0x8c000200008c0107404c4c0104c00815012cb0126a000060008c000a00048c0008c000300104c0126a0102a00e2a00a0a0080a00007000060106c000a0000060146c0106c008300102a0000600031,
  0x60106c000a0000060146c0106c00a30001600106c000200146c0106c000c00106c0080c016cb014cb012ca00006010750104c0126a0102a00e2a00a0a0080a0060a00007000060106c0002000160,
  0x126a0102a00e2a00a0a0080a0060a00007000060106c00020001600008c000200008c0009404c4c0104c00815012cb0126a000060008c000a00048c0008c000300126a0102a00e2a00a0a0080a00007,
  0x800046c0006c000600046c0006c000500126a00e2a00a0a0080a00007000060162a00020000200146c0106c00020001600008c000200008c00001000060048c0008c000a00048c0008c0003000006,
  0xa0a0080a0060a000070000600002000060106c000a0000060146c0106c008300172a000060104c0080c000060002000040000400006c001200006c0000100006000750080c014cb000060046c0006c,
  0x162b00a0a0080a0060a00007000060106c012ca000a0000060146c0106c00a30017240130a012ea012ca012aa00a0a0080a0060a0000700006000200146c0106c017240130a012ea012ca012aa0162b,
  0xc6c0086c004500162b000060144c0164a001200012000006001200000600020000200146c0106c01724012ca0162b00c0a00a0a0080a0060a00007000060106c00025000060146c0106c012c4012aa,
  0x8c00140000060008c0082c0080c0130a012ea012aa000060082c0172b016cb012cb0164a0122b00a0a0080a0060a00007000060008c000600048c0008c000500302c0082c00c2b000060086c00060,
  0x8c000500300c0080c00c2b000060086c0006000c6c0086c00650001400086c0004000001000060008c0082c0080c0150a014ea014aa000060080c0174b016cb0164a00a0a0080a0060a0000700006,
  0x174b016cb014cb0164a0142b00a0a0080a0060a00007000060008c00001000060008c0082c0080c0130a012ea012aa000060082c0172b016cb0164a00a0a0080a0060a00007000060008c000600048c,
  0x60146c0106c008300162b0142b00a0a0080a0060a00007000060144a00006000510082c0122b000060124a00040001200086c0004000120000060008c0082c0080c0150a014ea014aa000060080c,
  0x102a00a2a00006000a00048c0008c0046c000750102a00e2a00006002300104c000060006c000a00006c00030000200106c0174b0172b00006000200146c0106c000200146c0106c000c00106c000a0,
  0x6c00074016cb014cb012cb010ca00c2b000750104c000060006c000e00006c00020001600008c000200008c000200008c00100000060008c0046c0007500e2a00a2a00006000e0000060008c0046c,
  0x100006010550082c014ca000060082c000060282c0082c0172b016ab012ab0164a00a2b0080a0060a0000700006000b600006001310162b000060144c0164a00020001600006c000200006c00020,
  0x48c0008c000600048c0008c000500086c00001000060082c000060082c000060302c0082c0172b016cb012cb0164a00c2b0080a0060a00007000060086c0008000c6c0086c0006000c6c0086c00450,
  0x86c00650001400086c00040000200008c05c6c0586c0086c01055008350082c014ea014ca014aa000060086c0174b0172b0164a0142b0080a0060a00007000060008c0002500c2b0048c0008c00080,
  0x108c014cb00006000200148c0108c000200108c000a0000060148c0108c008300082c000060172b016cb0164a0080a0060a00007000060486c0086c0002000c6c0486c0086c0002004c6c00c6c0486c,
  0x600048c0008c000500486c0086c00020000200108c014cb00006000200108c0109401055000060108c00001000060109501055000060108c000200108c000a00108c00a30000200148c0108c00020,
  0x60080c012aa000060004000040000c000006000950008c008750086c0150a000060086c000060174b0172b0164a0142b0080a0060a00007000060008c0002500c2b0048c0008c000800048c0008c,
  0x60086c0006000c6c0086c0045000160000060080c0172a012ea012ca000060486c0086c017240130a012ea016cb0164a00a0a0080a0060a00007000060486c0086c0002000c6c0486c0086c00650,
  0x86c0174b0172b0164a0142b00a0a0080a0060a00007000060008c000010048c0008c000600048c0008c000500086c00120000060302c0082c0172b016cb012cb0164a00c2b00a0a0080a0060a00007,
  0x8300000600c0c0122a001310080c0162b0142b000060144c0164a0144a00006001200012000006001200000600160000060080c0172a0130a012ea012ca0000600040001400086c000400014000006,
  0xa00008c002300080c000060174b012cb0164a0122a00a0a0080a0060a00007000060006c000a00006c0003000160000060146c0106c000200146c0106c000c00106c00006000a0000060146c0106c,
  0x8c00001000060008c000a00008c002300006c000010000601055008150174b0164a0122a00c0a00a0a0080a0060a00007000060006c00020000200008c000200008c00001000060008c000e00008c,
  0x60104c0174b0164a00a0a0080a0060a00007000060106c000c00106c000a0000060146c0106c0083000006001310000600020001600006c000200006c00020001600008c000200008c0000100006,
  0x300080c000060174b0164a00a0a0080a0060a00007000060106c000a00106c00a3000160000060146c0106c000200146c0106c000a00104c008150170a0150a016ea014ea016ca014ca016aa014aa,
  0x150a0130a016ea014ea016aa014aa00006012cb0128a0126a000060008c00100000060008c0105500e2a00a2a00006000e0000060008c0102a00a2a00006000a00048c0008c010550102a00e2a00006,
  0x60008c000250008c0000100006010750174b016cb014cb0164a00c2b00c0a00a0a0080a0060a00007000060048c0008c000600048c0008c000500106c00020000200008c000200008c008140170a,
  0x82c0080c0150a014ea014ca014aa000060174b0128a0126a0164a00a0a0080a0060a00007000060106c000650106c00040000010000600095010750174b0172b0164a00e4a00a0a0080a0060a00007,
  0x146c0106c00025000060106c0080c0130a000060104c0174b0164a00a0a0080a0060a00007000060106c000c00106c000a0000060146c0106c00830000060080c0000600020000200106c0016000006,
  0xa0a0080a0060a00007000060006c008140130a012ea012aa000060080c012ca000060080c000060174b0164a00a0a0080a0060a00007000060006c000a00006c0003000160000060146c0106c00020,
  0x80c0130a0126a000060174b012cb0126a0164a00a0a0080a0060a00007000060008c000a00008c002300006c000650006c000010000601055008150080c012ca000060080c000f2000060174b0164a,
  0x8c000450008c00000058ac0006c04c4c010550104c05c0c008150080c0130a012ca0126a000f2000060006c0174b0126a0164a00a0a0080a0060a00007000060008c000000006c04c4c0104c05c0c,
  0x7000060104c0080c00006001200012000006001200000601724012ea012ca0126a00c0a00a0a0080a0060a00007000060104c0080c0000600020001600006c000200006c00020001600008c00020,
  0x174b0172b0164a0162b0142b0122b00a0a0080a0060a00007000060144c0164a0144a0124a00006000400012000120000060012000006001200000601724012ea012ca012aa00c0a00a0a0080a0060a,
  0x400004000020000200006c000200006c000200006c0007401055016cb014cb012cb00c2b00006000750104c000060006c000c00006c000a00006c00030000060080c
]
private def s9 : State := State.mk 3 158495015378276029376117657726 11157179742340254441588666360395798185193345 2595360412313663110396 197379 49008645558 58902408630 2370478671065715310636 4573968371548179 5445847423249353989713624309124592307712 10225404067310354904733561389440 9797894147 0 [(0, 9, 2), (0, 10, 3), (0, 11, 5)]
private def w9 : List Nat := [
  0x60128a0084b0048c0008c000300104c0144b000060106c012840126a0144b0084b00007000060106c008300000600131000060013100006001310126a000060013100c0c0124b0122a0000600031,
  0x106c012840126a0144b0084b00007000060106c00a30001600106c00020008140150a014ea012ca012aa0128a0126a000060172b0152b012ca012aa0128a0126a0164b0122a00007000060008c00065,
  0x144a0015100006000200002000814012ca012aa0128a0126a000060174b0172b0152b012ca012aa0128a0126a0164b0122a00007000060008c00065000060128a0084b0048c0008c000300144b00006,
  0x60106c00a30001600106c000200146c0106c008140174a012ea012aa0128a0126a000060304c0104c012ea012aa0128a0126a00c4b0122a00007000060106c00002000060106c008300080c00006,
  0x60106c012840146a0126a0084b0064b00007000060106c008300000600020000200146c0106c00814012ea012aa0128a0126a00006012ea012aa0128a0126a00c4b0122a00007000060106c00002,
  0x106c012840146a0126a0084b0064b00007000060106c00a30001600106c00814012ea012aa0128a000060152b012ea012aa0128a0122a00007000060104c0146a000060106c000650304c0104c00c4b,
  0x12aa0128a000060152b012ea012aa0128a0122a00007000060146a000060106c00020012640164b0064b0122a00007000060008c000650008c00025000060128a0084b0048c0008c0003000c4b00006,
  0x8c000300104c0148a000060106c000450304c0104c00c4b000060106c012a40128a0126a00a4b00007000060106c012840126a0084b00007000060106c008300128a0082c000060002000814012ea,
  0x6000950106c00835008150172b0152b012ea012aa0126a0164b0122a0080a00007000060008c0002500c4b0048c0008c008140150a014ea014ca014aa00006012aa00a4b0048c0008c000800048c,
  0xa4b0048c0008c000800048c0008c000300148a000060106c0006500c4b000060106c012a40128a0126a00a4b00007000060106c012840126a0084b00007000060106c00a30001600106c00020000c0,
  0x82c0080c000060002000020000c000006000950106c00835008150174b0172b0152b012ea012aa0126a0164b0122a0080a00007000060008c0002500c4b0048c0008c00001000060081500006012aa,
  0xc4b000060106c012840126a0084b00007000060106c00830000060152a0144b0080c0014000140000060014000006001400000601524012ea014ca012aa0128a0126a0164b00c0a00007000060104c,
  0x400008c01524014cb012aa0126a00007000060008c000600008c0005000c4b000060106c012840126a0084b00007000060106c00a30001600106c001200106c0104c0152a00006000650304c0104c,
  0x80a0060a00007000060172a012aa0128a0126a000060104c0080c0000600020001200106c0152a0000600040000650008c001400008c001200008c01524014cb012aa0128a0126a00007000060008c,
  0x12ea0128a0126a00a4b00007000060106c00002000060106c00830000060144a0015100006001400080c0152a000060104c0130a012ea0128a0126a0000600136000060013100006008140144b00a0a,
  0x126a0084b0064b00007000060106c008300000600020000200146c0106c008140130a012ea0128a0126a00a4b00007000060106c00002000060106c00a30001600106c000200146c0106c008140130a,
  0xa4b000060106c012840146a0126a0084b0064b00007000060106c00a30001600106c008140130a012ea0128a00007000060104c0146a000060106c000650284c0104c00a4b000060106c012840146a,
  0x128a0082c0000600020008140130a012ea0128a00007000060146a000060106c00020012640164b0064b00007000060008c000650008c0002500c4b0048c0008c000250128a0084b0048c0008c00030,
  0x7000060106c00a30001600106c00001000060106c0082c0150a014ea014ca014aa000060104c0148a000060106c000450284c0104c00a4b000060106c012840126a0084b00007000060106c00830,
  0x82c000060002000020008140174b0130a012ea0126a0164b0080a00007000060008c0002500a4b0048c0008c000800048c0008c000300148a000060106c0006500a4b000060106c012840126a0084b,
  0xa30001600106c001200106c0104c0152a00006000650284c0104c00a4b000060106c012840126a0084b00007000060106c00830000060152a0144b0080c001400014000006000650174a000060104c,
  0x7000060008c01524012ea014ab0128a0126a00007000060008c000400008c01524012ea014ab0126a00007000060008c000600008c0005000a4b000060106c012840126a0084b00007000060106c,
  0x60172a0128a0126a000060104c0080c0000600020001200106c0152a0000600040000650008c001400008c001200008c01524012ea014ab0128a0126a00007000060008c01524014ab0128a0126a,
  0x60106c00830000060064a0000600051000060013100006001200000200006008150172a0152a0128a0126a0144b000060104c0080c000060081400e4b000060082c008150144b0080a0060a00007,
  0x12ea0144b0084b0122a00007000060106c00a30001600106c001200104c008150152b0130a012ea0144b0122a00007000060106c001200204c0104c008150152b0130a012ea0144b0084b0122a00007,
  0x144b000060106c000800146c0106c0083000c4a000060005100a4a00006000510084a0000600020001200104c008150152b0130a012ea0144b0122a00007000060106c001200104c008150152b0130a,
  0x48c0008c000300144b000060106c000800146c0106c00a30001600106c00020008140172b0152b0130a012ea0126a0164b0122a00c0a00a0a0080a00007000060008c000800048c0008c000300104c,
  0x104c000060106c000800146c0106c00830000060152a0144b0080c0013100e4a000060002000020008140174b0172b0152b0130a012ea0126a0164b0122a00c0a00a0a0080a00007000060008c00080,
  0x60008c00001000060008c0144c0164a00006000400048c0008c000600048c0008c00050000060106c000800146c0106c00a30001600106c001200106c0104c0152a00006000010104a000060304c,
  0x6008140104b000060082c008150144b00e2a00a0a0080a0060a00007000060172a0126a000060104c0080c0000600020001200106c0152a0000600040000010008c0104a00006001400008c00120,
  0x6001200000600c6c0086c000010000600c6c0086c0144c0164a0144a00006000a00086c0006000c6c0086c0065000e4a000060004000002000060104c0080c000060080c000060144c0164a0144a,
  0x104a000060144b0008c000010048c0008c000800048c0008c000300082c000060046c0006c000600046c0006c00050008140080c0174b0126a0122a0102a00e2a0080a00007000060086c0144a0104a,
  0x60144b0008c00001000060048c0008c000200048c0008c000800048c0008c00230008140172b0152b0130a0126a0164b0144b0122a00e2a0080a00007000060008c00001000060046c0144c0164a,
  0xe2a00c0a00a0a0080a0060a00007000060006c0144c0164a0144a0000600020008140172b0152b0130a0126a0164b0144b0122a00e2a0080a00007000060008c00001000060046c0144c0164a0104a,
  0x2000060104c0080c000060080c000060006c0144a0104a0000600002000060104c0080c000060080c000060006c0144c0164a0104a0000600120000060006c008140080c0174b0126a0164a0122a,
  0x12000120001200000200006008150172a0152a0126a0144b000060104c0080c00006000400004000002000060104c0080c000060080c000060144c0164a0144a0104a00e4a00006000400004000040,
  0x12aa0146a000060082c0152b012ca012aa0122a0060a00007000060008c000600008c000500104c0144b000060106c012840144b0084b0060a00007000060106c008300000600131000060013100006,
  0x84b004ac000ac000300008c000400008c001200008c015040130b012ca012aa0128a0104b00006008350152b012ca012aa0128a0122a0060a00007000060008c008340082c008150150a014ea012ca,
  0x128a0084b0048c0008c0003000006001310144b000060106c012840144b0084b0060a00007000060106c00a30001600106c000400002000160000ac000450128a0084b004ac000ac00230000450128a,
  0x1724012ca012aa0128a0164b0060a00007000060104c0080c00006001200106c0152a0002000834008150174b0172b0152b012ea012ca012aa0128a0164b0122a0060a00007000060008c0006500006,
  0x130a012ea012aa0128a00c4b0060a00007000060106c00002000060106c00830000060144a0015100006001400080c0152a000060104c0130a012ea012aa0128a000060013600006001310000600020,
  0x60106c008300128a0082c00006001510000600020000200146c0106c008140130a012ea012aa0128a00c4b0060a00007000060106c00002000060106c00a30001600106c000200146c0106c00814,
  0x12aa00a4b0048c0008c000800048c0008c000300104c0148a0146a000060106c000450304c0104c00c4b000060106c012a40128a0146a00a4b0060a00007000060106c012840146a0084b0060a00007,
  0x128a0146a00a4b0060a00007000060106c012840146a0084b0060a00007000060106c00a30001600106c00020008140130a012ea012aa0164b0080a0060a00007000060008c000010048c0008c00025,
  0x8140174b0130a012ea012aa0164b0080a0060a00007000060008c000010048c0008c00025012aa00a4b0048c0008c000800048c0008c000300148a0146a000060106c0004500c4b000060106c012a4,
  0x130a012ea012aa0128a0102a00e2a00c0a0060a00007000060174a014ca0146a000060006c0002500c4b0046c0006c000250128a0084b0046c0006c000300174a000060104c0082c000060002000020,
  0x60a00007000060106c012840084b0060a00007000060106c008300128a0082c0000600140001400000600020008140130a012ea012aa0128a00c0a0060a00007000060174a0164b000060006c00814,
  0x106c012840084b0060a00007000060106c00a30001600106c00001000060106c0082c0150a014ea014ca014aa000060104c0148a000060106c000450304c0104c00c4b000060106c012a40128a00a4b,
  0x164b0080a0060a00007000060008c0002500c4b0048c0008c00025012aa00a4b0048c0008c000800048c0008c000300148a000060106c0006500c4b000060106c012a40128a00a4b0060a0000700006,
  0x104c0152a00006000650304c0104c00c4b000060106c012840084b0060a00007000060106c00830000060152a0144b0080c00140001400000600140000060002000020008140174b0130a012ea012aa,
  0x128a0060a00007000060008c000400008c01524012ea014cb012aa0060a00007000060008c000600008c0005000c4b000060106c012840084b0060a00007000060106c00a30001600106c001200106c,
  0x60172a012aa0128a000060104c0080c0000600020001200106c0152a0000600040000650008c001400008c001200008c01524012ea014cb012aa0128a0060a00007000060008c01524014cb012aa,
  0x106c00830000060152a0144b0080c001310000600131000060012000002000060172a0152a012aa0128a0144b000060104c0080c000060081400e4b000060082c008150144b00a0a0080a0060a00007,
  0x8c000600008c0005000a4b000060106c012840084b0060a00007000060106c00a30001600106c001200106c0104c0152a00006000650284c0104c00a4b000060106c012840084b0060a0000700006,
  0x650008c001400008c001200008c015240130a014ab0128a0060a00007000060008c015240130a012ea014ab0128a0060a00007000060008c000400008c015240130a012ea014ab0060a0000700006,
  0x486c0106c000200106c00006000a00486c0106c000060002004c6c0486c0106c008300082c0144b0080a0060a00007000060172a0128a000060104c0080c0000600020001200106c0152a0000600040,
  0x152a0144b000060104c0080c0000600120001200012000002000060172a0152a0128a0144b000060104c0080c0000600020000200106c00006000a00106c00006000800106c0000600a300002004c6c,
  0x14aa0148a0146a00c4b0142a00007000060106c00002000060106c008300082c000060124a00131000060015100006001510146a000060015100c2c0144b0142a00006001200012000002000060172a,
  0x14cb014aa0148a0146a00c4b0142a00007000060106c00002000060106c00a30001600106c000200146c0106c00160000060104c0080c0172a000060104c014aa0148a0146a000060304c0104c014cb,
  0x104c00c4b000060106c014a40146a0126a00a4b0080a00007000060106c000800146c0106c008300084a000060064400006000510000600020000200146c0106c000250104c014aa0148a0146a00006,
  0x1600008c00001000060048c0008c000a00048c0008c000800048c0008c000300104c014aa000060152b014aa0142a0080a00007000060104c0126a000060106c000010104a00e4a00a4a000060304c,
  0x400008c00001000060048c0008c0144c0164a0104a00e4a00006000600008c0005000c4b000060106c014a40146a0126a00a4b0080a00007000060106c000800146c0106c00a30001600106c00020,
  0x152b014aa0142a0080a00007000060126a000060106c00040000010008c0104a00e4a00a4a00006001400008c014640142a0080a00007000060008c00001000060008c0144c0164a0104a00a4a00006,
  0xc0000060146c0106c000800106c00006008300144c0164a0104a00e4a00c4a000060002000020001600008c00001000060048c0008c000a00048c0008c000800048c0008c000300104c014aa00006,
  0xa0a0080a00007000060126a000060106c000c00146c0106c00001000060106c00a3000160000060146c0106c008140152b014aa0148a0164a0142a0102a00e2a00c0a00a0a0080a00007000060106c,
  0x450304c0104c00c4b000060106c012840146a0084b00007000060106c00830014aa0080c00006001310148a0080c00006000400004000020008140152b014aa0148a0164a0142a0102a00e2a00c0a,
  0x84b00007000060106c00a30001600106c0002000160000060174b0152b0146a0164b0142a00a0a0080a00007000060008c000010048c0008c000800048c0008c000300104c012aa0128a000060106c,
  0x200002000160000060174b0172b0152b0146a0164b0142a00a0a0080a00007000060008c000010048c0008c000800048c0008c00030012aa0128a000060106c0004500c4b000060106c012840146a,
  0x14aa0148a0146a0142a00007000060304c0104c012ca00c4b000060106c00006014a40148a0128a0146a00a4b00c0a00007000060106c012840146a0084b00c0a00007000060106c008300080c00006,
  0x146a0084b00c0a00007000060106c00a30001600106c00140000060106c0152a0130a012ea000060104c012ca0128a000060106c017440172a010ca00eca014aa00caa0148a0146a000060082c014cb,
  0x160000060080c0174b0172a014aa0148a0146a000060082c014cb014aa0148a0146a0142a0000700006012ca00c4b000060106c00006014a40148a0128a0146a00a4b00c0a00007000060106c01284,
  0x200002000120000060174b0172b0152b014aa0146a0164b0142a00c0a0080a00007000060008c000c00048c0008c00025014aa00a4b0048c0008c000800048c0008c00030012ca0128a000060106c,
  0x146a00006001560000600151000060012000120001200000600002000060172a0152a012ca000060104c0082c0080c00006001200012000002000060172a0152a0128a000060104c0082c0080c00006,
  0x106c00a30001600106c000200146c0106c008340150a014ea0148a0146a00a4b00007000060106c00002000060106c00830000060124a0013100006001200082c0152a000060104c0150a014ea0148a,
  0x106c000650284c0104c00a4b000060106c014840146a0126a0084b0064b00007000060106c008300000600020000200146c0106c008340150a014ea0148a0146a00a4b00007000060106c0000200006,
  0xc4b0048c0008c000250148a0084b0048c0008c0003000a4b000060106c014840146a0126a0084b0064b00007000060106c00a30001600106c008340150a014ea0148a00007000060104c0126a00006,
  0x106c012840146a0084b00007000060106c008300148a0080c0000600020008340150a014ea0148a00007000060126a000060106c00020014640126a0164b0064b00007000060008c000650008c00025,
  0x106c0006500a4b000060106c012840146a0084b00007000060106c00a30001600106c00001000060106c0080c0130a012ea012ca012aa000060104c0128a000060106c000450284c0104c00a4b00006,
  0x82c001200012000006000650172a000060104c0080c000060002000020008340172b0150a014ea0146a0164b0080a00007000060008c0002500a4b0048c0008c000800048c0008c000300128a00006,
  0x14840128b0146a0084b00007000060106c00a30001600106c001400106c0104c0152a00006000650284c0104c00a4b000060106c014840128b0146a0084b00007000060106c00830000060152a0124b,
  0x60008c01524012ab0148a0146a00007000060008c01524014ea012ab0148a0146a00007000060008c000400008c01524014ea012ab0146a00007000060008c000600008c0005000a4b000060106c,
  0x8350080c0124b0080a0060a00007000060174a0148a0146a000060104c0082c0000600020001400106c0152a0000600040000650008c001400008c001200008c01524014ea012ab0148a0146a00007,
  0x150a014ea0124b0084b0142a00007000060106c00830000060064a0000600051000060015100006001400000200006008350174a0152a0148a0146a0124b000060104c0082c000060083400e4b00006,
  0x1400104c008350152b0150a014ea0124b0084b0142a00007000060106c00a30001600106c00140000060104c008350152b0150a014ea0124b0142a00007000060106c001400204c0104c008350152b,
  0x800048c0008c000300104c0124b000060106c000800146c0106c0083000c4a000060005100a4a00006000510084a0000600020001400104c008350152b0150a014ea0124b0142a00007000060106c,
  0x80a00007000060008c000800048c0008c000300124b000060106c000800146c0106c00a30001600106c00020008140174b0152b0150a014ea0146a0164b0142a00c0a00a0a0080a00007000060008c,
  0x6000010104a000060304c0104c000060106c000800146c0106c00830000060152a0124b0082c0015100e4a000060002000020008140174b0172b0152b0150a014ea0146a0164b0142a00c0a00a0a,
  0x104a0000600140000060008c001200008c00001000060008c0144c0164a00006000400048c0008c000600048c0008c00050000060106c000800146c0106c00a30001600106c001400106c0104c0152a,
  0x82c000060144c0164a0124a00006008340104b00006008350080c0124b00e2a00a0a0080a0060a00007000060174a0146a000060104c0082c0000600020001400106c0152a0000600040000010008c,
  0x7000060086c0124a0104a00006001400000600c6c0086c000010000600c6c0086c0144c0164a0124a00006000a00086c0006000c6c0086c0045000e4a000060004000002000060104c0082c00006,
  0x1000060046c0144c0164a0104a000060124b0008c000010048c0008c000800048c0008c000300080c000060046c0006c000600046c0006c00050008340082c0172b0146a0142a0102a00e2a0080a,
  0x60046c0144c0164a0104a000060124b0008c00001000060048c0008c000200048c0008c000800048c0008c00230008340174b0152b0150a0146a0164b0124b0142a00e2a0080a00007000060008c,
  0x82c0172b0146a0164a0142a00e2a00c0a00a0a0080a0060a00007000060006c0144c0164a0124a0000600020008340174b0152b0150a0146a0164b0124b0142a00e2a0080a00007000060008c00001,
  0xe4a0000600040000400004000002000060104c0082c000060082c000060006c0124a0104a0000600140000060006c00002000060104c0082c000060082c000060006c0144c0164a0104a0000600834,
  0x6001510000600151000060014000140001400000200006008350174a0152a0146a0124b000060104c0082c00006000400004000002000060104c0082c000060082c000060144c0164a0124a0104a,
  0x130a012ea014ca012ca014aa012aa0126a000060080c0152b014ca014aa0142a0060a00007000060008c000600008c000500104c0124b000060106c014840124b0084b0060a00007000060106c00830,
  0x148a0084b004ac000ac00230000450148a0084b004ac000ac000300008c001400008c000400008c00140000060104c00835008150152b014ca014aa0148a0142a0060a00007000060008c008140080c,
  0x142a0060a00007000060008c00065000060148a0084b0048c0008c0003000006001510124b000060106c014840124b0084b0060a00007000060106c00a30001600106c000400002000160000ac00045,
  0x60015600006001510000600020017440172b014ca014aa0148a0164b0060a00007000060104c0082c00006001400106c0152a0002000834008150174b0172b0152b014ea014ca014aa0148a0164b,
  0x1600106c000200146c0106c008340150a014ea014aa0148a00c4b0060a00007000060106c00002000060106c00830000060124a0013100006001200082c0152a000060104c0150a014ea014aa0148a,
  0x106c012840126a0084b0060a00007000060106c008300148a0080c00006001310000600020000200146c0106c008340150a014ea014aa0148a00c4b0060a00007000060106c00002000060106c00a30,
  0x8c000010048c0008c00025014aa00a4b0048c0008c000800048c0008c000300104c0128a0126a000060106c000450304c0104c00c4b000060106c014a40148a0128a0126a00a4b0060a0000700006,
  0x60106c014a40148a0128a0126a00a4b0060a00007000060106c012840126a0084b0060a00007000060106c00a30001600106c0002000834008150150a014ea014aa0164b0080a0060a0000700006,
  0x200002000834008150172b0150a014ea014aa0164b0080a0060a00007000060008c000010048c0008c00025014aa00a4b0048c0008c000800048c0008c000300128a0126a000060106c0004500c4b,
  0x6c008140150a014ea014aa0148a0102a00e2a00c0a0060a00007000060172a012ca0126a000060006c0002500c4b0046c0006c000250148a0084b0046c0006c000300172a000060104c0080c00006,
  0x128a00a4b0060a00007000060106c012840084b0060a00007000060106c008300148a0080c0000600120001200000600020008140150a014ea014aa0148a00c0a0060a00007000060172a0164b00006,
  0x60106c012840084b0060a00007000060106c00a30001600106c00001000060106c0080c0130a012ea012ca012aa000060104c0128a000060106c000450304c0104c00c4b000060106c014a40148a,
  0x164b0080a0060a00007000060008c0002500c4b0048c0008c00025014aa00a4b0048c0008c000800048c0008c000300128a000060106c0006500c4b000060106c014a40148a0128a00a4b0060a00007,
  0x6000650304c0104c00c4b000060106c014840128b0084b0060a00007000060106c00830000060152a0124b0082c0012000120000060012000006000200002000834008150172b0150a014ea014aa,
  0x60008c000400008c01524014ea012cb014aa0060a00007000060008c000600008c0005000c4b000060106c014840128b0084b0060a00007000060106c00a30001600106c001400106c0104c0152a,
  0x148a000060104c0082c0000600020001400106c0152a0000600040000650008c001400008c001200008c01524014ea012cb014aa0148a0060a00007000060008c01524012cb014aa0148a0060a00007,
  0x152a0124b0082c001510000600151000060014000002000060174a0152a014aa0148a0124b000060104c0082c000060083400e4b00006008350080c0124b00a0a0080a0060a00007000060174a014aa,
  0x60106c014840128b0084b0060a00007000060106c00a30001600106c001400106c0104c0152a00006000650284c0104c00a4b000060106c014840128b0084b0060a00007000060106c0083000006,
  0x8c015240150a012ab0148a0060a00007000060008c015240150a014ea012ab0148a0060a00007000060008c000400008c015240150a014ea012ab0060a00007000060008c000600008c0005000a4b,
  0xa00506c0106c00006000200546c0506c0106c008300080c0124b0080a0060a00007000060174a0148a000060104c0082c0000600020001400106c0152a0000600040000650008c001400008c00120,
  0x600140001400014000002000060174a0152a0148a0124b000060104c0082c0000600020000200106c00006000a00106c00006000800106c0000600a30000200546c0506c0106c000200106c00006,
  0x588c0108c0083000c4b0046c0006c000800046c0006c0003000a4a00006000510084a00006000510064a0000600051000060164b0162a001400014000002000060174a0152a0124b000060104c0082c,
  0x16cb014cb012cb0124b0102a00e2a00c0a00a0a0080a0060a00007000060588c0108c0007400815016cb014cb012cb0144b0102a00e2a00c0a00a0a0080a0060a00007000060588c0108c000200148c,
  0x102a00e2a00c0a00a0a0080a0060a00007000060108c00074008150172b016cb014cb012cb0144b0124b0102a00e2a00c0a00a0a0080a0060a00007000060108c000800148c0108c00a300007400835,
  0x60588c0108c00120000060172b0152b012cb0144b00a0a0080a0060a00007000060588c0108c000200148c0588c0108c008300124b0006c0002000074008350174b016cb014cb012cb0144b0124b,
  0x60108c00120000060172b0152b016cb012cb0144b00c4b00a0a0080a0060a00007000060108c000800148c0108c00a30008140080c0130a012ea012ca000060172b0152b00a0a0080a0060a00007,
  0x152b014cb0124b00a0a0080a0060a00007000060588c0108c000200148c0588c0108c008300144b0006c00020008140080c0130a012ea012ca000060174b0172b0152b0144b00a0a0080a0060a00007,
  0x14cb0124b00c4b00a0a0080a0060a00007000060108c000800148c0108c00a30008140080c0130a012ea014ca012ca000060174b0152b00a0a0080a0060a00007000060588c0108c00140000060174b,
  0x46c0006c000800046c0006c0003000e4a000060002000020008140080c0150a014ea014ca012ca000060174b0172b0152b0124b00a0a0080a0060a00007000060108c00140000060174b0152b016cb,
  0xa0a0080a0060a00007000060588c0108c000010000600075016ab014ab012ab0144b0102a00e2a00a0a0080a0060a00007000060588c0108c00001000060108c000200148c0588c0108c0083000006,
  0x6000750172b016ab014ab012ab0144b0124b0102a00e2a00a0a0080a0060a00007000060108c00001000060108c000800148c0108c00a30000010000600075016ab014ab012ab0124b0102a00e2a,
  0xe2a0080a0060a00007000060108c000200148c0588c0108c008300124b0006c000200000100006000750174b016ab014ab012ab0144b0124b0102a00e2a00a0a0080a0060a00007000060108c00001,
  0x144b00e2a0080a0060a00007000060108c000800148c0108c00a30008140080c012ca012aa000060172b0152b0104a00e2a0080a0060a00007000060588c0108c00120000060172b0152b012ab0144b,
  0x60108c000200148c0588c0108c008300144b0006c00020008140080c012ca012aa0104a000060174b0172b0152b0144b00e2a0080a0060a00007000060108c00120000060172b0152b016ab012ab,
  0x108c000800148c0108c00a30008140080c014ca012ca014aa012aa000060174b0152b0104a00e2a0080a0060a00007000060588c0108c00140000060174b0152b014ab0124b00e2a0080a0060a00007,
  0x2000020008140080c014ca012ca014aa012aa0104a000060174b0172b0152b0124b00e2a0080a0060a00007000060108c00140000060174b0152b016ab014ab0124b00e2a0080a0060a0000700006,
  0x104a00e2a0060a00007000060586c0106c014440104a00e2a0060a00007000060586c0106c000400144b0124b00e2a0060a00007000060106c0083000e4a000060004000002000060144a0124a00006,
  0x400004000020000400174b0144b0124b00e2a0060a00007000060106c000400172b0144b0124b00e2a0060a00007000060106c000400168b0144b0124b00e2a0060a00007000060106c00a3001244,
  0x14ac010ac000320000600a3000020014ac058ac010ac0003200006008300144b0008c000800048c0008c002300124b0006c000800046c0006c0003000c4a000060005100a4a00006000510084a00006,
  0x8c002300144b0006c00020000200008000006014ac010ac000320000600a30000060172b0152b00c0a00a0a0080a0060a00007000060588c0108c000200148c0588c0108c00830000200008000006,
  0xc0a00a0a0080a0060a00007000060588c0108c000200148c0588c0108c00830000200008000006014ac010ac000320000600a3000020014ac058ac010ac0003200006008300124b0008c000800048c,
  0x60588c0108c000c00108c000200148c0588c0108c00830000060046c0006c000600046c0006c0005000e4a000060002000020000200008000006014ac010ac000320000600a30000060174b0152b,
  0xa30000740302c008350082c0080c0104a000060124b00e2a00c0a00a0a0080a0060a00007000060588c0108c000740082c0300c008150080c0104a000060144b00e2a00c0a00a0a0080a0060a00007,
  0xe2a00c0a00a0a0080a0060a00007000060108c000740082c0300c008150080c0104a000060172b0144b0124b00e2a00c0a00a0a0080a0060a00007000060108c000c00108c00080000060148c0108c,
  0x104a000060082c0144b00e2a00a0a0080a0060a00007000060006c000400144b0124b00e2a00a0a0080a0060a00007000060006c00020000740302c008350082c0080c0104a000060174b0144b0124b,
  0x106c000200146c0586c0106c0083000e4a000060004000002000060144a0124a0000600040000400006c00074008350104a000060080c0124b00e2a00a0a0080a0060a00007000060006c0007400815,
  0x106c00080000060146c0106c00a30012440104a00e2a0080a0060a00007000060586c0106c014440104a00e2a0080a0060a00007000060586c0106c000400144b0124b00e2a0080a0060a0000700006,
  0x400004000020000400174b0144b0124b00e2a0080a0060a00007000060106c000400172b0144b0124b00e2a0080a0060a00007000060106c00040016ab0144b0124b00e2a0080a0060a0000700006,
  0x400004000002000060144a0124a0104a00e4a00006
]
private def s10 : State := State.mk 3 4723519685917998600318 11151733894906779683522195341810241573494785 64764 197379 438 58902408630 0 0 0 0 0 0 []
private def w10 : List Nat := [
  0x7000060108c000600148c0108c00a300204c0104c0084b000060106c000600146c0106c008300064a000060005100e2a0000600018000310104c0102c0080c00c0a00a0a0080a0060a0000600017,
  0x162a0122a0102a0000600002000060108c0148b0144b0162a0142a0102a0000600002000060108c00c0c0148b0144b0124b0162a0142a0122a00006000200282c0102c0124b00a4b0162b0142b0060a,
  0xac00c0c0148b0144b0124b0162a0142a0122a00032000060004500c4b004ac000ac0000600060004ac000ac000060023000a4b0048c0008c000600048c0008c0003000140000060108c00c0c0124b,
  0x148b0144b0124b0142a0122a0102a00032000060000200006000ac0048c00c0c0124b0162a0122a0102a00032000060000200006000ac0048c0148b0144b0162a0142a0102a00032000060000100006,
  0xc0c0124b0162a0122a0102a0000600002000060008c0148b0144b0162a0142a0102a0000600002000060008c00c0c0148b0144b0124b0162a0142a0122a00006000200000100006000ac0048c00c0c,
  0x106c0102c0172b0152b0122a0060a00007000060106c00c0c0164b0144b0124b0162a0142a0122a000060002000002000060008c00c0c0148b0144b0124b0142a0122a0102a0000600002000060008c,
  0x600146c0106c00a3000160000060106c00c0c0144b0124b0142a0122a0102a0000600002000060106c0164b0144b0162a0142a0102a000060107400815000060106c0150a000060106c000060586c,
  0xac00c0c0168b0164b0124b0162a0142a0122a00032000060004500c4b004ac000ac0000600060004ac000ac000060023000a4b0048c0008c000600048c0008c000300202c0102c0084b000060106c,
  0x124b0142a0122a0102a00032000060000100006000ac0048c00c0c0168b0164b0124b0162a0122a0102a00032000060000200006000ac0048c0168b0164b0162a0142a0102a00032000060000100006,
  0x164b0124b0162a0122a0102a0000600002000060008c0168b0164b0162a0142a0102a0000600002000060008c00c0c0168b0164b0124b0162a0142a0122a00006000200000200006000ac0048c00c0c,
  0x106c0102c0172b0152b0122a0060a00007000060106c00c0c0164b0144b0124b0162a0142a0122a000060002000002000060008c00c0c0124b0142a0122a0102a0000600002000060008c00c0c0168b,
  0x82500e4a000060002000140000060106c00c0c0164b0124b0162a0122a0102a0000600002000060106c0164b0144b0162a0142a0102a000060107400815000060106c0170a000060106c000060506c,
  0x82a00006000310062a00006000310104c0082c0080c00c0a00a0a0080a0060a00006000200002000020000400004000040000200162b0142b0122b000060144c0142c0164a0144a0124a0104a00006,
  0x60284c0104c00a4b000060108c00006008300006c000a00006c000800006c0005000c2c0144b0142a000060003100c0c0124b0122a0001800e2a000060001800a2a00006000310064a0000600051,
  0x172b0152b0164b0142a0122a00c0a00a0a0080a0060a0000700006000ac00025000ac0004500a4b000ac00030000060108c0006500a4b000060108c0000600a30001600108c000010104a00c4a0084a,
  0x25000ac000e0000ac000010104a00c4a0084a0000600a4b000ac000300008c000a00008c000800008c002500006c001400006c001200006c00020000450108c00020000740105500835008150174b,
  0xac000010104a00c4a0084a0000600a4b000ac000300088c000a00088c000800088c00450001400008c001200008c0002000160000ac00025000ac000010104a00c4a0084a0000600a4b000ac00230,
  0xac008940006c0105500835008150080c0152b0142a0122a00c0a00a0a0080a0060a0000700006000f20006c00006000ac000010104a00c4a0084a0000600a4b000ac0023000025000ac0006500006,
  0x106c00001000060080c0130a012ea012ca0128a000060172b0152b012ab0144b0122a0080a0060a00007000060586c0106c00830000060164b0162a0004000040001400088c0002000160000ac00025,
  0x60172b0152b016ab012ab0144b00a4b0122a0080a0060a00007000060106c00a3000001000060106c0082c0150a014ea014ca014aa0148a000060172b0152b0122a0080a0060a00007000060586c,
  0x700006010740106c0104c0082c008150174a014ca0148a000060082c0172b0152b0144b0122a0080a0060a00007000060008c000800008c000500106c00001000060080c0130a012ea012ca0128a,
  0x80c0172b0122a0080a0060a00007000060008c001200008c000450008c0008000cac010750106c008150080c0130a012ca012aa0128a000f2000060106c000060172b0152b0144b0122a0080a0060a,
  0x164b0144b0162a0142a000060002000001000060106c0082c014ca014aa0148a000060174b0172b0152b0144b0122a0080a0060a00007000060106c00040000400008c000e00008c0486c0106c00006,
  0x60174b0152b0142a0080a0060a00007000060586c0106c00001000060082c0150a014ea014ca0148a000060174b0152b014ab0124b0142a0080a0060a00007000060586c0106c008300000600c2c,
  0x500106c00001000060082c0150a014ea014ca0148a000060174b0152b016ab014ab0124b00a4b0142a0080a0060a00007000060106c00a3000001000060106c0080c0130a012ea012ca012aa0128a,
  0x106c000060174b0152b0124b0142a0080a0060a0000700006010740106c0104c00835008150080c0172a012ca0128a000060080c0174b0152b0124b0142a0080a0060a00007000060008c000800008c,
  0x40000400008c001400008c000e00008c0506c0106c000060082c0174b0142a0080a0060a00007000060008c000450008c0008000cac010750106c008350082c0150a014ca014aa0148a000f200006,
  0xa2b000060086c0006000c6c0086c0045000e4a000060001800a4a00006000200002000001000060106c0080c012ca012aa0128a000060174b0172b0152b0124b0142a0080a0060a00007000060106c,
  0x164a0144a0104a0000600002000060088c0144c012ab0164a0144a0124a0000600040000060300c0080c0144b0124b0162b00c2b0080a0060a00007000060088c0006000c8c0088c006500282c0082c,
  0xcab0144b0124b0162b00c0a0080a0060a0000700006000ac00020000ac0003000c2b0048c0008c000600048c0008c0005000002000060088c012ab0144a0124a0104a0000600120000060088c0144c,
  0x104a000060144b000ac00001000060080c0174b016cb014cb016ab00cab0164a0162b00c0a0080a0060a00007000060048c0144c0164a0144a0104a000060124b000ac00025000ac0004000006016cb,
  0x4000cab0164b0144b0124b00c0a0080a0060a0000700006000ac00001000060082c0172b016cb012cb016ab00cab0164a0162b0122b00c0a0080a0060a00007000060048c0144c012ab0164a0124a,
  0x1000060080c0174b016cb014cb016ab00cab0164a0162b00c0a0080a0060a00007000060048c0144c0164a0144a0104a000060124b000ac00025000ac000e0000ac000c0000ac00020000ac00230,
  0x124b00c0a0080a0060a0000700006000ac00001000060082c0172b016cb012cb016ab00cab0164a0162b0122b00c0a0080a0060a00007000060048c0144c012ab0164a0124a0104a000060144b000ac,
  0x600002000060008c0144c012ab0164a0124a0104a0000600002000060008c0144c0164a0144a0104a0000600002000060008c0144c012ab0164a0144a0124a00006000200004000cab0164b0144b,
  0x86c0130a000060086c000060506c0086c0080c0174b0172b0164a0162b0142b0122b0080a0060a00007000060086c0144c0164a0144a0124a000060004000002000060008c012ab0144a0124a0104a,
  0x8c000600048c0008c000500280c0080c00a2b000060086c0006000c6c0086c0065000002000060086c0144a0124a0104a0000600140000060086c0144c0164a0124a0104a00006008740105500006,
  0x60a00007000060048c0144c014ab0164a0144a0104a000060124b000ac00025000ac0004000006016cb00cab0144b0124b0162b00c0a0080a0060a0000700006000ac00020000ac0003000c2b0048c,
  0x16cb012cb016ab00cab0164a0162b00c0a0080a0060a00007000060048c0144c0164a0124a0104a000060144b000ac00001000060080c0174b016cb014cb016ab00cab0164a0162b0142b00c0a0080a,
  0x144c014ab0164a0144a0104a000060124b000ac00025000ac000e0000ac000c0000ac00020000ac002300004000cab0164b0144b0124b00c0a0080a0060a0000700006000ac00001000060082c0172b,
  0x164a0162b00c0a0080a0060a00007000060048c0144c0164a0124a0104a000060144b000ac00001000060080c0174b016cb014cb016ab00cab0164a0162b0142b00c0a0080a0060a00007000060048c,
  0x144a0104a0000600002000060008c0144c014ab0164a0144a0124a00006000200004000cab0164b0144b0124b00c0a0080a0060a0000700006000ac00001000060082c0172b016cb012cb016ab00cab,
  0x60a00007000060086c0144c0164a0144a0124a000060004000002000060008c014ab0144a0124a0104a0000600002000060008c0144c0164a0124a0104a0000600002000060008c0144c014ab0164a,
  0x60086c0144a0124a0104a0000600120000060086c0144c0164a0144a0104a000060087401055000060086c0150a000060086c000060486c0086c0080c0174b0172b0164a0162b0142b0122b0080a,
  0x284c0104c014ab012ab00a4b00006000b60084a00006000510064a000060005100c2c0144b0142a000060003100c0c0124b0122a000180102a000060003100e2a000060004000040000400004000002,
  0x800048c0008c000300284c0104c00a4b000060106c000800146c0106c008300000100006010ca00eca00caa000060304c0104c014cb012cb00c4b00006000d60000100006010aa00eaa00caa00006,
  0x60106c000800146c0106c00a30001600106c0002000160000060174b0172b0152b014ab012ab0142a0122a0080a0060a00007000060008c000010008c000010104a00e4a0000600c4b0048c0008c,
  0x48c0008c000300106c0002000160000060174b0172b0152b016ab014ab012ab0164b0142a0122a0080a0060a00007000060008c000010008c0004500c4b0048c0008c000800048c0008c0003000a4b,
  0x6c000800046c0006c00050000060144c0164a0104a00e4a0000600020000200002000001004ac000ac000320000600080004ac000ac0003200006002300164b000060008c000010048c0008c00080,
  0xc4b000060106c00080000060146c0106c00830000010000600c6a0104a00e4a000060304c0104c014cb012cb00c4b00006000d600a4a00006000510084a00006000400004000040001400006c00120,
  0x1600106c000200105400835008150174b0172b0152b014cb012cb0142a0122a00e2a00a0a0080a0060a00007000060008c00001000060008c000800048c0008c000300104a00e4a000060304c0104c,
  0x104a00e4a000060174b0172b0152b016cb014cb012cb0164b0142a0122a00a0a0080a0060a00007000060008c000010008c000800048c0008c0003000c4b000060106c00080000060146c0106c00a30,
  0x600020000200002000001004ac000ac000320000600080004ac000ac0003200006002300164b000060008c000010048c0008c000800048c0008c000300106c00020010540104c00835008150166a,
  0x60586c0106c008300064a0000600051000060164b0162a000400004000040000400004000040001400006c001200006c000a00046c0006c000600046c0006c00050000060144c0164a0104a00e4a,
  0x82c008150150a014ea014ca014aa0148a000060172b0152b0122a0060a00007000060586c0106c0000100006008150080c0130a012ea012ca012aa000060172b0152b0128b0144b0122a0060a00007,
  0x144b0122a0060a00007000060008c000500106c0000100006008150080c0130a012ea012ca012aa000060172b0152b0168b0128b0144b0084b0122a0060a00007000060106c00a3000001000060106c,
  0x152b0144b0122a0060a00007000060081400c4a00a4a0084a000060486c0106c000060172b0152b0144b0122a0060a00007000060008c008340082c008150174a014ca014aa000060082c0172b0152b,
  0x122a0060a00007000060106c00040000400008c001000008c0486c0106c000060080c0172b0122a0060a00007000060008c001200008c00814012ea012ca012aa0128a00112000060106c000060172b,
  0x104a00e4a00c4a000060082c0172b0152b0144b0122a0080a0060a00007000060006c000600006c000500084a000060002000001000060106c0082c014ca014aa0148a000060174b0172b0152b0144b,
  0x80a0060a00007000060588c0108c000200148c0588c0108c008300006c00001008150104a00c4a00a4a000060172b0152b0144b0122a0080a0060a00007000060006c00001000060046c0007500815,
  0xa4b0122a0080a0060a00007000060108c00080000060148c0108c00a30000010000600835008150172b0152b00e4a00c4a00a4a0122a0080a0060a00007000060588c0108c0144400e4a00c4a0122a,
  0xa4a000060174b0172b0152b0144b0122a0080a0060a00007000060108c0081400e4a00c4a00a4a000060172b0152b0144b0122a0080a0060a00007000060108c000400172b0152b016ab012ab0144b,
  0x104a00e4a00c4a00006016ab012ab00a4b000060048c0008c000800048c0008c00030000060080c0172b0122a0080a0060a00007000060006c001200006c000200000100006008350081500e4a00c4a,
  0x104a00e4a00c4a00006016ab012ab00a4b000060048c0008c000800048c0008c00230008140106a00e4a00c4a00a4a000060104c0130b0104b000060008c0000100006000950006c010550083500815,
  0x510000600c2c0164b0144b0162a0142a0000600040000400004000040000400006c00020000200008c00100000060006c0104c0130b0104b000060008c0000100006000950006c010550083500815,
  0x128a000060174b0152b0142a0060a00007000060586c0106c0000100006008350082c0150a014ea014ca014aa000060174b0152b0148b0124b0142a0060a00007000060586c0106c008300064a00006,
  0x106c0000100006008350082c0150a014ea014ca014aa000060174b0152b0168b0148b0124b0084b0142a0060a00007000060106c00a3000001000060106c00835008150080c0130a012ea012ca012aa,
  0xc4a00a4a0084a000060506c0106c000060174b0152b0124b0142a0060a00007000060008c00834008150080c0172a012ca012aa000060080c0174b0152b0124b0142a0060a00007000060008c00050,
  0x8c001400008c001000008c0506c0106c000060082c0174b0142a0060a00007000060008c00834014ea014ca014aa0148a00112000060106c000060174b0152b0124b0142a0060a000070000600834,
  0x124b0142a0080a0060a00007000060006c000600006c000500084a000060002000001000060106c0080c012ca012aa0128a000060174b0172b0152b0124b0142a0060a00007000060106c0004000040,
  0x148c0588c0108c008300006c00001008350104a00c4a00a4a000060174b0152b0124b0142a0080a0060a00007000060006c00001000060046c00075008350104a00e4a00c4a000060080c0174b0152b,
  0x80000060148c0108c00a30000010000600835008150174b0152b00e4a00c4a00a4a0142a0080a0060a00007000060588c0108c0124400e4a00c4a0142a0080a0060a00007000060588c0108c00020,
  0x80a0060a00007000060108c0083400e4a00c4a00a4a000060174b0152b0124b0142a0080a0060a00007000060108c000400174b0152b016ab014ab0124b00a4b0142a0080a0060a00007000060108c,
  0x14ab00a4b000060048c0008c000800048c0008c00030000060082c0174b0142a0080a0060a00007000060006c000200000100006008350081500e4a00c4a00a4a000060174b0172b0152b0124b0142a,
  0x14ab00a4b000060048c0008c000800048c0008c00230008140106a00e4a00c4a00a4a000060104c0150b0104b000060008c0000100006000950006c0105500835008150104a00e4a00c4a00006016ab,
  0x2000040000400004000040000400006c001400006c00020000200008c00100000060006c0104c0150b0104b000060008c0000100006000950006c0105500835008150104a00e4a00c4a00006016ab,
  0x64a000060084b0008c00230000450008c000010104a00c4a00a4a0064a000060084b0008c000300006c000800006c000600006c000500000600c2c00c0c0164b0144b0124b0162a0142a0122a00006,
  0x310000600c0c0124b0122a000310102a00006000310064a000060005100e2a00006000200002000040000400006c001400006c001200006c00020000450008c000e00008c000010104a00c4a00a4a,
  0x142a0122a00c0a00a0a0060a00007000060008c000010000600a4b0048c0008c000600048c0008c000300204c0104c0084b000060106c00006000600146c0106c008300000600c2c0144b0142a00006,
  0x8c0002500a4b0048c0008c000600048c0008c000300084b000060106c00006000600146c0106c00a30001600106c0002000120000060008c0104c016ca016aa000060174b0172b0152b0148b0128b,
  0x46c0006c000600046c0006c00030000060164b0162a000200002000120000060008c0104c016ca016aa000060174b0172b0152b0168b0148b0128b0164b0142a0122a00c0a00a0a0060a0000700006,
  0xe2a0080a0060a00007000060588c0108c00074008150172b0152b012ab0168b0148b0128b00a8b0144b0122a0102a00e2a0080a0060a00007000060588c0108c000200148c0588c0108c008300084b,
  0x12ab0168b0148b0128b00a8b0144b00a4b0122a0102a00e2a0080a0060a00007000060108c000600148c0108c00a30008140150a014ea014ca014aa000060172b0152b0168b0148b0128b0122a0102a,
  0x200148c0588c0108c008300144b0006c0002000814014ca014aa000060174b0172b0152b0168b0148b0128b0144b0122a0102a00e2a0080a0060a00007000060108c00074008150172b0152b016ab,
  0x172b0152b0168b0148b0128b0084b0122a0060a00007000060108c000600148c0108c00a30008140150a014ea014ca014aa000060174b0172b0152b0148b0128b0122a0060a00007000060588c0108c,
  0x7000060588c0108c000200148c0588c0108c008300084b0046c0006c000600046c0006c000300000600c2c0164b0144b0162a0142a000060002000020008140150a014ea014ca014aa000060174b,
  0x12ca012aa000060174b0152b0168b0148b0128b0142a0102a00e2a0080a0060a00007000060588c0108c00074008350174b0152b014ab0168b0148b0128b00a8b0124b0142a0102a00e2a0080a0060a,
  0x60a00007000060108c00074008350174b0152b016ab014ab0168b0148b0128b00a8b0124b00a4b0142a0102a00e2a0080a0060a00007000060108c000600148c0108c00a30008140080c0130a012ea,
  0x148b0128b0142a0060a00007000060588c0108c000200148c0588c0108c008300124b0006c00020008140080c012ca012aa000060174b0172b0152b0168b0148b0128b0124b0142a0102a00e2a0080a,
  0x80c0130a012ea012ca012aa000060174b0172b0152b0168b0148b0128b0084b0142a0060a00007000060108c000600148c0108c00a30008140080c0130a012ea012ca012aa000060174b0172b0152b,
  0x600835008150174b0172b0152b0142a0122a00c0a00a0a0080a0060a00007000060006c000800006c000500000600c2c00c0c0164b0144b0124b0162a0142a0122a0000600020000200002000814,
  0x174b0172b0164a0162b0142b0122b00007000060144c0164a0144a0124a0104a000060082500e4a00006000200002000040000400006c001400006c001200006c000650006c001000082c0080c0130a,
  0x200002000020000400004000040000200080c
]
set_option maxHeartbeats 0 in
private lemma start0 : (orbits3).map (fun o => mkBase 3 o.1 o.2) = [s10] := by decide +kernel
private def s11 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 809451279 264290544 28086 58902408630 0 0 0 0 0 0 []
private def w11 : List Nat := [
  0x650202c000000142c0202c00410000650202c0082c000000242c0082c0000000c2c0202c002100200c0080c000000240c0080c0000000c0c0200c000100100a00e0a00c0a00a0a00006
]
private def s12 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265273848 808467975 28086 58902408630 0 0 0 0 0 0 []
private def w12 : List Nat := [
  0x40000650180c0080c0006500a8b0180c0080c0002001c0c0080c0000000c0c0180c0080c00650000650180c000000040c0180c000000040c0180c004500100a00e0a00c0a00a0a00006
]
private def s13 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265144824 808596999 28086 58902408630 0 0 0 0 0 0 []
private def w13 : List Nat := [
  0x450122b0200c000000140c0200c00a10000450200c0080c000000240c0080c0000000c0c0200c0080c00810000450128b0080c0000001c0c00c0c0080c006100100a00e0a00c0a00a0a00006
]
private def s14 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265148920 808592903 28086 58902408630 0 0 0 0 0 0 []
private def w14 : List Nat := [
  0x450122b0200c000000140c0200c00a10000450200c0080c000000240c0080c0000000c0c0200c0080c00810000450128b0080c0000001c0c00c0c0080c006100100a00e0a00c0a00a0a00006
]
private def s15 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265148668 808593155 28086 58902408630 0 0 0 0 0 0 []
private def w15 : List Nat := [
  0x650200c000000140c0200c00a10000650200c0080c000000240c0080c0000000c0c0200c0080c008100100a00e0a00c0a00a0a00006
]
private def s16 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265084156 808657667 28086 58902408630 0 0 0 0 0 0 []
private def w16 : List Nat := [
  0x450202c000000142c0202c00810000450082c0000001c2c00c2c0082c006100080c0000001c0c00c0c0080c004100100a00e0a00c0a00a0a00006
]
private def s17 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265092348 808649475 28086 58902408630 0 0 0 0 0 0 []
private def w17 : List Nat := [
  0x450128b0124b0080c0000001c0c00c0c0080c004100100a00e0a00c0a00a0a0000700006
]
private def s18 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265092474 808649349 28086 58902408630 0 0 0 0 0 0 []
private def w18 : List Nat := [
  0x450122b0200c000000140c0200c00810000450128b0124b0080c0000001c0c00c0c0080c006100100a00e0a00c0a00a0a0000700006
]
private def s19 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265148922 808592901 28086 58902408630 0 0 0 0 0 0 []
private def w19 : List Nat := [
  0x450124b0200c0080c000000240c0080c0000000c0c0200c00810000450128b0124b0080c0000001c0c00c0c0080c006100100a00e0a00c0a00a0a0000700006
]
private def s20 : State := State.mk 5 79247510050900110683939033586 11151733894906779683522195343499297877499917 265148921 808592902 28086 58902408630 0 0 0 0 0 0 []
private def w20 : List Nat := [
  0x450200c0080c000000240c0080c0000000c0c0200c0080c00810000450128b0080c0000001c0c00c0c0080c006100100a00e0a00c0a00a0a0000700006
]
set_option maxHeartbeats 0 in
private lemma start1 : (orbits5).map (fun o => mkBase 5 o.1 o.2) = [s11, s12, s13, s14, s15, s16, s17, s18, s19, s20] := by decide +kernel
private def s21 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16915563504 51803913231 224694 58902408630 0 0 0 0 0 0 []
private def w21 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s22 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932340720 51787136015 224694 58902408630 0 0 0 0 0 0 []
private def w22 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s23 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965895152 51753581583 224694 58902408630 0 0 0 0 0 0 []
private def w23 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s24 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932082672 51787394063 224694 58902408630 0 0 0 0 0 0 []
private def w24 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s25 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965379056 51754097679 224694 58902408630 0 0 0 0 0 0 []
private def w25 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s26 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965121008 51754355727 224694 58902408630 0 0 0 0 0 0 []
private def w26 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s27 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932348912 51787127823 224694 58902408630 0 0 0 0 0 0 []
private def w27 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s28 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965911536 51753565199 224694 58902408630 0 0 0 0 0 0 []
private def w28 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s29 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395440 51754081295 224694 58902408630 0 0 0 0 0 0 []
private def w29 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s30 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965944304 51753532431 224694 58902408630 0 0 0 0 0 0 []
private def w30 : List Nat := [
  0x825000060120a0100a00e0a00c0a0000700006
]
private def s31 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932344816 51787131919 224694 58902408630 0 0 0 0 0 0 []
private def w31 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s32 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965899248 51753577487 224694 58902408630 0 0 0 0 0 0 []
private def w32 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s33 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383152 51754093583 224694 58902408630 0 0 0 0 0 0 []
private def w33 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s34 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915632 51753561103 224694 58902408630 0 0 0 0 0 0 []
private def w34 : List Nat := [
  0x825000060120a0100a00e0a00c0a0000700006
]
private def s35 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907440 51753569295 224694 58902408630 0 0 0 0 0 0 []
private def w35 : List Nat := [
  0x825000060120a0100a00e0a00c0a0000700006
]
private def s36 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8457781752 60261694983 224694 58902408630 0 0 0 0 0 0 []
private def w36 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s37 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474558968 60244917767 224694 58902408630 0 0 0 0 0 0 []
private def w37 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s38 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474567160 60244909575 224694 58902408630 0 0 0 0 0 0 []
private def w38 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s39 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474563064 60244913671 224694 58902408630 0 0 0 0 0 0 []
private def w39 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s40 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965378930 51754097805 224694 58902408630 0 0 0 0 0 0 []
private def w40 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s41 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474559480 60244917255 224694 58902408630 0 0 0 0 0 0 []
private def w41 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s42 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395314 51754081421 224694 58902408630 0 0 0 0 0 0 []
private def w42 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s43 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383026 51754093709 224694 58902408630 0 0 0 0 0 0 []
private def w43 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s44 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932348786 51787127949 224694 58902408630 0 0 0 0 0 0 []
private def w44 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s45 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965911284 51753565451 224694 58902408630 0 0 0 0 0 0 []
private def w45 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s46 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932090738 51787385997 224694 58902408630 0 0 0 0 0 0 []
private def w46 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s47 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395188 51754081547 224694 58902408630 0 0 0 0 0 0 []
private def w47 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s48 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965379060 51754097675 224694 58902408630 0 0 0 0 0 0 []
private def w48 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s49 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965943800 51753532935 224694 58902408630 0 0 0 0 0 0 []
private def w49 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s50 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932352882 51787123853 224694 58902408630 0 0 0 0 0 0 []
private def w50 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s51 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915380 51753561355 224694 58902408630 0 0 0 0 0 0 []
private def w51 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s52 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474567034 60244909701 224694 58902408630 0 0 0 0 0 0 []
private def w52 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s53 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969573360 51749903375 224694 58902408630 0 0 0 0 0 0 []
private def w53 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s54 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932364918 51787111817 224694 58902408630 0 0 0 0 0 0 []
private def w54 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s55 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965943548 51753533187 224694 58902408630 0 0 0 0 0 0 []
private def w55 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s56 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589744 51749886991 224694 58902408630 0 0 0 0 0 0 []
private def w56 : List Nat := [
  0x45000060120a0100a00e0a00c0a0000700006
]
private def s57 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577456 51749899279 224694 58902408630 0 0 0 0 0 0 []
private def w57 : List Nat := [
  0x45000060120a0100a00e0a00c0a0000700006
]
private def s58 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965378934 51754097801 224694 58902408630 0 0 0 0 0 0 []
private def w58 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s59 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8476660216 60242816519 224694 58902408630 0 0 0 0 0 0 []
private def w59 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s60 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589618 51749887117 224694 58902408630 0 0 0 0 0 0 []
private def w60 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s61 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577330 51749899405 224694 58902408630 0 0 0 0 0 0 []
private def w61 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s62 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589492 51749887243 224694 58902408630 0 0 0 0 0 0 []
private def w62 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s63 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907314 51753569421 224694 58902408630 0 0 0 0 0 0 []
private def w63 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s64 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932348916 51787127819 224694 58902408630 0 0 0 0 0 0 []
private def w64 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s65 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965911544 51753565191 224694 58902408630 0 0 0 0 0 0 []
private def w65 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s66 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395448 51754081287 224694 58902408630 0 0 0 0 0 0 []
private def w66 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s67 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932344818 51787131917 224694 58902408630 0 0 0 0 0 0 []
private def w67 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s68 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965899252 51753577483 224694 58902408630 0 0 0 0 0 0 []
private def w68 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s69 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383156 51754093579 224694 58902408630 0 0 0 0 0 0 []
private def w69 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s70 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915640 51753561095 224694 58902408630 0 0 0 0 0 0 []
private def w70 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s71 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907444 51753569291 224694 58902408630 0 0 0 0 0 0 []
private def w71 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s72 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474567164 60244909571 224694 58902408630 0 0 0 0 0 0 []
private def w72 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s73 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8474563066 60244913669 224694 58902408630 0 0 0 0 0 0 []
private def w73 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s74 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395322 51754081413 224694 58902408630 0 0 0 0 0 0 []
private def w74 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s75 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383030 51754093705 224694 58902408630 0 0 0 0 0 0 []
private def w75 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s76 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965395196 51754081539 224694 58902408630 0 0 0 0 0 0 []
private def w76 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s77 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932352886 51787123849 224694 58902408630 0 0 0 0 0 0 []
private def w77 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s78 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915388 51753561347 224694 58902408630 0 0 0 0 0 0 []
private def w78 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s79 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932349810 51787126925 224694 58902408630 0 0 0 0 0 0 []
private def w79 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s80 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969573364 51749903371 224694 58902408630 0 0 0 0 0 0 []
private def w80 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s81 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932365942 51787110793 224694 58902408630 0 0 0 0 0 0 []
private def w81 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s82 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589752 51749886983 224694 58902408630 0 0 0 0 0 0 []
private def w82 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s83 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577460 51749899275 224694 58902408630 0 0 0 0 0 0 []
private def w83 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s84 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8476660218 60242816517 224694 58902408630 0 0 0 0 0 0 []
private def w84 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s85 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965396338 51754080397 224694 58902408630 0 0 0 0 0 0 []
private def w85 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s86 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589626 51749887109 224694 58902408630 0 0 0 0 0 0 []
private def w86 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s87 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577334 51749899401 224694 58902408630 0 0 0 0 0 0 []
private def w87 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s88 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965396212 51754080523 224694 58902408630 0 0 0 0 0 0 []
private def w88 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s89 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969589500 51749887235 224694 58902408630 0 0 0 0 0 0 []
private def w89 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s90 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965944572 51753532163 224694 58902408630 0 0 0 0 0 0 []
private def w90 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s91 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965912308 51753564427 224694 58902408630 0 0 0 0 0 0 []
private def w91 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s92 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965944824 51753531911 224694 58902408630 0 0 0 0 0 0 []
private def w92 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s93 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969512818 51749963917 224694 58902408630 0 0 0 0 0 0 []
private def w93 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s94 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965384050 51754092685 224694 58902408630 0 0 0 0 0 0 []
private def w94 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s95 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969579378 51749897357 224694 58902408630 0 0 0 0 0 0 []
private def w95 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s96 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907318 51753569417 224694 58902408630 0 0 0 0 0 0 []
private def w96 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s97 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965916404 51753560331 224694 58902408630 0 0 0 0 0 0 []
private def w97 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s98 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932344822 51787131913 224694 58902408630 0 0 0 0 0 0 []
private def w98 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s99 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965899260 51753577475 224694 58902408630 0 0 0 0 0 0 []
private def w99 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s100 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383164 51754093571 224694 58902408630 0 0 0 0 0 0 []
private def w100 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s101 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907452 51753569283 224694 58902408630 0 0 0 0 0 0 []
private def w101 : List Nat := [
  0x200006
]
private def s102 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577468 51749899267 224694 58902408630 0 0 0 0 0 0 []
private def w102 : List Nat := [
  0x200006
]
private def s103 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965946620 51753530115 224694 58902408630 0 0 0 0 0 0 []
private def w103 : List Nat := [
  0x200006
]
private def s104 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16936220530 51783256205 224694 58902408630 0 0 0 0 0 0 []
private def w104 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s105 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969524980 51749951755 224694 58902408630 0 0 0 0 0 0 []
private def w105 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s106 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969266932 51750209803 224694 58902408630 0 0 0 0 0 0 []
private def w106 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s107 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969557496 51749919239 224694 58902408630 0 0 0 0 0 0 []
private def w107 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s108 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969529076 51749947659 224694 58902408630 0 0 0 0 0 0 []
private def w108 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s109 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 8476636026 60242840709 224694 58902408630 0 0 0 0 0 0 []
private def w109 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s110 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969528950 51749947785 224694 58902408630 0 0 0 0 0 0 []
private def w110 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s111 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969557244 51749919491 224694 58902408630 0 0 0 0 0 0 []
private def w111 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s112 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969512822 51749963913 224694 58902408630 0 0 0 0 0 0 []
private def w112 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s113 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965916412 51753560323 224694 58902408630 0 0 0 0 0 0 []
private def w113 : List Nat := [
  0x200006
]
private def s114 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969529084 51749947651 224694 58902408630 0 0 0 0 0 0 []
private def w114 : List Nat := [
  0x200006
]
private def s115 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969591548 51749885187 224694 58902408630 0 0 0 0 0 0 []
private def w115 : List Nat := [
  0x200006
]
private def s116 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969559292 51749917443 224694 58902408630 0 0 0 0 0 0 []
private def w116 : List Nat := [
  0x200006
]
private def s117 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969530998 51749945737 224694 58902408630 0 0 0 0 0 0 []
private def w117 : List Nat := [
  0x200006
]
private def s118 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16977558780 51741917955 224694 58902408630 0 0 0 0 0 0 []
private def w118 : List Nat := [
  0x200006
]
private def s119 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965899250 51753577485 224694 58902408630 0 0 0 0 0 0 []
private def w119 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s120 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915634 51753561101 224694 58902408630 0 0 0 0 0 0 []
private def w120 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s121 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915382 51753561353 224694 58902408630 0 0 0 0 0 0 []
private def w121 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s122 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915642 51753561093 224694 58902408630 0 0 0 0 0 0 []
private def w122 : List Nat := [
  0x200006
]
private def s123 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965384054 51754092681 224694 58902408630 0 0 0 0 0 0 []
private def w123 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s124 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969591674 51749885061 224694 58902408630 0 0 0 0 0 0 []
private def w124 : List Nat := [
  0x200006
]
private def s125 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969579382 51749897353 224694 58902408630 0 0 0 0 0 0 []
private def w125 : List Nat := [
  0x200006
]
private def s126 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965908342 51753568393 224694 58902408630 0 0 0 0 0 0 []
private def w126 : List Nat := [
  0x200006
]
private def s127 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965916406 51753560329 224694 58902408630 0 0 0 0 0 0 []
private def w127 : List Nat := [
  0x200006
]
private def s128 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383154 51754093581 224694 58902408630 0 0 0 0 0 0 []
private def w128 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s129 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383158 51754093577 224694 58902408630 0 0 0 0 0 0 []
private def w129 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s130 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969577462 51749899273 224694 58902408630 0 0 0 0 0 0 []
private def w130 : List Nat := [
  0x200006
]
private def s131 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969529078 51749947657 224694 58902408630 0 0 0 0 0 0 []
private def w131 : List Nat := [
  0x200006
]
private def s132 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915638 51753561097 224694 58902408630 0 0 0 0 0 0 []
private def w132 : List Nat := [
  0x200006
]
private def s133 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16932344817 51787131918 224694 58902408630 0 0 0 0 0 0 []
private def w133 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s134 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965899249 51753577486 224694 58902408630 0 0 0 0 0 0 []
private def w134 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s135 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965383153 51754093582 224694 58902408630 0 0 0 0 0 0 []
private def w135 : List Nat := [
  0x450120a0100a00e0a00c0a00006
]
private def s136 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915633 51753561102 224694 58902408630 0 0 0 0 0 0 []
private def w136 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s137 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907441 51753569294 224694 58902408630 0 0 0 0 0 0 []
private def w137 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s138 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915381 51753561354 224694 58902408630 0 0 0 0 0 0 []
private def w138 : List Nat := [
  0x450120a0100a00e0a00c0a0000700006
]
private def s139 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965915641 51753561094 224694 58902408630 0 0 0 0 0 0 []
private def w139 : List Nat := [
  0x200006
]
private def s140 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907445 51753569290 224694 58902408630 0 0 0 0 0 0 []
private def w140 : List Nat := [
  0x200006
]
private def s141 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965916405 51753560330 224694 58902408630 0 0 0 0 0 0 []
private def w141 : List Nat := [
  0x200006
]
private def s142 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16969529077 51749947658 224694 58902408630 0 0 0 0 0 0 []
private def w142 : List Nat := [
  0x200006
]
private def s143 : State := State.mk 6 324597801168496082363637947192290 11151733894906779683522211484684036910325789 16965907443 51753569292 224694 58902408630 0 0 0 0 0 0 []
private def w143 : List Nat := [
  0x200006
]
set_option maxHeartbeats 0 in
private lemma start2 : (orbits6).map (fun o => mkBase 6 o.1 o.2) = [s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130, s131, s132, s133, s134, s135, s136, s137, s138, s139, s140, s141, s142, s143] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkOrbits 3 (orbits3) certs = true := by
  have h0 : chkP s0 5636 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 2609 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2617 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 3792 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3095 w4 [s0, s1, s2, s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩⟩⟩)
  have h5 : chkP s5 3440 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 3670 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 4198 w7 [s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩)
  have h8 : chkP s8 3547 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 4585 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 2952 w10 [s4, s5, s7, s8, s9] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩⟩⟩⟩⟩)
  apply exists_orbits 3
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩

set_option maxHeartbeats 0 in
private lemma out1 : ∃ certs : List PackedStream, checkOrbits 5 (orbits5) certs = true := by
  have h11 : chkP s11 32 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  have h12 : chkP s12 30 w12 [] = true := by decide +kernel
  have r12 : CanRefute s12 := chkP_sound h12 (List.forall_mem_nil _)
  have h13 : chkP s13 32 w13 [] = true := by decide +kernel
  have r13 : CanRefute s13 := chkP_sound h13 (List.forall_mem_nil _)
  have h14 : chkP s14 32 w14 [] = true := by decide +kernel
  have r14 : CanRefute s14 := chkP_sound h14 (List.forall_mem_nil _)
  have h15 : chkP s15 23 w15 [] = true := by decide +kernel
  have r15 : CanRefute s15 := chkP_sound h15 (List.forall_mem_nil _)
  have h16 : chkP s16 26 w16 [] = true := by decide +kernel
  have r16 : CanRefute s16 := chkP_sound h16 (List.forall_mem_nil _)
  have h17 : chkP s17 16 w17 [] = true := by decide +kernel
  have r17 : CanRefute s17 := chkP_sound h17 (List.forall_mem_nil _)
  have h18 : chkP s18 23 w18 [] = true := by decide +kernel
  have r18 : CanRefute s18 := chkP_sound h18 (List.forall_mem_nil _)
  have h19 : chkP s19 27 w19 [] = true := by decide +kernel
  have r19 : CanRefute s19 := chkP_sound h19 (List.forall_mem_nil _)
  have h20 : chkP s20 26 w20 [] = true := by decide +kernel
  have r20 : CanRefute s20 := chkP_sound h20 (List.forall_mem_nil _)
  apply exists_orbits 5
  rw [start1]
  exact List.forall_mem_cons.mpr ⟨r11, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r14, List.forall_mem_cons.mpr ⟨r15, List.forall_mem_cons.mpr ⟨r16, List.forall_mem_cons.mpr ⟨r17, List.forall_mem_cons.mpr ⟨r18, List.forall_mem_cons.mpr ⟨r19, List.forall_mem_cons.mpr ⟨r20, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
private lemma out2 : ∃ certs : List PackedStream, checkOrbits 6 (orbits6) certs = true := by
  have h21 : chkP s21 6 w21 [] = true := by decide +kernel
  have r21 : CanRefute s21 := chkP_sound h21 (List.forall_mem_nil _)
  have h22 : chkP s22 6 w22 [] = true := by decide +kernel
  have r22 : CanRefute s22 := chkP_sound h22 (List.forall_mem_nil _)
  have h23 : chkP s23 6 w23 [] = true := by decide +kernel
  have r23 : CanRefute s23 := chkP_sound h23 (List.forall_mem_nil _)
  have h24 : chkP s24 6 w24 [] = true := by decide +kernel
  have r24 : CanRefute s24 := chkP_sound h24 (List.forall_mem_nil _)
  have h25 : chkP s25 6 w25 [] = true := by decide +kernel
  have r25 : CanRefute s25 := chkP_sound h25 (List.forall_mem_nil _)
  have h26 : chkP s26 6 w26 [] = true := by decide +kernel
  have r26 : CanRefute s26 := chkP_sound h26 (List.forall_mem_nil _)
  have h27 : chkP s27 6 w27 [] = true := by decide +kernel
  have r27 : CanRefute s27 := chkP_sound h27 (List.forall_mem_nil _)
  have h28 : chkP s28 6 w28 [] = true := by decide +kernel
  have r28 : CanRefute s28 := chkP_sound h28 (List.forall_mem_nil _)
  have h29 : chkP s29 6 w29 [] = true := by decide +kernel
  have r29 : CanRefute s29 := chkP_sound h29 (List.forall_mem_nil _)
  have h30 : chkP s30 8 w30 [] = true := by decide +kernel
  have r30 : CanRefute s30 := chkP_sound h30 (List.forall_mem_nil _)
  have h31 : chkP s31 6 w31 [] = true := by decide +kernel
  have r31 : CanRefute s31 := chkP_sound h31 (List.forall_mem_nil _)
  have h32 : chkP s32 6 w32 [] = true := by decide +kernel
  have r32 : CanRefute s32 := chkP_sound h32 (List.forall_mem_nil _)
  have h33 : chkP s33 6 w33 [] = true := by decide +kernel
  have r33 : CanRefute s33 := chkP_sound h33 (List.forall_mem_nil _)
  have h34 : chkP s34 8 w34 [] = true := by decide +kernel
  have r34 : CanRefute s34 := chkP_sound h34 (List.forall_mem_nil _)
  have h35 : chkP s35 8 w35 [] = true := by decide +kernel
  have r35 : CanRefute s35 := chkP_sound h35 (List.forall_mem_nil _)
  have h36 : chkP s36 6 w36 [] = true := by decide +kernel
  have r36 : CanRefute s36 := chkP_sound h36 (List.forall_mem_nil _)
  have h37 : chkP s37 6 w37 [] = true := by decide +kernel
  have r37 : CanRefute s37 := chkP_sound h37 (List.forall_mem_nil _)
  have h38 : chkP s38 6 w38 [] = true := by decide +kernel
  have r38 : CanRefute s38 := chkP_sound h38 (List.forall_mem_nil _)
  have h39 : chkP s39 6 w39 [] = true := by decide +kernel
  have r39 : CanRefute s39 := chkP_sound h39 (List.forall_mem_nil _)
  have h40 : chkP s40 6 w40 [] = true := by decide +kernel
  have r40 : CanRefute s40 := chkP_sound h40 (List.forall_mem_nil _)
  have h41 : chkP s41 6 w41 [] = true := by decide +kernel
  have r41 : CanRefute s41 := chkP_sound h41 (List.forall_mem_nil _)
  have h42 : chkP s42 6 w42 [] = true := by decide +kernel
  have r42 : CanRefute s42 := chkP_sound h42 (List.forall_mem_nil _)
  have h43 : chkP s43 6 w43 [] = true := by decide +kernel
  have r43 : CanRefute s43 := chkP_sound h43 (List.forall_mem_nil _)
  have h44 : chkP s44 6 w44 [] = true := by decide +kernel
  have r44 : CanRefute s44 := chkP_sound h44 (List.forall_mem_nil _)
  have h45 : chkP s45 6 w45 [] = true := by decide +kernel
  have r45 : CanRefute s45 := chkP_sound h45 (List.forall_mem_nil _)
  have h46 : chkP s46 6 w46 [] = true := by decide +kernel
  have r46 : CanRefute s46 := chkP_sound h46 (List.forall_mem_nil _)
  have h47 : chkP s47 6 w47 [] = true := by decide +kernel
  have r47 : CanRefute s47 := chkP_sound h47 (List.forall_mem_nil _)
  have h48 : chkP s48 6 w48 [] = true := by decide +kernel
  have r48 : CanRefute s48 := chkP_sound h48 (List.forall_mem_nil _)
  have h49 : chkP s49 6 w49 [] = true := by decide +kernel
  have r49 : CanRefute s49 := chkP_sound h49 (List.forall_mem_nil _)
  have h50 : chkP s50 6 w50 [] = true := by decide +kernel
  have r50 : CanRefute s50 := chkP_sound h50 (List.forall_mem_nil _)
  have h51 : chkP s51 6 w51 [] = true := by decide +kernel
  have r51 : CanRefute s51 := chkP_sound h51 (List.forall_mem_nil _)
  have h52 : chkP s52 6 w52 [] = true := by decide +kernel
  have r52 : CanRefute s52 := chkP_sound h52 (List.forall_mem_nil _)
  have h53 : chkP s53 6 w53 [] = true := by decide +kernel
  have r53 : CanRefute s53 := chkP_sound h53 (List.forall_mem_nil _)
  have h54 : chkP s54 6 w54 [] = true := by decide +kernel
  have r54 : CanRefute s54 := chkP_sound h54 (List.forall_mem_nil _)
  have h55 : chkP s55 7 w55 [] = true := by decide +kernel
  have r55 : CanRefute s55 := chkP_sound h55 (List.forall_mem_nil _)
  have h56 : chkP s56 8 w56 [] = true := by decide +kernel
  have r56 : CanRefute s56 := chkP_sound h56 (List.forall_mem_nil _)
  have h57 : chkP s57 8 w57 [] = true := by decide +kernel
  have r57 : CanRefute s57 := chkP_sound h57 (List.forall_mem_nil _)
  have h58 : chkP s58 6 w58 [] = true := by decide +kernel
  have r58 : CanRefute s58 := chkP_sound h58 (List.forall_mem_nil _)
  have h59 : chkP s59 6 w59 [] = true := by decide +kernel
  have r59 : CanRefute s59 := chkP_sound h59 (List.forall_mem_nil _)
  have h60 : chkP s60 6 w60 [] = true := by decide +kernel
  have r60 : CanRefute s60 := chkP_sound h60 (List.forall_mem_nil _)
  have h61 : chkP s61 6 w61 [] = true := by decide +kernel
  have r61 : CanRefute s61 := chkP_sound h61 (List.forall_mem_nil _)
  have h62 : chkP s62 6 w62 [] = true := by decide +kernel
  have r62 : CanRefute s62 := chkP_sound h62 (List.forall_mem_nil _)
  have h63 : chkP s63 6 w63 [] = true := by decide +kernel
  have r63 : CanRefute s63 := chkP_sound h63 (List.forall_mem_nil _)
  have h64 : chkP s64 6 w64 [] = true := by decide +kernel
  have r64 : CanRefute s64 := chkP_sound h64 (List.forall_mem_nil _)
  have h65 : chkP s65 6 w65 [] = true := by decide +kernel
  have r65 : CanRefute s65 := chkP_sound h65 (List.forall_mem_nil _)
  have h66 : chkP s66 6 w66 [] = true := by decide +kernel
  have r66 : CanRefute s66 := chkP_sound h66 (List.forall_mem_nil _)
  have h67 : chkP s67 6 w67 [] = true := by decide +kernel
  have r67 : CanRefute s67 := chkP_sound h67 (List.forall_mem_nil _)
  have h68 : chkP s68 6 w68 [] = true := by decide +kernel
  have r68 : CanRefute s68 := chkP_sound h68 (List.forall_mem_nil _)
  have h69 : chkP s69 6 w69 [] = true := by decide +kernel
  have r69 : CanRefute s69 := chkP_sound h69 (List.forall_mem_nil _)
  have h70 : chkP s70 7 w70 [] = true := by decide +kernel
  have r70 : CanRefute s70 := chkP_sound h70 (List.forall_mem_nil _)
  have h71 : chkP s71 7 w71 [] = true := by decide +kernel
  have r71 : CanRefute s71 := chkP_sound h71 (List.forall_mem_nil _)
  have h72 : chkP s72 6 w72 [] = true := by decide +kernel
  have r72 : CanRefute s72 := chkP_sound h72 (List.forall_mem_nil _)
  have h73 : chkP s73 6 w73 [] = true := by decide +kernel
  have r73 : CanRefute s73 := chkP_sound h73 (List.forall_mem_nil _)
  have h74 : chkP s74 6 w74 [] = true := by decide +kernel
  have r74 : CanRefute s74 := chkP_sound h74 (List.forall_mem_nil _)
  have h75 : chkP s75 6 w75 [] = true := by decide +kernel
  have r75 : CanRefute s75 := chkP_sound h75 (List.forall_mem_nil _)
  have h76 : chkP s76 6 w76 [] = true := by decide +kernel
  have r76 : CanRefute s76 := chkP_sound h76 (List.forall_mem_nil _)
  have h77 : chkP s77 6 w77 [] = true := by decide +kernel
  have r77 : CanRefute s77 := chkP_sound h77 (List.forall_mem_nil _)
  have h78 : chkP s78 7 w78 [] = true := by decide +kernel
  have r78 : CanRefute s78 := chkP_sound h78 (List.forall_mem_nil _)
  have h79 : chkP s79 6 w79 [] = true := by decide +kernel
  have r79 : CanRefute s79 := chkP_sound h79 (List.forall_mem_nil _)
  have h80 : chkP s80 6 w80 [] = true := by decide +kernel
  have r80 : CanRefute s80 := chkP_sound h80 (List.forall_mem_nil _)
  have h81 : chkP s81 6 w81 [] = true := by decide +kernel
  have r81 : CanRefute s81 := chkP_sound h81 (List.forall_mem_nil _)
  have h82 : chkP s82 7 w82 [] = true := by decide +kernel
  have r82 : CanRefute s82 := chkP_sound h82 (List.forall_mem_nil _)
  have h83 : chkP s83 7 w83 [] = true := by decide +kernel
  have r83 : CanRefute s83 := chkP_sound h83 (List.forall_mem_nil _)
  have h84 : chkP s84 6 w84 [] = true := by decide +kernel
  have r84 : CanRefute s84 := chkP_sound h84 (List.forall_mem_nil _)
  have h85 : chkP s85 6 w85 [] = true := by decide +kernel
  have r85 : CanRefute s85 := chkP_sound h85 (List.forall_mem_nil _)
  have h86 : chkP s86 7 w86 [] = true := by decide +kernel
  have r86 : CanRefute s86 := chkP_sound h86 (List.forall_mem_nil _)
  have h87 : chkP s87 7 w87 [] = true := by decide +kernel
  have r87 : CanRefute s87 := chkP_sound h87 (List.forall_mem_nil _)
  have h88 : chkP s88 6 w88 [] = true := by decide +kernel
  have r88 : CanRefute s88 := chkP_sound h88 (List.forall_mem_nil _)
  have h89 : chkP s89 7 w89 [] = true := by decide +kernel
  have r89 : CanRefute s89 := chkP_sound h89 (List.forall_mem_nil _)
  have h90 : chkP s90 7 w90 [] = true := by decide +kernel
  have r90 : CanRefute s90 := chkP_sound h90 (List.forall_mem_nil _)
  have h91 : chkP s91 6 w91 [] = true := by decide +kernel
  have r91 : CanRefute s91 := chkP_sound h91 (List.forall_mem_nil _)
  have h92 : chkP s92 7 w92 [] = true := by decide +kernel
  have r92 : CanRefute s92 := chkP_sound h92 (List.forall_mem_nil _)
  have h93 : chkP s93 6 w93 [] = true := by decide +kernel
  have r93 : CanRefute s93 := chkP_sound h93 (List.forall_mem_nil _)
  have h94 : chkP s94 6 w94 [] = true := by decide +kernel
  have r94 : CanRefute s94 := chkP_sound h94 (List.forall_mem_nil _)
  have h95 : chkP s95 7 w95 [] = true := by decide +kernel
  have r95 : CanRefute s95 := chkP_sound h95 (List.forall_mem_nil _)
  have h96 : chkP s96 7 w96 [] = true := by decide +kernel
  have r96 : CanRefute s96 := chkP_sound h96 (List.forall_mem_nil _)
  have h97 : chkP s97 7 w97 [] = true := by decide +kernel
  have r97 : CanRefute s97 := chkP_sound h97 (List.forall_mem_nil _)
  have h98 : chkP s98 6 w98 [] = true := by decide +kernel
  have r98 : CanRefute s98 := chkP_sound h98 (List.forall_mem_nil _)
  have h99 : chkP s99 7 w99 [] = true := by decide +kernel
  have r99 : CanRefute s99 := chkP_sound h99 (List.forall_mem_nil _)
  have h100 : chkP s100 7 w100 [] = true := by decide +kernel
  have r100 : CanRefute s100 := chkP_sound h100 (List.forall_mem_nil _)
  have h101 : chkP s101 2 w101 [] = true := by decide +kernel
  have r101 : CanRefute s101 := chkP_sound h101 (List.forall_mem_nil _)
  have h102 : chkP s102 2 w102 [] = true := by decide +kernel
  have r102 : CanRefute s102 := chkP_sound h102 (List.forall_mem_nil _)
  have h103 : chkP s103 2 w103 [] = true := by decide +kernel
  have r103 : CanRefute s103 := chkP_sound h103 (List.forall_mem_nil _)
  have h104 : chkP s104 6 w104 [] = true := by decide +kernel
  have r104 : CanRefute s104 := chkP_sound h104 (List.forall_mem_nil _)
  have h105 : chkP s105 6 w105 [] = true := by decide +kernel
  have r105 : CanRefute s105 := chkP_sound h105 (List.forall_mem_nil _)
  have h106 : chkP s106 6 w106 [] = true := by decide +kernel
  have r106 : CanRefute s106 := chkP_sound h106 (List.forall_mem_nil _)
  have h107 : chkP s107 7 w107 [] = true := by decide +kernel
  have r107 : CanRefute s107 := chkP_sound h107 (List.forall_mem_nil _)
  have h108 : chkP s108 7 w108 [] = true := by decide +kernel
  have r108 : CanRefute s108 := chkP_sound h108 (List.forall_mem_nil _)
  have h109 : chkP s109 6 w109 [] = true := by decide +kernel
  have r109 : CanRefute s109 := chkP_sound h109 (List.forall_mem_nil _)
  have h110 : chkP s110 7 w110 [] = true := by decide +kernel
  have r110 : CanRefute s110 := chkP_sound h110 (List.forall_mem_nil _)
  have h111 : chkP s111 7 w111 [] = true := by decide +kernel
  have r111 : CanRefute s111 := chkP_sound h111 (List.forall_mem_nil _)
  have h112 : chkP s112 7 w112 [] = true := by decide +kernel
  have r112 : CanRefute s112 := chkP_sound h112 (List.forall_mem_nil _)
  have h113 : chkP s113 2 w113 [] = true := by decide +kernel
  have r113 : CanRefute s113 := chkP_sound h113 (List.forall_mem_nil _)
  have h114 : chkP s114 2 w114 [] = true := by decide +kernel
  have r114 : CanRefute s114 := chkP_sound h114 (List.forall_mem_nil _)
  have h115 : chkP s115 2 w115 [] = true := by decide +kernel
  have r115 : CanRefute s115 := chkP_sound h115 (List.forall_mem_nil _)
  have h116 : chkP s116 2 w116 [] = true := by decide +kernel
  have r116 : CanRefute s116 := chkP_sound h116 (List.forall_mem_nil _)
  have h117 : chkP s117 2 w117 [] = true := by decide +kernel
  have r117 : CanRefute s117 := chkP_sound h117 (List.forall_mem_nil _)
  have h118 : chkP s118 2 w118 [] = true := by decide +kernel
  have r118 : CanRefute s118 := chkP_sound h118 (List.forall_mem_nil _)
  have h119 : chkP s119 6 w119 [] = true := by decide +kernel
  have r119 : CanRefute s119 := chkP_sound h119 (List.forall_mem_nil _)
  have h120 : chkP s120 7 w120 [] = true := by decide +kernel
  have r120 : CanRefute s120 := chkP_sound h120 (List.forall_mem_nil _)
  have h121 : chkP s121 7 w121 [] = true := by decide +kernel
  have r121 : CanRefute s121 := chkP_sound h121 (List.forall_mem_nil _)
  have h122 : chkP s122 2 w122 [] = true := by decide +kernel
  have r122 : CanRefute s122 := chkP_sound h122 (List.forall_mem_nil _)
  have h123 : chkP s123 7 w123 [] = true := by decide +kernel
  have r123 : CanRefute s123 := chkP_sound h123 (List.forall_mem_nil _)
  have h124 : chkP s124 2 w124 [] = true := by decide +kernel
  have r124 : CanRefute s124 := chkP_sound h124 (List.forall_mem_nil _)
  have h125 : chkP s125 2 w125 [] = true := by decide +kernel
  have r125 : CanRefute s125 := chkP_sound h125 (List.forall_mem_nil _)
  have h126 : chkP s126 2 w126 [] = true := by decide +kernel
  have r126 : CanRefute s126 := chkP_sound h126 (List.forall_mem_nil _)
  have h127 : chkP s127 2 w127 [] = true := by decide +kernel
  have r127 : CanRefute s127 := chkP_sound h127 (List.forall_mem_nil _)
  have h128 : chkP s128 6 w128 [] = true := by decide +kernel
  have r128 : CanRefute s128 := chkP_sound h128 (List.forall_mem_nil _)
  have h129 : chkP s129 7 w129 [] = true := by decide +kernel
  have r129 : CanRefute s129 := chkP_sound h129 (List.forall_mem_nil _)
  have h130 : chkP s130 2 w130 [] = true := by decide +kernel
  have r130 : CanRefute s130 := chkP_sound h130 (List.forall_mem_nil _)
  have h131 : chkP s131 2 w131 [] = true := by decide +kernel
  have r131 : CanRefute s131 := chkP_sound h131 (List.forall_mem_nil _)
  have h132 : chkP s132 2 w132 [] = true := by decide +kernel
  have r132 : CanRefute s132 := chkP_sound h132 (List.forall_mem_nil _)
  have h133 : chkP s133 6 w133 [] = true := by decide +kernel
  have r133 : CanRefute s133 := chkP_sound h133 (List.forall_mem_nil _)
  have h134 : chkP s134 6 w134 [] = true := by decide +kernel
  have r134 : CanRefute s134 := chkP_sound h134 (List.forall_mem_nil _)
  have h135 : chkP s135 6 w135 [] = true := by decide +kernel
  have r135 : CanRefute s135 := chkP_sound h135 (List.forall_mem_nil _)
  have h136 : chkP s136 7 w136 [] = true := by decide +kernel
  have r136 : CanRefute s136 := chkP_sound h136 (List.forall_mem_nil _)
  have h137 : chkP s137 7 w137 [] = true := by decide +kernel
  have r137 : CanRefute s137 := chkP_sound h137 (List.forall_mem_nil _)
  have h138 : chkP s138 7 w138 [] = true := by decide +kernel
  have r138 : CanRefute s138 := chkP_sound h138 (List.forall_mem_nil _)
  have h139 : chkP s139 2 w139 [] = true := by decide +kernel
  have r139 : CanRefute s139 := chkP_sound h139 (List.forall_mem_nil _)
  have h140 : chkP s140 2 w140 [] = true := by decide +kernel
  have r140 : CanRefute s140 := chkP_sound h140 (List.forall_mem_nil _)
  have h141 : chkP s141 2 w141 [] = true := by decide +kernel
  have r141 : CanRefute s141 := chkP_sound h141 (List.forall_mem_nil _)
  have h142 : chkP s142 2 w142 [] = true := by decide +kernel
  have r142 : CanRefute s142 := chkP_sound h142 (List.forall_mem_nil _)
  have h143 : chkP s143 2 w143 [] = true := by decide +kernel
  have r143 : CanRefute s143 := chkP_sound h143 (List.forall_mem_nil _)
  apply exists_orbits 6
  rw [start2]
  exact List.forall_mem_cons.mpr ⟨r21, List.forall_mem_cons.mpr ⟨r22, List.forall_mem_cons.mpr ⟨r23, List.forall_mem_cons.mpr ⟨r24, List.forall_mem_cons.mpr ⟨r25, List.forall_mem_cons.mpr ⟨r26, List.forall_mem_cons.mpr ⟨r27, List.forall_mem_cons.mpr ⟨r28, List.forall_mem_cons.mpr ⟨r29, List.forall_mem_cons.mpr ⟨r30, List.forall_mem_cons.mpr ⟨r31, List.forall_mem_cons.mpr ⟨r32, List.forall_mem_cons.mpr ⟨r33, List.forall_mem_cons.mpr ⟨r34, List.forall_mem_cons.mpr ⟨r35, List.forall_mem_cons.mpr ⟨r36, List.forall_mem_cons.mpr ⟨r37, List.forall_mem_cons.mpr ⟨r38, List.forall_mem_cons.mpr ⟨r39, List.forall_mem_cons.mpr ⟨r40, List.forall_mem_cons.mpr ⟨r41, List.forall_mem_cons.mpr ⟨r42, List.forall_mem_cons.mpr ⟨r43, List.forall_mem_cons.mpr ⟨r44, List.forall_mem_cons.mpr ⟨r45, List.forall_mem_cons.mpr ⟨r46, List.forall_mem_cons.mpr ⟨r47, List.forall_mem_cons.mpr ⟨r48, List.forall_mem_cons.mpr ⟨r49, List.forall_mem_cons.mpr ⟨r50, List.forall_mem_cons.mpr ⟨r51, List.forall_mem_cons.mpr ⟨r52, List.forall_mem_cons.mpr ⟨r53, List.forall_mem_cons.mpr ⟨r54, List.forall_mem_cons.mpr ⟨r55, List.forall_mem_cons.mpr ⟨r56, List.forall_mem_cons.mpr ⟨r57, List.forall_mem_cons.mpr ⟨r58, List.forall_mem_cons.mpr ⟨r59, List.forall_mem_cons.mpr ⟨r60, List.forall_mem_cons.mpr ⟨r61, List.forall_mem_cons.mpr ⟨r62, List.forall_mem_cons.mpr ⟨r63, List.forall_mem_cons.mpr ⟨r64, List.forall_mem_cons.mpr ⟨r65, List.forall_mem_cons.mpr ⟨r66, List.forall_mem_cons.mpr ⟨r67, List.forall_mem_cons.mpr ⟨r68, List.forall_mem_cons.mpr ⟨r69, List.forall_mem_cons.mpr ⟨r70, List.forall_mem_cons.mpr ⟨r71, List.forall_mem_cons.mpr ⟨r72, List.forall_mem_cons.mpr ⟨r73, List.forall_mem_cons.mpr ⟨r74, List.forall_mem_cons.mpr ⟨r75, List.forall_mem_cons.mpr ⟨r76, List.forall_mem_cons.mpr ⟨r77, List.forall_mem_cons.mpr ⟨r78, List.forall_mem_cons.mpr ⟨r79, List.forall_mem_cons.mpr ⟨r80, List.forall_mem_cons.mpr ⟨r81, List.forall_mem_cons.mpr ⟨r82, List.forall_mem_cons.mpr ⟨r83, List.forall_mem_cons.mpr ⟨r84, List.forall_mem_cons.mpr ⟨r85, List.forall_mem_cons.mpr ⟨r86, List.forall_mem_cons.mpr ⟨r87, List.forall_mem_cons.mpr ⟨r88, List.forall_mem_cons.mpr ⟨r89, List.forall_mem_cons.mpr ⟨r90, List.forall_mem_cons.mpr ⟨r91, List.forall_mem_cons.mpr ⟨r92, List.forall_mem_cons.mpr ⟨r93, List.forall_mem_cons.mpr ⟨r94, List.forall_mem_cons.mpr ⟨r95, List.forall_mem_cons.mpr ⟨r96, List.forall_mem_cons.mpr ⟨r97, List.forall_mem_cons.mpr ⟨r98, List.forall_mem_cons.mpr ⟨r99, List.forall_mem_cons.mpr ⟨r100, List.forall_mem_cons.mpr ⟨r101, List.forall_mem_cons.mpr ⟨r102, List.forall_mem_cons.mpr ⟨r103, List.forall_mem_cons.mpr ⟨r104, List.forall_mem_cons.mpr ⟨r105, List.forall_mem_cons.mpr ⟨r106, List.forall_mem_cons.mpr ⟨r107, List.forall_mem_cons.mpr ⟨r108, List.forall_mem_cons.mpr ⟨r109, List.forall_mem_cons.mpr ⟨r110, List.forall_mem_cons.mpr ⟨r111, List.forall_mem_cons.mpr ⟨r112, List.forall_mem_cons.mpr ⟨r113, List.forall_mem_cons.mpr ⟨r114, List.forall_mem_cons.mpr ⟨r115, List.forall_mem_cons.mpr ⟨r116, List.forall_mem_cons.mpr ⟨r117, List.forall_mem_cons.mpr ⟨r118, List.forall_mem_cons.mpr ⟨r119, List.forall_mem_cons.mpr ⟨r120, List.forall_mem_cons.mpr ⟨r121, List.forall_mem_cons.mpr ⟨r122, List.forall_mem_cons.mpr ⟨r123, List.forall_mem_cons.mpr ⟨r124, List.forall_mem_cons.mpr ⟨r125, List.forall_mem_cons.mpr ⟨r126, List.forall_mem_cons.mpr ⟨r127, List.forall_mem_cons.mpr ⟨r128, List.forall_mem_cons.mpr ⟨r129, List.forall_mem_cons.mpr ⟨r130, List.forall_mem_cons.mpr ⟨r131, List.forall_mem_cons.mpr ⟨r132, List.forall_mem_cons.mpr ⟨r133, List.forall_mem_cons.mpr ⟨r134, List.forall_mem_cons.mpr ⟨r135, List.forall_mem_cons.mpr ⟨r136, List.forall_mem_cons.mpr ⟨r137, List.forall_mem_cons.mpr ⟨r138, List.forall_mem_cons.mpr ⟨r139, List.forall_mem_cons.mpr ⟨r140, List.forall_mem_cons.mpr ⟨r141, List.forall_mem_cons.mpr ⟨r142, List.forall_mem_cons.mpr ⟨r143, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  ⟨out0, out1, out2⟩
